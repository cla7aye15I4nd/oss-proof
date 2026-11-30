#!/usr/bin/env python3
"""
Risk-ranked proof worklist.

  scripts/worklist.py [--top N] [--out docs/WORKLIST.md] [lib ...]

For every function defined in the sources of the given libraries (the same file sets and
flags as scripts/translate-sweep.py), compute a score from facts that can be counted:

  * the function was patched for undefined behaviour (patches/*.patch),
  * a sanitizer reported undefined behaviour inside it (build/sanitize/FINDINGS.md),
  * it sits in a file that parses input an attacker controls (table below),
  * how much raw memory work it does: pointer arithmetic, indexing with a computed index,
    writes through pointers, calls to memcpy-like functions, loops.

Functions are listed in three tiers (known defect; parser of untrusted input; the rest), highest
score first inside a tier: that is the order in which they are proven.
Each Clang run is bounded in memory and time; files are processed one at a time.
"""

import argparse
import collections
import glob
import importlib.util
import json
import os
import re
import resource
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.dont_write_bytecode = True
_spec = importlib.util.spec_from_file_location("sweep", os.path.join(ROOT, "scripts", "translate-sweep.py"))
sweep = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(sweep)

# Files whose input comes from the network or from a file the user did not write.
UNTRUSTED = {
    "zlib": ["inflate.c", "inffast.c", "inftrees.c", "infback.c", "gzread.c", "crc32.c", "adler32.c"],
    "libpsl": ["src/psl.c", "src/lookup_string_in_fixed_set.c"],
    "brotli": ["c/dec/decode.c", "c/dec/huffman.c", "c/dec/bit_reader.c", "c/dec/state.c",
               "c/common/transform.c", "c/common/shared_dictionary.c"],
    "zstd": ["lib/decompress/*.c", "lib/common/entropy_common.c", "lib/common/fse_decompress.c"],
    "nghttp2": ["lib/nghttp2_frame.c", "lib/nghttp2_hd.c", "lib/nghttp2_hd_huffman.c", "lib/nghttp2_session.c",
                "lib/nghttp2_http.c", "lib/sfparse.c", "lib/nghttp2_helper.c", "lib/nghttp2_buf.c"],
    "nghttp3": ["lib/nghttp3_conn.c", "lib/nghttp3_stream.c", "lib/nghttp3_qpack.c", "lib/nghttp3_qpack_huffman.c",
                "lib/nghttp3_frame.c", "lib/nghttp3_http.c", "lib/nghttp3_conv.c", "lib/nghttp3_str.c",
                "lib/nghttp3_buf.c", "lib/nghttp3_rcbuf.c", "lib/sfparse/sfparse.c"],
    "ngtcp2": ["lib/ngtcp2_pkt.c", "lib/ngtcp2_conn.c", "lib/ngtcp2_conv.c", "lib/ngtcp2_transport_params.c",
               "lib/ngtcp2_ppe.c", "lib/ngtcp2_rob.c", "lib/ngtcp2_strm.c", "lib/ngtcp2_acktr.c", "lib/ngtcp2_vec.c",
               "lib/ngtcp2_cid.c", "lib/ngtcp2_str.c", "lib/ngtcp2_frame_chain.c"],
    "ngtcp2-crypto": ["crypto/shared.c", "crypto/ossl/ossl.c"],
    "libssh2": ["src/packet.c", "src/transport.c", "src/kex.c", "src/userauth.c", "src/channel.c", "src/sftp.c",
                "src/scp.c", "src/hostkey.c", "src/knownhost.c", "src/pem.c", "src/misc.c", "src/comp.c",
                "src/session.c", "src/agent.c", "src/publickey.c", "src/userauth_kbd_packet.c", "src/bcrypt_pbkdf.c"],
    # host names from URLs and redirects
    "libidn2": ["lib/*.c"],
    # responses, headers and bodies of every protocol; URLs from redirects; certificates
    "curl": ["lib/http*.c", "lib/headers.c", "lib/cookie.c", "lib/hsts.c", "lib/altsvc.c", "lib/urlapi.c",
             "lib/url.c", "lib/escape.c", "lib/ftp*.c", "lib/pingpong.c", "lib/imap.c", "lib/pop3.c", "lib/smtp.c",
             "lib/tftp.c", "lib/telnet.c", "lib/smb.c", "lib/mqtt.c", "lib/rtsp.c", "lib/gopher.c", "lib/dict.c",
             "lib/openldap.c", "lib/ldap.c", "lib/ws.c", "lib/socks*.c", "lib/doh.c", "lib/vdns/*.c",
             "lib/content_encoding.c", "lib/mime.c", "lib/sendf.c", "lib/cw-*.c", "lib/transfer.c", "lib/bufq.c",
             "lib/bufref.c", "lib/dynhds.c", "lib/cf-h1-proxy.c", "lib/cf-h2-proxy.c", "lib/cf-haproxy.c",
             "lib/noproxy.c", "lib/parsedate.c", "lib/hostip*.c", "lib/idn.c", "lib/curl_range.c", "lib/request.c",
             "lib/curl_sasl.c", "lib/curl_ntlm_core.c", "lib/http_ntlm.c", "lib/strcase.c", "lib/strequal.c",
             "lib/vauth/*.c", "lib/vtls/*.c", "lib/vquic/*.c", "lib/vssh/*.c", "lib/curlx/*.c"],
    # what a server controls of the tool: header and body callbacks, names taken from them
    "curl-tool": ["src/tool_cb_*.c", "src/tool_writeout*.c", "src/tool_urlglob.c", "src/tool_ssls.c",
                  "src/tool_operhlp.c", "src/tool_filetime.c", "src/tool_ipfs.c"],
    "openldap-lber": ["libraries/liblber/*.c"],
    "openldap-ldap": ["libraries/libldap/result.c", "libraries/libldap/get*.c", "libraries/libldap/error.c",
                      "libraries/libldap/extended.c", "libraries/libldap/controls.c", "libraries/libldap/sasl.c",
                      "libraries/libldap/cyrus.c", "libraries/libldap/url.c", "libraries/libldap/utf-8*.c",
                      "libraries/libldap/ldif.c", "libraries/libldap/schema.c", "libraries/libldap/filter.c",
                      "libraries/libldap/request.c", "libraries/libldap/references.c", "libraries/libldap/tls*.c",
                      "libraries/libldap/charray.c", "libraries/libldap/dnssrv.c", "libraries/libldap/*ctrl.c",
                      "libraries/libldap/ppolicy.c", "libraries/libldap/whoami.c", "libraries/libldap/passwd.c",
                      "libraries/libldap/search.c", "libraries/libldap/compare.c", "libraries/libldap/string.c",
                      "libraries/libldap/dds.c", "libraries/libldap/txn.c", "libraries/libldap/ldap_sync.c",
                      "libraries/libldap/vc.c", "libraries/libldap/stctrl.c", "libraries/libldap/assertion.c",
                      "libraries/libldap/deref.c", "libraries/libldap/psearchctrl.c", "libraries/libldap/msctrl.c"],
    "krb5-support": ["src/util/support/utf8*.c", "src/util/support/json.c", "src/util/support/base64.c",
                     "src/util/support/k5buf.c", "src/util/support/hex.c", "src/util/support/fake-addrinfo.c"],
    "krb5-k5crypto": ["src/lib/crypto/krb/decrypt*.c", "src/lib/crypto/krb/verify_checksum*.c",
                      "src/lib/crypto/krb/aead.c", "src/lib/crypto/krb/crypto_length.c",
                      "src/lib/crypto/krb/s2k_*.c", "src/lib/crypto/krb/enc_*.c", "src/lib/crypto/krb/checksum_*.c"],
    # replies of a KDC, tokens of a peer, DNS answers, credential caches and key tables
    "krb5-krb5": ["src/lib/krb5/asn.1/*.c", "src/lib/krb5/krb/rd_*.c", "src/lib/krb5/krb/decode_*.c",
                  "src/lib/krb5/krb/pac*.c", "src/lib/krb5/krb/authdata*.c", "src/lib/krb5/krb/chpw.c",
                  "src/lib/krb5/krb/parse.c", "src/lib/krb5/krb/unparse.c", "src/lib/krb5/krb/get_in_tkt.c",
                  "src/lib/krb5/krb/gc_via_tkt.c", "src/lib/krb5/krb/preauth*.c", "src/lib/krb5/krb/fast.c",
                  "src/lib/krb5/krb/kfree.c", "src/lib/krb5/krb/copy_*.c", "src/lib/krb5/krb/ser_*.c",
                  "src/lib/krb5/krb/str_conv.c", "src/lib/krb5/krb/response_items.c", "src/lib/krb5/krb/sendauth.c",
                  "src/lib/krb5/krb/recvauth.c", "src/lib/krb5/krb/s4u_*.c", "src/lib/krb5/krb/walk_rtree.c",
                  "src/lib/krb5/ccache/*.c", "src/lib/krb5/keytab/*.c", "src/lib/krb5/rcache/*.c",
                  "src/lib/krb5/os/dns*.c", "src/lib/krb5/os/locate_kdc.c", "src/lib/krb5/os/sendto_kdc.c",
                  "src/lib/krb5/os/changepw.c", "src/lib/krb5/os/net_*.c", "src/lib/krb5/os/read_msg.c",
                  "src/lib/krb5/os/hostrealm*.c", "src/lib/krb5/os/sn2princ.c", "src/lib/krb5/os/trace.c",
                  "src/lib/krb5/unicode/*.c"],
    "krb5-gssapi": ["src/lib/gssapi/krb5/init_sec_context.c", "src/lib/gssapi/krb5/accept_sec_context.c",
                    "src/lib/gssapi/krb5/k5unseal*.c", "src/lib/gssapi/krb5/k5seal*.c",
                    "src/lib/gssapi/krb5/util_*.c", "src/lib/gssapi/krb5/import_*.c",
                    "src/lib/gssapi/krb5/iakerb.c", "src/lib/gssapi/krb5/ser_sctx.c",
                    "src/lib/gssapi/krb5/gssapi_krb5.c", "src/lib/gssapi/krb5/naming_exts.c",
                    "src/lib/gssapi/spnego/*.c", "src/lib/gssapi/generic/util_*.c",
                    "src/lib/gssapi/generic/oid_ops.c", "src/lib/gssapi/generic/gssapi_generic.c",
                    "src/lib/gssapi/mechglue/g_*.c"],
    # records and handshake messages, certificates and everything DER / PEM, received key shares
    "openssl-ssl": ["ssl/*.c", "ssl/record/*.c", "ssl/record/methods/*.c", "ssl/statem/*.c", "ssl/quic/*.c",
                    "ssl/rio/*.c"],
    "openssl-crypto": ["crypto/asn1/*.c", "crypto/x509/*.c", "crypto/pem/*.c", "crypto/pkcs7/*.c",
                       "crypto/pkcs12/*.c", "crypto/ocsp/*.c", "crypto/ct/*.c", "crypto/cms/*.c",
                       "crypto/http/*.c", "crypto/evp/encode.c", "crypto/evp/*b64*.c", "crypto/bn/bn_lib.c",
                       "crypto/bn/bn_conv.c", "crypto/ec/ec_oct.c", "crypto/ec/ecp_oct.c", "crypto/ec/ec_asn1.c",
                       "crypto/ec/ecx_meth.c", "crypto/ec/curve448/*.c", "crypto/rsa/rsa_pk1.c",
                       "crypto/rsa/rsa_oaep.c", "crypto/rsa/rsa_pss.c", "crypto/rsa/rsa_none.c",
                       "crypto/rsa/rsa_x931.c", "crypto/dsa/dsa_sign.c", "crypto/dh/dh_key.c",
                       "crypto/punycode.c", "crypto/packet.c", "crypto/o_str.c", "crypto/bio/bio_print.c",
                       "crypto/bio/bf_*.c", "crypto/bio/bss_*.c", "crypto/conf/*.c", "crypto/encode_decode/*.c",
                       "crypto/hpke/*.c", "crypto/ml_kem/*.c", "crypto/ml_dsa/*.c", "crypto/slh_dsa/*.c",
                       "crypto/modes/*.c", "crypto/sm2/*.c", "crypto/ess/*.c", "crypto/ts/*.c",
                       "crypto/txt_db/*.c", "crypto/idna.c", "crypto/der_writer.c", "crypto/property/*.c"],
    "openssl-providers": ["providers/implementations/encode_decode/*.c", "providers/implementations/ciphers/*.c",
                          "providers/implementations/kem/*.c", "providers/implementations/signature/*.c",
                          "providers/implementations/asymciphers/*.c", "providers/implementations/exchange/*.c",
                          "providers/implementations/keymgmt/*.c", "providers/implementations/storemgmt/*.c",
                          "providers/common/der/*.c"],
    "openssl-legacy": ["providers/implementations/ciphers/*.c"],
    "rtmp": ["librtmp/*.c"],
}

MAX_DECL = 400 * 1024 * 1024

MEM_FNS = frozenset("memcpy memmove memset strcpy strncpy strcat strncat sprintf vsprintf snprintf vsnprintf "
                    "memchr strlen alloca malloc calloc realloc free read recv fread".split())

WEIGHTS = collections.OrderedDict([
    ("patched", 40), ("sanitizer", 40), ("untrusted", 15),
    ("ptr_arith", 1.0), ("index", 1.0), ("ptr_write", 1.0), ("mem_call", 2.0), ("loop", 2.0),
])


def limit():
    resource.setrlimit(resource.RLIMIT_AS, (sweep.MEM_LIMIT, sweep.MEM_LIMIT))


class Tracker:
    """Clang prints a location's file and line only when they differ from the previous location
    printed anywhere in the dump; replay the dump order to know them for every node."""

    def __init__(self):
        self.file, self.line = None, None

    def loc(self, d):
        """Replay one location; returns its (file, line), for a macro the place of the expansion."""
        if not isinstance(d, dict):
            return (self.file, self.line)
        for k in ("spellingLoc", "expansionLoc"):
            if k in d:
                self.loc(d[k])
        if "file" in d:
            self.file = d["file"]
        if "line" in d:
            self.line = d["line"]
        return (self.file, self.line)


def is_ptr(node):
    q = node.get("type", {}).get("qualType", "")
    return q.endswith("*") or "*)" in q or q.endswith("]")


def metrics(node, m):
    """Count the memory-relevant constructs below `node`."""
    if isinstance(node, list):
        for c in node:
            metrics(c, m)
        return
    if not isinstance(node, dict):
        return
    k = node.get("kind", "")
    inner = node.get("inner", [])
    if k == "ArraySubscriptExpr":
        idx = inner[1] if len(inner) > 1 else {}
        while idx.get("kind") in ("ImplicitCastExpr", "ParenExpr") and idx.get("inner"):
            idx = idx["inner"][0]
        if idx.get("kind") != "IntegerLiteral":
            m["index"] += 1
    elif k in ("BinaryOperator", "CompoundAssignOperator"):
        op = node.get("opcode", "")
        if op in ("+", "-", "+=", "-=") and (is_ptr(node) or any(is_ptr(c) for c in inner)):
            m["ptr_arith"] += 1
        if op.endswith("=") and op not in ("==", "!=", "<=", ">=") and inner:
            lhs = inner[0]
            while lhs.get("kind") == "ParenExpr" and lhs.get("inner"):
                lhs = lhs["inner"][0]
            if lhs.get("kind") in ("ArraySubscriptExpr",) or \
                    (lhs.get("kind") == "UnaryOperator" and lhs.get("opcode") == "*") or \
                    (lhs.get("kind") == "MemberExpr" and lhs.get("isArrow")):
                m["ptr_write"] += 1
    elif k == "UnaryOperator" and node.get("opcode") in ("++", "--") and is_ptr(node):
        m["ptr_arith"] += 1
    elif k == "CallExpr" and inner:
        callee = inner[0]
        while callee.get("kind") in ("ImplicitCastExpr", "ParenExpr") and callee.get("inner"):
            callee = callee["inner"][0]
        if callee.get("referencedDecl", {}).get("name", "").lstrip("_").replace("builtin_", "") in MEM_FNS:
            m["mem_call"] += 1
    elif k in ("ForStmt", "WhileStmt", "DoStmt"):
        m["loop"] += 1
    for c in inner:
        metrics(c, m)


def top_level_decls(cmd, cwd):
    """The top-level declarations of Clang's JSON dump, one at a time (the dump of one file can
    be gigabytes; no declaration of a function is)."""
    proc = subprocess.Popen(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, preexec_fn=limit)
    cur, size, in_inner, skipped = None, 0, False, 0
    for line in proc.stdout:
        body = line.rstrip(b"\n")
        if cur is None:
            if not in_inner:
                in_inner = body == b'  "inner": ['
            elif body == b"    {":
                cur, size = [line], len(line)
            continue
        size += len(line)
        if size <= MAX_DECL:
            cur.append(line)
        if body in (b"    }", b"    },"):
            if size <= MAX_DECL:
                yield json.loads(b"".join(cur).rstrip().rstrip(b","))
            else:
                skipped += 1  # a table; its locations are not replayed, see `functions_of`
                yield None
            cur = None
    if proc.wait() != 0:
        raise RuntimeError("clang failed")


def functions_of(path, src, flags):
    """[(name, first line, last line, metrics)] for the functions defined in `path`."""
    cmd = ["/usr/bin/clang", "-Xclang", "-ast-dump=json", "-fsyntax-only"] + sweep.BASE + flags + [path]
    tr = Tracker()
    out = []
    base = os.path.basename(path)

    def walk_locs(n):
        if isinstance(n, list):
            for c in n:
                walk_locs(c)
        elif isinstance(n, dict):
            for k, v in n.items():
                if k in ("loc", "begin", "end"):
                    tr.loc(v)
                elif isinstance(v, (dict, list)):
                    walk_locs(v)

    try:
        for d in top_level_decls(cmd, src):
            if d is None:
                # an object too large to read: Clang prints a file name only when it changes, so
                # what follows cannot be attributed to a file any more
                print(f"{path}: an object larger than {MAX_DECL >> 20} MB; functions after it are not scored",
                      file=sys.stderr)
                break
            here, _ = tr.loc(d.get("loc", {}))
            rng = d.get("range", {})
            f1, first = tr.loc(rng.get("begin", {}))
            f2, last = tr.loc(rng.get("end", {}))
            walk_locs({k: v for k, v in d.items() if k not in ("loc", "range")})
            if d.get("kind") == "FunctionDecl" and here and os.path.basename(here) == base and f1 == here and \
                    f2 == here and any(c.get("kind") == "CompoundStmt" for c in d.get("inner", [])):
                m = collections.Counter()
                metrics(d.get("inner", []), m)
                out.append((d["name"], first or 0, last or 0, m))
    except RuntimeError:
        return None
    return out


def patched_functions():
    """{(repo, file): set of function names named in hunk headers} and {(repo, file): [lines]}."""
    names, lines = collections.defaultdict(set), collections.defaultdict(list)
    for p in sorted(glob.glob(os.path.join(ROOT, "patches", "*.patch"))):
        repo = os.path.basename(p).replace("-strict.patch", "").replace(".patch", "")
        cur = None
        for l in open(p, errors="replace"):
            if l.startswith("+++ b/"):
                cur = l[6:].strip()
            m = re.match(r"@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@ ?(.*)", l)
            if m and cur:
                start, cnt = int(m.group(1)), int(m.group(2) or 1)
                lines[(repo, cur)].append((start, start + cnt))
                fm = re.search(r"(\w+)\s*\(", m.group(3))
                if fm:
                    names[(repo, cur)].add(fm.group(1))
    return names, lines


def sanitizer_sites():
    """{file path suffix: set of lines} read from the findings write-up."""
    sites = collections.defaultdict(set)
    path = os.path.join(ROOT, "build", "sanitize", "FINDINGS.md")
    if not os.path.exists(path):
        return sites
    for m in re.finditer(r"`?((?:[\w.+-]+/)*[\w.+-]+\.[ch]):(\d+(?:\s*[,–-]\s*\d+)*)", open(path).read()):
        for n in re.findall(r"\d+", m.group(2)):
            sites[m.group(1)].add(int(n))
    return sites


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--top", type=int, default=60)
    ap.add_argument("--out", default=os.path.join(ROOT, "docs", "WORKLIST.md"))
    ap.add_argument("--jobs", type=int, default=2, help="files analysed at the same time")
    ap.add_argument("libs", nargs="*")
    args = ap.parse_args()
    libs = args.libs or list(sweep.LIBS)
    pnames, plines = patched_functions()
    sites = sanitizer_sites()
    rows = []
    import concurrent.futures
    todo = []
    for lib in libs:
        repo, globs, flags = sweep.LIBS[lib]
        src = os.path.join(sweep.UP, repo)
        for f in sweep.lib_files(src, globs):
            todo.append((f, src, sweep.FILE_FLAGS.get((lib, os.path.relpath(f, src)), flags)))
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        analysed = dict(zip((t[0] for t in todo), pool.map(lambda t: functions_of(*t), todo)))
    for lib in libs:
        repo, globs, flags = sweep.LIBS[lib]
        src = os.path.join(sweep.UP, repo)
        untrusted = set()
        for g in UNTRUSTED.get(lib, []):
            untrusted.update(os.path.relpath(f, src) for f in glob.glob(os.path.join(src, g)))
        for f in sweep.lib_files(src, globs):
            rel = os.path.relpath(f, src)
            fns = analysed[f]
            if fns is None:
                print(f"{lib:8} {rel}: clang failed", file=sys.stderr)
                continue
            fsites = set()
            for suffix, ls in sites.items():
                if rel.endswith(suffix) or suffix.endswith(rel):
                    fsites |= ls
            for name, first, last, m in fns:
                why = []
                score = 0.0
                if name in pnames.get((repo, rel), set()) or \
                        any(a < last and first < b for a, b in plines.get((repo, rel), [])):
                    score += WEIGHTS["patched"]
                    why.append("patched")
                hit = sorted(l for l in fsites if first <= l <= last)
                if hit:
                    score += WEIGHTS["sanitizer"]
                    why.append("sanitizer finding at line " + ", ".join(map(str, hit[:3])))
                if rel in untrusted:
                    score += WEIGHTS["untrusted"]
                    why.append("parses untrusted input")
                for key in ("ptr_arith", "index", "ptr_write", "mem_call", "loop"):
                    score += WEIGHTS[key] * m[key]
                mem = ", ".join(f"{m[k]} {k.replace('_', ' ')}" for k in
                                ("ptr_arith", "index", "ptr_write", "mem_call", "loop") if m[k])
                rows.append((score, lib, rel, name, last - first + 1, "; ".join(why), mem))
    # Three tiers, as in the plan: code with a known defect first, then parsers of untrusted
    # input, then the rest; inside a tier, the most memory work first.
    def tier(r):
        return 1 if ("patched" in r[5] or "sanitizer" in r[5]) else 2 if "untrusted" in r[5] else 3
    rows.sort(key=lambda r: (tier(r), -r[0], r[1], r[2], r[3]))
    with open(args.out, "w") as fh:
        fh.write("# Proof Worklist, Ordered by Risk\n\n")
        fh.write("Generated by `scripts/worklist.py`; do not edit by hand. Functions are proven in this\n"
                 "order: tier 1 has a known defect (patched, or a sanitizer finding), tier 2 parses untrusted\n"
                 "input, tier 3 is the rest. Inside a tier the score adds: " + ", ".join(f"{k.replace('_', ' ')} {v:g}" for k, v in WEIGHTS.items())
                 + " (the last five per occurrence).\n\n")
        fh.write(f"Libraries: {', '.join(libs)}. Functions scored: {len(rows)}; the first {min(args.top, len(rows))} are "
                 "listed.\n\n")
        per = collections.Counter(r[1] for r in rows)
        flagged = collections.Counter(r[1] for r in rows if "patched" in r[5] or "sanitizer" in r[5])
        fh.write("| Library | Functions | Patched or with a sanitizer finding |\n| :-- | --: | --: |\n")
        for lib in libs:
            fh.write(f"| {lib} | {per[lib]} | {flagged[lib]} |\n")
        fh.write("\n")
        fh.write("| # | Tier | Score | Library | File | Function | Lines | Why | Memory work |\n")
        fh.write("| --: | --: | --: | :-- | :-- | :-- | --: | :-- | :-- |\n")
        for i, r in enumerate(rows[:args.top], 1):
            fh.write(f"| {i} | {tier(r)} | {r[0]:g} | {r[1]} | `{r[2]}` | `{r[3]}` | {r[4]} | {r[5]} | {r[6]} |\n")
        tiers = collections.Counter(tier(r) for r in rows)
        fh.write(f"\nTier 1 (patched or sanitizer finding): {tiers[1]} functions. Tier 2 (parses untrusted "
                 f"input): {tiers[2]}. Tier 3 (the rest): {tiers[3]}.\n")
    print(f"{len(rows)} functions scored; top {min(args.top, len(rows))} written to {os.path.relpath(args.out, ROOT)}")
    for r in rows[:15]:
        print(f"{r[0]:6g}  {r[1]:8} {r[2]:34} {r[3]:28} {r[5]}")


if __name__ == "__main__":
    main()
