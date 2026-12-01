"""Preview body-only updates to maintained DSL functions with identical signatures."""
import argparse
from dataclasses import dataclass
import difflib
import json
from pathlib import Path
import re

# Keep quoted literals and identifiers indivisible while locating balanced bodies.
TOKEN = re.compile(r'''/-|--[^\n]*|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\\n])'|«[^»]*»|[\w']+|\s+|.''', re.S)


def tokens(text):
    pos = 0
    while pos < len(text):
        m = TOKEN.match(text, pos)
        t = m[0]
        pos = m.end()
        if t == "/-":
            depth = 1
            for delimiter in re.finditer(r"/-|-/", text[pos:]):
                depth += 1 if delimiter[0] == "/-" else -1
                if depth == 0:
                    pos += delimiter.end()
                    break
            else:
                raise ValueError("unterminated block comment")
        elif not t.isspace() and not t.startswith("--"):
            yield t, m.start(), m.end()


@dataclass
class Function:
    signature: tuple
    start: int
    end: int


def functions(text):
    parts = list(tokens(text))
    out = {}
    for i, (token, start, _) in enumerate(parts):
        if token != "c_fn" or text[text.rfind("\n", 0, start) + 1:start].strip():
            continue
        j = i + 1
        while j < len(parts) and parts[j][0] != "(":
            j += 1
        if j == len(parts):
            raise ValueError("missing function parameter list")
        name = parts[j-1][0]
        depth = 1
        j += 1
        while j < len(parts) and depth:
            depth += (parts[j][0] == "(") - (parts[j][0] == ")")
            j += 1
        signature = tuple(t for t, _, _ in parts[i+1:j])
        # The DSL permits requires/modifies/ensures before a compound body. Keep
        # every byte up to the opening brace, including documentation and contracts.
        while j < len(parts) and parts[j][0] in {"requires", "modifies", "ensures"}:
            while j < len(parts) and parts[j][0] != ";":
                j += 1
            j += 1
        if j >= len(parts) or parts[j][0] != "{":
            raise ValueError(f"{name}: expected a compound function body")
        body = parts[j][1]
        depth = 1
        j += 1
        while j < len(parts) and depth:
            depth += (parts[j][0] == "{") - (parts[j][0] == "}")
            j += 1
        if depth or name in out:
            raise ValueError(f"{name}: incomplete or ambiguous definition")
        out[name] = Function(signature, body, parts[j-1][2])
    return out


def preview(original, generated, dest):
    before, incoming = original.read_text(), generated.read_text()
    current, new = functions(before), functions(incoming)
    edits = []
    review = {}
    for name, old in current.items():
        if name not in new or old.signature != new[name].signature:
            review[name] = "missing definition" if name not in new else "signature changed"
            continue
        updated = incoming[new[name].start:new[name].end]
        if [v[0] for v in tokens(before[old.start:old.end])] != [v[0] for v in tokens(updated)]:
            edits.append((old.start, old.end, updated))
            review[name] = "body changed"
    after = before
    for start, end, body in sorted(edits, reverse=True):
        after = after[:start] + body + after[end:]
    dest.mkdir(parents=True, exist_ok=False)
    (dest / original.name).write_text(after)
    patch = difflib.unified_diff(before.splitlines(keepends=True), after.splitlines(keepends=True),
                                 fromfile=str(original), tofile=str(dest / original.name))
    (dest / "bodies.patch").write_text("".join(patch))
    (dest / "review.json").write_text(json.dumps(review, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("original", "generated", "out"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    preview(args.original, args.generated, args.out)
