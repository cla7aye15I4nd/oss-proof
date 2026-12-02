import Curl.Code.lib.curlx.«nonblock.c»

import Curl.Code.lib.«altsvc.c»
import Curl.Code.lib.«amigaos.c»
import Curl.Code.lib.«api.c»
import Curl.Code.lib.«bufq.c»
import Curl.Code.lib.«bufref.c»
import Curl.Code.lib.«cf-h1-proxy.c»
import Curl.Code.lib.«cf-h2-proxy.c»
import Curl.Code.lib.«cf-haproxy.c»
import Curl.Code.lib.«cf-https-connect.c»
import Curl.Code.lib.«cf-ip-happy.c»
import Curl.Code.lib.«cf-recvbuf.c»
import Curl.Code.lib.«cf-setup.c»
import Curl.Code.lib.«cf-socket.c»
import Curl.Code.lib.«cfilters.c»
import Curl.Code.lib.«conncache.c»
import Curl.Code.lib.«connect.c»
import Curl.Code.lib.«content_encoding.c»
import Curl.Code.lib.«cookie.c»
import Curl.Code.lib.«creds.c»
import Curl.Code.lib.«cshutdn.c»
import Curl.Code.lib.«curl_addrinfo.c»
import Curl.Code.lib.«curl_ed25519.c»
import Curl.Code.lib.«curl_fnmatch.c»
import Curl.Code.lib.«curl_fopen.c»
import Curl.Code.lib.«curl_get_line.c»
import Curl.Code.lib.«curl_gethostname.c»
import Curl.Code.lib.«curl_gssapi.c»
import Curl.Code.lib.«curl_memrchr.c»
import Curl.Code.lib.«curl_range.c»
import Curl.Code.lib.«curl_refcount.c»
import Curl.Code.lib.«curl_sasl.c»
import Curl.Code.lib.«curl_sha512_256.c»
import Curl.Code.lib.«curl_share.c»
import Curl.Code.lib.«curl_sspi.c»
import Curl.Code.lib.«curl_threads.c»
import Curl.Code.lib.«curl_trc.c»
import Curl.Code.lib.curlx.«base64.c»
import Curl.Code.lib.curlx.«basename.c»
import Curl.Code.lib.curlx.«dynbuf.c»
import Curl.Code.lib.curlx.«inet_ntop.c»
import Curl.Code.lib.curlx.«inet_pton.c»
import Curl.Code.lib.curlx.«multibyte.c»
import Curl.Code.lib.curlx.«snprintf.c»
import Curl.Code.lib.curlx.«strcopy.c»
import Curl.Code.lib.curlx.«strdup.c»
import Curl.Code.lib.curlx.«strerr.c»
import Curl.Code.lib.curlx.«strparse.c»
import Curl.Code.lib.curlx.«timediff.c»
import Curl.Code.lib.curlx.«timeval.c»
import Curl.Code.lib.curlx.«version_win32.c»
import Curl.Code.lib.curlx.«wait.c»
import Curl.Code.lib.curlx.«warnless.c»
import Curl.Code.lib.curlx.«win32-fopen.c»
import Curl.Code.lib.curlx.«winapi.c»
import Curl.Code.lib.«cw-out.c»
import Curl.Code.lib.«cw-pause.c»
import Curl.Code.lib.«dict.c»
import Curl.Code.lib.«dynhds.c»
import Curl.Code.lib.«easy.c»
import Curl.Code.lib.«easygetopt.c»
import Curl.Code.lib.«easyoptions.c»
import Curl.Code.lib.«escape.c»
import Curl.Code.lib.«fake_addrinfo.c»
import Curl.Code.lib.«file.c»
import Curl.Code.lib.«fileinfo.c»
import Curl.Code.lib.«formdata.c»
import Curl.Code.lib.«frzn_strs.c»
import Curl.Code.lib.«ftp.c»
import Curl.Code.lib.«ftplistparser.c»
import Curl.Code.lib.«getenv.c»
import Curl.Code.lib.«getinfo.c»
import Curl.Code.lib.«gopher.c»
import Curl.Code.lib.«hash.c»
import Curl.Code.lib.«headers.c»
import Curl.Code.lib.«hmac.c»
import Curl.Code.lib.«hsts.c»
import Curl.Code.lib.«http.c»
import Curl.Code.lib.«http1.c»
import Curl.Code.lib.«http2.c»
import Curl.Code.lib.«http_aws_sigv4.c»
import Curl.Code.lib.«http_chunks.c»
import Curl.Code.lib.«http_digest.c»
import Curl.Code.lib.«http_httpsig.c»
import Curl.Code.lib.«http_negotiate.c»
import Curl.Code.lib.«http_proxy.c»
import Curl.Code.lib.«idn.c»
import Curl.Code.lib.«if2ip.c»
import Curl.Code.lib.«imap.c»
import Curl.Code.lib.«ldap.c»
import Curl.Code.lib.«llist.c»
import Curl.Code.lib.«macos.c»
import Curl.Code.lib.«md5.c»
import Curl.Code.lib.«memdebug.c»
import Curl.Code.lib.«mime.c»
import Curl.Code.lib.«mprintf.c»
import Curl.Code.lib.«mqtt.c»
import Curl.Code.lib.«multi.c»
import Curl.Code.lib.«multi_ev.c»
import Curl.Code.lib.«multi_ntfy.c»
import Curl.Code.lib.«netrc.c»
import Curl.Code.lib.«ngh2_shim.c»
import Curl.Code.lib.«openldap.c»
import Curl.Code.lib.«parsedate.c»
import Curl.Code.lib.«peer.c»
import Curl.Code.lib.«pingpong.c»
import Curl.Code.lib.«pop3.c»
import Curl.Code.lib.«progress.c»
import Curl.Code.lib.«protocol.c»
import Curl.Code.lib.«proxy.c»
import Curl.Code.lib.«psl.c»
import Curl.Code.lib.«ptrarray.c»
import Curl.Code.lib.«rand.c»
import Curl.Code.lib.«ratelimit.c»
import Curl.Code.lib.«request.c»
import Curl.Code.lib.«rtsp.c»
import Curl.Code.lib.«select.c»
import Curl.Code.lib.«sendf.c»
import Curl.Code.lib.«setopt.c»
import Curl.Code.lib.«sha256.c»
import Curl.Code.lib.«slist.c»
import Curl.Code.lib.«smtp.c»
import Curl.Code.lib.«socketpair.c»
import Curl.Code.lib.«socks.c»
import Curl.Code.lib.«socks_gssapi.c»
import Curl.Code.lib.«socks_sspi.c»
import Curl.Code.lib.«splay.c»
import Curl.Code.lib.«strcase.c»
import Curl.Code.lib.«strequal.c»
import Curl.Code.lib.«strerror.c»
import Curl.Code.lib.«telnet.c»
import Curl.Code.lib.«tftp.c»
import Curl.Code.lib.«thrdpool.c»
import Curl.Code.lib.«thrdqueue.c»
import Curl.Code.lib.«transfer.c»
import Curl.Code.lib.«u32_ptrset.c»
import Curl.Code.lib.«u8_strset.c»
import Curl.Code.lib.«uint-bset.c»
import Curl.Code.lib.«uint-spbset.c»
import Curl.Code.lib.«uint-table.c»
import Curl.Code.lib.«url.c»
import Curl.Code.lib.«urlapi.c»
import Curl.Code.lib.vauth.«cleartext.c»
import Curl.Code.lib.vauth.«cram.c»
import Curl.Code.lib.vauth.«digest.c»
import Curl.Code.lib.vauth.«digest_sspi.c»
import Curl.Code.lib.vauth.«gsasl.c»
import Curl.Code.lib.vauth.«krb5_gssapi.c»
import Curl.Code.lib.vauth.«krb5_sspi.c»
import Curl.Code.lib.vauth.«oauth2.c»
import Curl.Code.lib.vauth.«spnego_gssapi.c»
import Curl.Code.lib.vauth.«spnego_sspi.c»
import Curl.Code.lib.vauth.«vauth.c»
import Curl.Code.lib.vdns.«asyn-ares.c»
import Curl.Code.lib.vdns.«asyn-base.c»
import Curl.Code.lib.vdns.«asyn-thrdd.c»
import Curl.Code.lib.vdns.«cf-dns.c»
import Curl.Code.lib.vdns.«dnscache.c»
import Curl.Code.lib.vdns.«doh.c»
import Curl.Code.lib.vdns.«hostip.c»
import Curl.Code.lib.vdns.«hostip4.c»
import Curl.Code.lib.vdns.«hostip6.c»
import Curl.Code.lib.vdns.«httpsrr.c»
import Curl.Code.lib.«version.c»
import Curl.Code.lib.vquic.«capsule.c»
import Curl.Code.lib.vquic.«cf-capsule.c»
import Curl.Code.lib.vquic.«cf-ngtcp2-cmn.c»
import Curl.Code.lib.vquic.«cf-ngtcp2-proxy.c»
import Curl.Code.lib.vquic.«cf-ngtcp2.c»
import Curl.Code.lib.vquic.«cf-quiche.c»
import Curl.Code.lib.vquic.«ngtcp2_shim.c»
import Curl.Code.lib.vquic.«vquic-tls.c»
import Curl.Code.lib.vquic.«vquic.c»
import Curl.Code.lib.vssh.«libssh.c»
import Curl.Code.lib.vssh.«libssh2.c»
import Curl.Code.lib.vssh.«vssh.c»
import Curl.Code.lib.vtls.«apple.c»
import Curl.Code.lib.vtls.«cipher_suite.c»
import Curl.Code.lib.vtls.«gtls.c»
import Curl.Code.lib.vtls.«hostcheck.c»
import Curl.Code.lib.vtls.«keylog.c»
import Curl.Code.lib.vtls.«mbedtls.c»
import Curl.Code.lib.vtls.«openssl.c»
import Curl.Code.lib.vtls.«rustls.c»
import Curl.Code.lib.vtls.«schannel.c»
import Curl.Code.lib.vtls.«schannel_verify.c»
import Curl.Code.lib.vtls.«vtls.c»
import Curl.Code.lib.vtls.«vtls_config.c»
import Curl.Code.lib.vtls.«vtls_scache.c»
import Curl.Code.lib.vtls.«vtls_spack.c»
import Curl.Code.lib.vtls.«wolfssl.c»
import Curl.Code.lib.vtls.«x509asn1.c»
import Curl.Code.lib.«ws.c»

namespace Curl

def contractedFiles : List C99.TU := [Nonblock.nonblockTU]

def allFiles : List C99.TU := contractedFiles ++
  [
   Lib.Altsvc.sourceTU,
   Lib.Amigaos.sourceTU,
   Lib.Api.sourceTU,
   Lib.Bufq.sourceTU,
   Lib.Bufref.sourceTU,
   Lib.CfH1Proxy.sourceTU,
   Lib.CfH2Proxy.sourceTU,
   Lib.CfHaproxy.sourceTU,
   Lib.CfHttpsConnect.sourceTU,
   Lib.CfIpHappy.sourceTU,
   Lib.CfRecvbuf.sourceTU,
   Lib.CfSetup.sourceTU,
   Lib.CfSocket.sourceTU,
   Lib.Cfilters.sourceTU,
   Lib.Conncache.sourceTU,
   Lib.Connect.sourceTU,
   Lib.ContentEncoding.sourceTU,
   Lib.Cookie.sourceTU,
   Lib.Creds.sourceTU,
   Lib.Cshutdn.sourceTU,
   Lib.CurlAddrinfo.sourceTU,
   Lib.CurlEd25519.sourceTU,
   Lib.CurlFnmatch.sourceTU,
   Lib.CurlFopen.sourceTU,
   Lib.CurlGetLine.sourceTU,
   Lib.CurlGethostname.sourceTU,
   Lib.CurlGssapi.sourceTU,
   Lib.CurlMemrchr.sourceTU,
   Lib.CurlRange.sourceTU,
   Lib.CurlRefcount.sourceTU,
   Lib.CurlSasl.sourceTU,
   Lib.CurlSha512256.sourceTU,
   Lib.CurlShare.sourceTU,
   Lib.CurlSspi.sourceTU,
   Lib.CurlThreads.sourceTU,
   Lib.CurlTrc.sourceTU,
   LibCurlx.Base64.sourceTU,
   LibCurlx.Basename.sourceTU,
   LibCurlx.Dynbuf.sourceTU,
   LibCurlx.InetNtop.sourceTU,
   LibCurlx.InetPton.sourceTU,
   LibCurlx.Multibyte.sourceTU,
   LibCurlx.Snprintf.sourceTU,
   LibCurlx.Strcopy.sourceTU,
   LibCurlx.Strdup.sourceTU,
   LibCurlx.Strerr.sourceTU,
   LibCurlx.Strparse.sourceTU,
   LibCurlx.Timediff.sourceTU,
   LibCurlx.Timeval.sourceTU,
   LibCurlx.VersionWin32.sourceTU,
   LibCurlx.Wait.sourceTU,
   LibCurlx.Warnless.sourceTU,
   LibCurlx.Win32Fopen.sourceTU,
   LibCurlx.Winapi.sourceTU,
   Lib.CwOut.sourceTU,
   Lib.CwPause.sourceTU,
   Lib.Dict.sourceTU,
   Lib.Dynhds.sourceTU,
   Lib.Easy.sourceTU,
   Lib.Easygetopt.sourceTU,
   Lib.Easyoptions.sourceTU,
   Lib.Escape.sourceTU,
   Lib.FakeAddrinfo.sourceTU,
   Lib.File.sourceTU,
   Lib.Fileinfo.sourceTU,
   Lib.Formdata.sourceTU,
   Lib.FrznStrs.sourceTU,
   Lib.Ftp.sourceTU,
   Lib.Ftplistparser.sourceTU,
   Lib.Getenv.sourceTU,
   Lib.Getinfo.sourceTU,
   Lib.Gopher.sourceTU,
   Lib.Hash.sourceTU,
   Lib.Headers.sourceTU,
   Lib.Hmac.sourceTU,
   Lib.Hsts.sourceTU,
   Lib.Http.sourceTU,
   Lib.Http1.sourceTU,
   Lib.Http2.sourceTU,
   Lib.HttpAwsSigv4.sourceTU,
   Lib.HttpChunks.sourceTU,
   Lib.HttpDigest.sourceTU,
   Lib.HttpHttpsig.sourceTU,
   Lib.HttpNegotiate.sourceTU,
   Lib.HttpProxy.sourceTU,
   Lib.Idn.sourceTU,
   Lib.If2ip.sourceTU,
   Lib.Imap.sourceTU,
   Lib.Ldap.sourceTU,
   Lib.Llist.sourceTU,
   Lib.Macos.sourceTU,
   Lib.Md5.sourceTU,
   Lib.Memdebug.sourceTU,
   Lib.Mime.sourceTU,
   Lib.Mprintf.sourceTU,
   Lib.Mqtt.sourceTU,
   Lib.Multi.sourceTU,
   Lib.MultiEv.sourceTU,
   Lib.MultiNtfy.sourceTU,
   Lib.Netrc.sourceTU,
   Lib.Ngh2Shim.sourceTU,
   Lib.Openldap.sourceTU,
   Lib.Parsedate.sourceTU,
   Lib.Peer.sourceTU,
   Lib.Pingpong.sourceTU,
   Lib.Pop3.sourceTU,
   Lib.Progress.sourceTU,
   Lib.Protocol.sourceTU,
   Lib.Proxy.sourceTU,
   Lib.Psl.sourceTU,
   Lib.Ptrarray.sourceTU,
   Lib.Rand.sourceTU,
   Lib.Ratelimit.sourceTU,
   Lib.Request.sourceTU,
   Lib.Rtsp.sourceTU,
   Lib.Select.sourceTU,
   Lib.Sendf.sourceTU,
   Lib.Setopt.sourceTU,
   Lib.Sha256.sourceTU,
   Lib.Slist.sourceTU,
   Lib.Smtp.sourceTU,
   Lib.Socketpair.sourceTU,
   Lib.Socks.sourceTU,
   Lib.SocksGssapi.sourceTU,
   Lib.SocksSspi.sourceTU,
   Lib.Splay.sourceTU,
   Lib.Strcase.sourceTU,
   Lib.Strequal.sourceTU,
   Lib.Strerror.sourceTU,
   Lib.Telnet.sourceTU,
   Lib.Tftp.sourceTU,
   Lib.Thrdpool.sourceTU,
   Lib.Thrdqueue.sourceTU,
   Lib.Transfer.sourceTU,
   Lib.U32Ptrset.sourceTU,
   Lib.U8Strset.sourceTU,
   Lib.UintBset.sourceTU,
   Lib.UintSpbset.sourceTU,
   Lib.UintTable.sourceTU,
   Lib.Url.sourceTU,
   Lib.Urlapi.sourceTU,
   LibVauth.Cleartext.sourceTU,
   LibVauth.Cram.sourceTU,
   LibVauth.Digest.sourceTU,
   LibVauth.DigestSspi.sourceTU,
   LibVauth.Gsasl.sourceTU,
   LibVauth.Krb5Gssapi.sourceTU,
   LibVauth.Krb5Sspi.sourceTU,
   LibVauth.Oauth2.sourceTU,
   LibVauth.SpnegoGssapi.sourceTU,
   LibVauth.SpnegoSspi.sourceTU,
   LibVauth.Vauth.sourceTU,
   LibVdns.AsynAres.sourceTU,
   LibVdns.AsynBase.sourceTU,
   LibVdns.AsynThrdd.sourceTU,
   LibVdns.CfDns.sourceTU,
   LibVdns.Dnscache.sourceTU,
   LibVdns.Doh.sourceTU,
   LibVdns.Hostip.sourceTU,
   LibVdns.Hostip4.sourceTU,
   LibVdns.Hostip6.sourceTU,
   LibVdns.Httpsrr.sourceTU,
   Lib.Version.sourceTU,
   LibVquic.Capsule.sourceTU,
   LibVquic.CfCapsule.sourceTU,
   LibVquic.CfNgtcp2Cmn.sourceTU,
   LibVquic.CfNgtcp2Proxy.sourceTU,
   LibVquic.CfNgtcp2.sourceTU,
   LibVquic.CfQuiche.sourceTU,
   LibVquic.Ngtcp2Shim.sourceTU,
   LibVquic.VquicTls.sourceTU,
   LibVquic.Vquic.sourceTU,
   LibVssh.Libssh.sourceTU,
   LibVssh.Libssh2.sourceTU,
   LibVssh.Vssh.sourceTU,
   LibVtls.Apple.sourceTU,
   LibVtls.CipherSuite.sourceTU,
   LibVtls.Gtls.sourceTU,
   LibVtls.Hostcheck.sourceTU,
   LibVtls.Keylog.sourceTU,
   LibVtls.Mbedtls.sourceTU,
   LibVtls.Openssl.sourceTU,
   LibVtls.Rustls.sourceTU,
   LibVtls.Schannel.sourceTU,
   LibVtls.SchannelVerify.sourceTU,
   LibVtls.Vtls.sourceTU,
   LibVtls.VtlsConfig.sourceTU,
   LibVtls.VtlsScache.sourceTU,
   LibVtls.VtlsSpack.sourceTU,
   LibVtls.Wolfssl.sourceTU,
   LibVtls.X509asn1.sourceTU,
   Lib.Ws.sourceTU]

def allContracts : List (C99.FnContract Unit) := Nonblock.nonblockTUContracts

end Curl
