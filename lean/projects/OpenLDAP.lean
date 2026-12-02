import OpenLDAP.Code.libraries.liblutil.«hash.c»

import OpenLDAP.Code.libraries.liblber.«assert.c»
import OpenLDAP.Code.libraries.liblber.«bprint.c»
import OpenLDAP.Code.libraries.liblber.«debug.c»
import OpenLDAP.Code.libraries.liblber.«decode.c»
import OpenLDAP.Code.libraries.liblber.«encode.c»
import OpenLDAP.Code.libraries.liblber.«io.c»
import OpenLDAP.Code.libraries.liblber.«memory.c»
import OpenLDAP.Code.libraries.liblber.«options.c»
import OpenLDAP.Code.libraries.liblber.«sockbuf.c»
import OpenLDAP.Code.libraries.liblber.«stdio.c»
import OpenLDAP.Code.libraries.liblber.«version.c»
import OpenLDAP.Code.libraries.libldap.«abandon.c»
import OpenLDAP.Code.libraries.libldap.«account_usability.c»
import OpenLDAP.Code.libraries.libldap.«add.c»
import OpenLDAP.Code.libraries.libldap.«addentry.c»
import OpenLDAP.Code.libraries.libldap.«assertion.c»
import OpenLDAP.Code.libraries.libldap.«avl.c»
import OpenLDAP.Code.libraries.libldap.«bind.c»
import OpenLDAP.Code.libraries.libldap.«cancel.c»
import OpenLDAP.Code.libraries.libldap.«charray.c»
import OpenLDAP.Code.libraries.libldap.«compare.c»
import OpenLDAP.Code.libraries.libldap.«controls.c»
import OpenLDAP.Code.libraries.libldap.«cyrus.c»
import OpenLDAP.Code.libraries.libldap.«dds.c»
import OpenLDAP.Code.libraries.libldap.«delete.c»
import OpenLDAP.Code.libraries.libldap.«deref.c»
import OpenLDAP.Code.libraries.libldap.«dnssrv.c»
import OpenLDAP.Code.libraries.libldap.«error.c»
import OpenLDAP.Code.libraries.libldap.«extended.c»
import OpenLDAP.Code.libraries.libldap.«fetch.c»
import OpenLDAP.Code.libraries.libldap.«filter.c»
import OpenLDAP.Code.libraries.libldap.«free.c»
import OpenLDAP.Code.libraries.libldap.«getattr.c»
import OpenLDAP.Code.libraries.libldap.«getdn.c»
import OpenLDAP.Code.libraries.libldap.«getentry.c»
import OpenLDAP.Code.libraries.libldap.«getvalues.c»
import OpenLDAP.Code.libraries.libldap.«init.c»
import OpenLDAP.Code.libraries.libldap.«lbase64.c»
import OpenLDAP.Code.libraries.libldap.«ldap_sync.c»
import OpenLDAP.Code.libraries.libldap.«ldif.c»
import OpenLDAP.Code.libraries.libldap.«ldifutil.c»
import OpenLDAP.Code.libraries.libldap.«messages.c»
import OpenLDAP.Code.libraries.libldap.«modify.c»
import OpenLDAP.Code.libraries.libldap.«modrdn.c»
import OpenLDAP.Code.libraries.libldap.«msctrl.c»
import OpenLDAP.Code.libraries.libldap.«open.c»
import OpenLDAP.Code.libraries.libldap.«options.c»
import OpenLDAP.Code.libraries.libldap.«os-ip.c»
import OpenLDAP.Code.libraries.libldap.«os-local.c»
import OpenLDAP.Code.libraries.libldap.«pagectrl.c»
import OpenLDAP.Code.libraries.libldap.«passwd.c»
import OpenLDAP.Code.libraries.libldap.«ppolicy.c»
import OpenLDAP.Code.libraries.libldap.«print.c»
import OpenLDAP.Code.libraries.libldap.«psearchctrl.c»
import OpenLDAP.Code.libraries.libldap.«rdwr.c»
import OpenLDAP.Code.libraries.libldap.«references.c»
import OpenLDAP.Code.libraries.libldap.«request.c»
import OpenLDAP.Code.libraries.libldap.«result.c»
import OpenLDAP.Code.libraries.libldap.«rq.c»
import OpenLDAP.Code.libraries.libldap.«sasl.c»
import OpenLDAP.Code.libraries.libldap.«sbind.c»
import OpenLDAP.Code.libraries.libldap.«schema.c»
import OpenLDAP.Code.libraries.libldap.«search.c»
import OpenLDAP.Code.libraries.libldap.«sort.c»
import OpenLDAP.Code.libraries.libldap.«sortctrl.c»
import OpenLDAP.Code.libraries.libldap.«stctrl.c»
import OpenLDAP.Code.libraries.libldap.«string.c»
import OpenLDAP.Code.libraries.libldap.«tavl.c»
import OpenLDAP.Code.libraries.libldap.«thr_debug.c»
import OpenLDAP.Code.libraries.libldap.«thr_nt.c»
import OpenLDAP.Code.libraries.libldap.«thr_posix.c»
import OpenLDAP.Code.libraries.libldap.«thr_pth.c»
import OpenLDAP.Code.libraries.libldap.«thr_thr.c»
import OpenLDAP.Code.libraries.libldap.«threads.c»
import OpenLDAP.Code.libraries.libldap.«tls2.c»
import OpenLDAP.Code.libraries.libldap.«tls_g.c»
import OpenLDAP.Code.libraries.libldap.«tls_mt.c»
import OpenLDAP.Code.libraries.libldap.«tls_o.c»
import OpenLDAP.Code.libraries.libldap.«tpool.c»
import OpenLDAP.Code.libraries.libldap.«turn.c»
import OpenLDAP.Code.libraries.libldap.«txn.c»
import OpenLDAP.Code.libraries.libldap.«unbind.c»
import OpenLDAP.Code.libraries.libldap.«url.c»
import OpenLDAP.Code.libraries.libldap.«utf-8-conv.c»
import OpenLDAP.Code.libraries.libldap.«utf-8.c»
import OpenLDAP.Code.libraries.libldap.«util-int.c»
import OpenLDAP.Code.libraries.libldap.«vc.c»
import OpenLDAP.Code.libraries.libldap.«version.c»
import OpenLDAP.Code.libraries.libldap.«vlvctrl.c»
import OpenLDAP.Code.libraries.libldap.«whoami.c»
import OpenLDAP.Code.libraries.liblunicode.ucdata.«ucdata.c»
import OpenLDAP.Code.libraries.liblunicode.«ucstr.c»
import OpenLDAP.Code.libraries.liblunicode.ure.«ure.c»
import OpenLDAP.Code.libraries.liblunicode.ure.«urestubs.c»
import OpenLDAP.Code.libraries.liblunicode.«version.c»
import OpenLDAP.Code.libraries.liblutil.«base64.c»
import OpenLDAP.Code.libraries.liblutil.«detach.c»
import OpenLDAP.Code.libraries.liblutil.«entropy.c»
import OpenLDAP.Code.libraries.liblutil.«getpass.c»
import OpenLDAP.Code.libraries.liblutil.«getpeereid.c»
import OpenLDAP.Code.libraries.liblutil.«lockf.c»
import OpenLDAP.Code.libraries.liblutil.«md5.c»
import OpenLDAP.Code.libraries.liblutil.«meter.c»
import OpenLDAP.Code.libraries.liblutil.«passfile.c»
import OpenLDAP.Code.libraries.liblutil.«passwd.c»
import OpenLDAP.Code.libraries.liblutil.«sasl.c»
import OpenLDAP.Code.libraries.liblutil.«sha1.c»
import OpenLDAP.Code.libraries.liblutil.«signal.c»
import OpenLDAP.Code.libraries.liblutil.«sockpair.c»
import OpenLDAP.Code.libraries.liblutil.«utils.c»
import OpenLDAP.Code.libraries.liblutil.«uuid.c»
import OpenLDAP.Code.libraries.liblutil.«version.c»
import OpenLDAP.Code.libraries.librewrite.«config.c»
import OpenLDAP.Code.libraries.librewrite.«context.c»
import OpenLDAP.Code.libraries.librewrite.«escapemap.c»
import OpenLDAP.Code.libraries.librewrite.«info.c»
import OpenLDAP.Code.libraries.librewrite.«ldapmap.c»
import OpenLDAP.Code.libraries.librewrite.«map.c»
import OpenLDAP.Code.libraries.librewrite.«params.c»
import OpenLDAP.Code.libraries.librewrite.«rule.c»
import OpenLDAP.Code.libraries.librewrite.«session.c»
import OpenLDAP.Code.libraries.librewrite.«subst.c»
import OpenLDAP.Code.libraries.librewrite.«var.c»
import OpenLDAP.Code.libraries.librewrite.«version.c»
import OpenLDAP.Code.libraries.librewrite.«xmap.c»

namespace OpenLDAP

def contractedFiles : List C99.TU := [Hash.hashABI, Hash.hashTU]

def allFiles : List C99.TU := contractedFiles ++
  [
   Liblber.Assert.sourceTU,
   Liblber.Bprint.sourceTU,
   Liblber.Debug.sourceTU,
   Liblber.Decode.sourceTU,
   Liblber.Encode.sourceTU,
   Liblber.Io.sourceTU,
   Liblber.Memory.sourceTU,
   Liblber.Options.sourceTU,
   Liblber.Sockbuf.sourceTU,
   Liblber.Stdio.sourceTU,
   Liblber.Version.sourceTU,
   Libldap.Abandon.sourceTU,
   Libldap.AccountUsability.sourceTU,
   Libldap.Add.sourceTU,
   Libldap.Addentry.sourceTU,
   Libldap.Assertion.sourceTU,
   Libldap.Avl.sourceTU,
   Libldap.Bind.sourceTU,
   Libldap.Cancel.sourceTU,
   Libldap.Charray.sourceTU,
   Libldap.Compare.sourceTU,
   Libldap.Controls.sourceTU,
   Libldap.Cyrus.sourceTU,
   Libldap.Dds.sourceTU,
   Libldap.Delete.sourceTU,
   Libldap.Deref.sourceTU,
   Libldap.Dnssrv.sourceTU,
   Libldap.Error.sourceTU,
   Libldap.Extended.sourceTU,
   Libldap.Fetch.sourceTU,
   Libldap.Filter.sourceTU,
   Libldap.Free.sourceTU,
   Libldap.Getattr.sourceTU,
   Libldap.Getdn.sourceTU,
   Libldap.Getentry.sourceTU,
   Libldap.Getvalues.sourceTU,
   Libldap.Init.sourceTU,
   Libldap.Lbase64.sourceTU,
   Libldap.LdapSync.sourceTU,
   Libldap.Ldif.sourceTU,
   Libldap.Ldifutil.sourceTU,
   Libldap.Messages.sourceTU,
   Libldap.Modify.sourceTU,
   Libldap.Modrdn.sourceTU,
   Libldap.Msctrl.sourceTU,
   Libldap.Open.sourceTU,
   Libldap.Options.sourceTU,
   Libldap.OsIp.sourceTU,
   Libldap.OsLocal.sourceTU,
   Libldap.Pagectrl.sourceTU,
   Libldap.Passwd.sourceTU,
   Libldap.Ppolicy.sourceTU,
   Libldap.Print.sourceTU,
   Libldap.Psearchctrl.sourceTU,
   Libldap.Rdwr.sourceTU,
   Libldap.References.sourceTU,
   Libldap.Request.sourceTU,
   Libldap.Result.sourceTU,
   Libldap.Rq.sourceTU,
   Libldap.Sasl.sourceTU,
   Libldap.Sbind.sourceTU,
   Libldap.Schema.sourceTU,
   Libldap.Search.sourceTU,
   Libldap.Sort.sourceTU,
   Libldap.Sortctrl.sourceTU,
   Libldap.Stctrl.sourceTU,
   Libldap.String.sourceTU,
   Libldap.Tavl.sourceTU,
   Libldap.ThrDebug.sourceTU,
   Libldap.ThrNt.sourceTU,
   Libldap.ThrPosix.sourceTU,
   Libldap.ThrPth.sourceTU,
   Libldap.ThrThr.sourceTU,
   Libldap.Threads.sourceTU,
   Libldap.Tls2.sourceTU,
   Libldap.TlsG.sourceTU,
   Libldap.TlsMt.sourceTU,
   Libldap.TlsO.sourceTU,
   Libldap.Tpool.sourceTU,
   Libldap.Turn.sourceTU,
   Libldap.Txn.sourceTU,
   Libldap.Unbind.sourceTU,
   Libldap.Url.sourceTU,
   Libldap.Utf8Conv.sourceTU,
   Libldap.Utf8.sourceTU,
   Libldap.UtilInt.sourceTU,
   Libldap.Vc.sourceTU,
   Libldap.Version.sourceTU,
   Libldap.Vlvctrl.sourceTU,
   Libldap.Whoami.sourceTU,
   Liblunicode.Ucdata.sourceTU,
   Liblunicode.Ucstr.sourceTU,
   Liblunicode.Ure.sourceTU,
   Liblunicode.Urestubs.sourceTU,
   Liblunicode.Version.sourceTU,
   Liblutil.Base64.sourceTU,
   Liblutil.Detach.sourceTU,
   Liblutil.Entropy.sourceTU,
   Liblutil.Getpass.sourceTU,
   Liblutil.Getpeereid.sourceTU,
   Liblutil.Lockf.sourceTU,
   Liblutil.Md5.sourceTU,
   Liblutil.Meter.sourceTU,
   Liblutil.Passfile.sourceTU,
   Liblutil.Passwd.sourceTU,
   Liblutil.Sasl.sourceTU,
   Liblutil.Sha1.sourceTU,
   Liblutil.Signal.sourceTU,
   Liblutil.Sockpair.sourceTU,
   Liblutil.Utils.sourceTU,
   Liblutil.Uuid.sourceTU,
   Liblutil.Version.sourceTU,
   Librewrite.Config.sourceTU,
   Librewrite.Context.sourceTU,
   Librewrite.Escapemap.sourceTU,
   Librewrite.Info.sourceTU,
   Librewrite.Ldapmap.sourceTU,
   Librewrite.Map.sourceTU,
   Librewrite.Params.sourceTU,
   Librewrite.Rule.sourceTU,
   Librewrite.Session.sourceTU,
   Librewrite.Subst.sourceTU,
   Librewrite.Var.sourceTU,
   Librewrite.Version.sourceTU,
   Librewrite.Xmap.sourceTU]

def allContracts : List (C99.FnContract Unit) := Hash.hashTUContracts

end OpenLDAP
