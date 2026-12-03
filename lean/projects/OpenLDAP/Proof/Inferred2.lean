import OpenLDAP.Proof.Inferred2.LiblberDebug
import OpenLDAP.Proof.Inferred2.LiblberDecode
import OpenLDAP.Proof.Inferred2.LiblberEncode
import OpenLDAP.Proof.Inferred2.LiblberIo
import OpenLDAP.Proof.Inferred2.LiblberMemory
import OpenLDAP.Proof.Inferred2.LibldapAbandon
import OpenLDAP.Proof.Inferred2.LibldapAdd
import OpenLDAP.Proof.Inferred2.LibldapDelete
import OpenLDAP.Proof.Inferred2.LibldapFree
import OpenLDAP.Proof.Inferred2.LibldapGetdn
import OpenLDAP.Proof.Inferred2.LibldapGetvalues
import OpenLDAP.Proof.Inferred2.LibldapInit
import OpenLDAP.Proof.Inferred2.LibldapLdapSync
import OpenLDAP.Proof.Inferred2.LibldapLdif
import OpenLDAP.Proof.Inferred2.LibldapLdifutil
import OpenLDAP.Proof.Inferred2.LibldapModify
import OpenLDAP.Proof.Inferred2.LibldapModrdn
import OpenLDAP.Proof.Inferred2.LibldapOsIp
import OpenLDAP.Proof.Inferred2.LibldapRequest
import OpenLDAP.Proof.Inferred2.LibldapSasl
import OpenLDAP.Proof.Inferred2.LibldapSchema
import OpenLDAP.Proof.Inferred2.LibldapSearch
import OpenLDAP.Proof.Inferred2.LibldapSort
import OpenLDAP.Proof.Inferred2.LibldapThrPosix
import OpenLDAP.Proof.Inferred2.LibldapThreads
import OpenLDAP.Proof.Inferred2.LibldapTls2
import OpenLDAP.Proof.Inferred2.LibldapTlsO
import OpenLDAP.Proof.Inferred2.LibldapTpool
import OpenLDAP.Proof.Inferred2.LibldapUnbind
import OpenLDAP.Proof.Inferred2.LibldapUrl
import OpenLDAP.Proof.Inferred2.LibldapUtilInt
import OpenLDAP.Proof.Inferred2.LiblunicodeUcdata
import OpenLDAP.Proof.Inferred2.LiblunicodeUre
import OpenLDAP.Proof.Inferred2.LiblunicodeUrestubs
import OpenLDAP.Proof.Inferred2.LiblutilLockf
import OpenLDAP.Proof.Inferred2.LiblutilPasswd
import OpenLDAP.Proof.Inferred2.LiblutilSockpair
import OpenLDAP.Proof.Inferred2.LibrewriteInfo
import OpenLDAP.Proof.Inferred2.LibrewriteSession

/-!
# OpenLDAP: bodies that call functions

One module per translation unit: functions without a loop that call other functions. See
`SepLogic.PCM.AutoInfer` for what the theorems assume of the callees: the specification
inferred for the callee in `OpenLDAP/Proof/Inferred/`, or a precondition the callee is handed.
-/
