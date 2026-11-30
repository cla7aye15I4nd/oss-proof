import Zlib.Proof.Inflate.Main.Dx.Chain
import Zlib.Proof.Inflate.Main.Tbl.Basic
import Zlib.Proof.Inflate.Main.Head.Inv

/-!
# `Zlib.Proof.InflateMainDxInv` — `InflateStateInv` across the decode-mode stores

`dxInvStep`: from a mode in `16199..16205` to a mode in `16199..16205`, when only `mode`,
`length`, `offset`, `extra`, `back` and `was` change, the code tables survive (`htab`) and the
new values satisfy the new mode's clause (`hmc`) and `back`'s global bound (`hbk`).
-/

namespace Zlib.Proof.InflateMain.Dx

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit
open Zlib.Proof.InflateMain Zlib.Proof.InflateMain.Tbl

set_option maxRecDepth 200000

theorem dxInvStep {ctx : IfCtx} {m m' : Mem} {os os' : OSState} {sf sf' : IfFields}
    (hinv : InflateStateInv ctx.prog.tags ctx.gEnv m ctx.strm ctx.iw)
    (h : IfStateAt ctx m sf) (h' : IfStateAt ctx m' sf')
    (hsf' : sf' = { sf with mode := sf'.mode, length := sf'.length, offset := sf'.offset, extra := sf'.extra, back := sf'.back, was := sf'.was })
    (hmo : 16199 ≤ sf.mode.toNat ∧ sf.mode.toNat ≤ 16205)
    (hmo' : (16199 ≤ sf'.mode.toNat ∧ sf'.mode.toNat ≤ 16205) ∨ sf'.mode.toNat = 16209)
    (hb : IfBase ctx m) (hb' : IfBase ctx m') (hfr : IfFrame ctx m os) (hfr' : IfFrame ctx m' os')
    (htabL : ∀ (p : Val) (r c : Nat),
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "lencode" = some p →
      CodeTableValid ctx.prog.tags m p r c false → CodeTableValid ctx.prog.tags m' p r c false)
    (htabD : ∀ (p : Val) (r c : Nat),
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "distcode" = some p →
      CodeTableValid ctx.prog.tags m p r c true →
      (∀ doff : Nat, doff ≤ 1732 → p = .ptr ctx.iw.stBid (Int64.ofNat (1384 + 4 * doff)) → doff + c ≤ 1732) →
      CodeTableValid ctx.prog.tags m' p r c true)
    (hbk : -1 ≤ sf'.back.toInt ∧ sf'.back.toInt ≤ 256)
    (hmc : (sf'.mode.toNat = 16201 → 1 ≤ sf'.length.toNat ∧ sf'.extra.toNat ≤ 15 ∧
          sf'.length.toNat + (1 <<< sf'.extra.toNat) - 1 ≤ 258 ∧ 0 ≤ sf'.back.toInt ∧ sf'.back.toInt ≤ 15) ∧
        (sf'.mode.toNat = 16202 → 1 ≤ sf'.length.toNat ∧ sf'.length.toNat ≤ 258 ∧
          sf'.was.toNat = sf'.length.toNat ∧ 0 ≤ sf'.back.toInt ∧ sf'.back.toInt ≤ 30) ∧
        (sf'.mode.toNat = 16203 → 1 ≤ sf'.length.toNat ∧ sf'.length.toNat ≤ 258 ∧ sf'.extra.toNat ≤ 15 ∧
          1 ≤ sf'.offset.toNat ∧ sf'.offset.toNat + (1 <<< sf'.extra.toNat) - 1 ≤ 32768 ∧
          sf'.length.toNat ≤ sf'.was.toNat ∧ sf'.was.toNat ≤ 258 ∧ 0 ≤ sf'.back.toInt ∧ sf'.back.toInt ≤ 45) ∧
        (sf'.mode.toNat = 16204 → 1 ≤ sf'.length.toNat ∧ sf'.length.toNat ≤ 258 ∧
          1 ≤ sf'.offset.toNat ∧ sf'.offset.toNat ≤ 32768 ∧ sf'.length.toNat ≤ sf'.was.toNat ∧
          sf'.was.toNat ≤ 258)) :
    InflateStateInv ctx.prog.tags ctx.gEnv m' ctx.strm ctx.iw := by
  have f_strm : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "strm" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "strm" :=
    fld_eq h h' (List.Mem.head _) (by rw [hsf']) (fd := ⟨"strm", 0, .typedef "z_streamp" (.ptr (.typedef "z_stream" (.structTy "z_stream_s"))), 8, 8⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have r_mode : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
      some (.int .u32 sf'.mode) :=
    IfStateAt.readField_of h' (List.Mem.tail _ (List.Mem.head _)) (fd := ⟨"mode", 8, .typedef "inflate_mode" (.int .u32), 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have f_last : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "last" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "last" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (by rw [hsf']) (fd := ⟨"last", 12, .int .i32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have f_wrap : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "wrap" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "wrap" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (by rw [hsf']) (fd := ⟨"wrap", 16, .int .i32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have f_reqwrap : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "reqwrap" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "reqwrap" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (by rw [hsf']) (fd := ⟨"reqwrap", 20, .int .i32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have f_havedict : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "havedict" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "havedict" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) (by rw [hsf']) (fd := ⟨"havedict", 24, .int .i32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have r_flags : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "flags" =
      some (.int .i32 sf'.flags) :=
    IfStateAt.readField_of h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (fd := ⟨"flags", 28, .int .i32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have r_dmax : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "dmax" =
      some (.int .u32 sf'.dmax) :=
    IfStateAt.readField_of h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (fd := ⟨"dmax", 32, .int .u32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have r_check : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "check" =
      some (.int .u64 sf'.check) :=
    IfStateAt.readField_of h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (fd := ⟨"check", 40, .int .u64, 8, 8⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have r_total : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "total" =
      some (.int .u64 sf'.total) :=
    IfStateAt.readField_of h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) (fd := ⟨"total", 48, .int .u64, 8, 8⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have f_head : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "head" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "head" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))) (by rw [hsf']) (fd := ⟨"head", 56, .typedef "gz_headerp" (.ptr (.typedef "gz_header" (.structTy "gz_header_s"))), 8, 8⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have f_reqbits : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "reqbits" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "reqbits" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (by rw [hsf']) (fd := ⟨"reqbits", 64, .int .u32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have r_wbits : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "wbits" =
      some (.int .u32 sf'.wbits) :=
    IfStateAt.readField_of h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) (fd := ⟨"wbits", 68, .int .u32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have f_wsize : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "wsize" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "wsize" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))) (by rw [hsf']) (fd := ⟨"wsize", 72, .int .u32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have f_whave : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "whave" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "whave" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))) (by rw [hsf']) (fd := ⟨"whave", 76, .int .u32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have f_wnext : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "wnext" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "wnext" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (by rw [hsf']) (fd := ⟨"wnext", 80, .int .u32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have f_window : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "window" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "window" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))) (by rw [hsf']) (fd := ⟨"window", 88, .ptr (.int .u8), 8, 8⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have f_hold : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "hold" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "hold" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))) (by rw [hsf']) (fd := ⟨"hold", 96, .int .u64, 8, 8⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have f_bits : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "bits" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "bits" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))) (by rw [hsf']) (fd := ⟨"bits", 104, .int .u32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have r_length : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "length" =
      some (.int .u32 sf'.length) :=
    IfStateAt.readField_of h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))) (fd := ⟨"length", 108, .int .u32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have r_offset : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "offset" =
      some (.int .u32 sf'.offset) :=
    IfStateAt.readField_of h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))) (fd := ⟨"offset", 112, .int .u32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have r_extra : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "extra" =
      some (.int .u32 sf'.extra) :=
    IfStateAt.readField_of h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))) (fd := ⟨"extra", 116, .int .u32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have f_lencode : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "lencode" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "lencode" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))) (by rw [hsf']) (fd := ⟨"lencode", 120, .ptr codeConstTy, 8, 8⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have f_distcode : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "distcode" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "distcode" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))) (by rw [hsf']) (fd := ⟨"distcode", 128, .ptr codeConstTy, 8, 8⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have f_lenbits : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "lenbits" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "lenbits" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))) (by rw [hsf']) (fd := ⟨"lenbits", 136, .int .u32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have f_distbits : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "distbits" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "distbits" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))) (by rw [hsf']) (fd := ⟨"distbits", 140, .int .u32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have f_ncode : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "ncode" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "ncode" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))) (by rw [hsf']) (fd := ⟨"ncode", 144, .int .u32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have f_nlen : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "nlen" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "nlen" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))) (by rw [hsf']) (fd := ⟨"nlen", 148, .int .u32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have f_ndist : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "ndist" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "ndist" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))) (by rw [hsf']) (fd := ⟨"ndist", 152, .int .u32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have f_have : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "have" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "have" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))) (by rw [hsf']) (fd := ⟨"have", 156, .int .u32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have f_next : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "next" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "next" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))) (by rw [hsf']) (fd := ⟨"next", 160, .ptr codeCTy, 8, 8⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have f_sane : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "sane" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "sane" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))))) (by rw [hsf']) (fd := ⟨"sane", 8312, .int .i32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have r_back : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "back" =
      some (.int .i32 sf'.back) :=
    IfStateAt.readField_of h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))))) (fd := ⟨"back", 8316, .int .i32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have r_was : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "was" =
      some (.int .u32 sf'.was) :=
    IfStateAt.readField_of h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))))))) (fd := ⟨"was", 8320, .int .u32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have hm8 : 16181 ≤ sf'.mode.toNat ∧ sf'.mode.toNat ≤ 16208 → 8 ≤ sf'.wbits.toNat := by
    intro _
    have hw := InflateStateInv.wbits8 hinv (md := sf.mode.toNat) h.readNat_mode (by omega)
      (w := sf.wbits.toNat) (by
        unfold readNatField?
        rw [IfStateAt.readField_of h (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) (fd := ⟨"wbits", 68, .int .u32, 4, 4⟩)
          (by zlib_schema_field_tac) rfl (fun _ => rfl)]
        rfl)
    rw [hsf']; exact hw
  have hcl0 := (tlModeCl_of_inv hinv) sf.mode.toNat h.readNat_mode
  rcases hinv with ⟨_, hdisj, _, _, _, _, hstrm, _, hlast, hwrap, hreqw,
    hhd, _, _, _, _, hhead, hwin, hsc, hnext, hcodes, _⟩
  have hrm : readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "mode" =
      some sf'.mode.toNat := by unfold readNatField?; rw [r_mode]; rfl
  have hrw' : readNatField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "wbits" =
      some sf'.wbits.toNat := by unfold readNatField?; rw [r_wbits]; rfl
  have hrwo : readNatField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "wbits" =
      some sf.wbits.toNat := by
    unfold readNatField?
    rw [IfStateAt.readField_of h (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))) (fd := ⟨"wbits", 68, .int .u32, 4, 4⟩)
      (by zlib_schema_field_tac) rfl (fun _ => rfl)]
    rfl
  obtain ⟨stblk, hstb, hk, hp, hsz, hal, _⟩ := hb'.st_meta
  refine ⟨⟨stblk, hstb, hk, hp, hsz, hal⟩, hdisj, hb'.s_state, hb'.s_zalloc, hb'.s_zfree,
    hb'.s_opaque, ?_, ⟨_, hrm, by rcases hmo' with ⟨_, _⟩ | _ <;> omega, by rcases hmo' with ⟨_, _⟩ | _ <;> omega,
      fun h16 => absurd h16 (by rcases hmo' with ⟨_, _⟩ | _ <;> omega)⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f_strm]; exact hstrm
  · rw [int_eq_of f_last]; exact hlast
  · rw [int_eq_of f_wrap]; exact hwrap
  · rw [int_eq_of f_reqwrap]; exact hreqw
  · rw [int_eq_of f_havedict]; exact hhd
  · exact ⟨_, by unfold readIntField?; rw [r_flags]; rfl⟩
  · exact ⟨_, by unfold readNatField?; rw [r_dmax]; rfl⟩
  · exact ⟨_, by unfold readNatField?; rw [r_check]; rfl⟩
  · exact ⟨_, by unfold readNatField?; rw [r_total]; rfl⟩
  · rw [f_head]; exact hhead
  · rcases hwin with ⟨rb, wb, ws, wh, wn, wr, rwr, md,
      hrb, hwb, hws, hwh, hwn, hwr, hrwr, hmd, hrb_b, hwb_b, hrw_b, hw_b, _, hmatch⟩
    have hwbe : wb = sf.wbits.toNat := by rw [hwb] at hrwo; exact Option.some.inj hrwo
    subst hwbe
    refine ⟨rb, sf'.wbits.toNat, ws, wh, wn, wr, rwr, sf'.mode.toNat,
      by rw [nat_eq_of f_reqbits]; exact hrb, hrw', by rw [nat_eq_of f_wsize]; exact hws,
      by rw [nat_eq_of f_whave]; exact hwh, by rw [nat_eq_of f_wnext]; exact hwn,
      by rw [int_eq_of f_wrap]; exact hwr, by rw [int_eq_of f_reqwrap]; exact hrwr, hrm,
      hrb_b, ?_, hrw_b, ?_, hm8, ?_⟩
    · rw [hsf']; exact hwb_b
    · intro hw0; rw [hsf']; exact hw_b hw0
    · cases hw_eq : ctx.iw.win? with
      | none =>
        rw [hw_eq] at hmatch
        obtain ⟨hwf, r1, r2, r3⟩ := hmatch
        exact ⟨by rw [f_window]; exact hwf, r1, r2, r3⟩
      | some winb =>
        rw [hw_eq] at hmatch
        rcases hmatch with ⟨h1, h2, hwf, wblk, hmb, rest⟩
        have hsame : sf'.wbits = sf.wbits := by rw [hsf']
        have hwin_blk : m'.blocks winb = m.blocks winb :=
          (hb'.win_blk winb hw_eq).2.trans (hb.win_blk winb hw_eq).2.symm
        rw [hsame]
        exact ⟨h1, h2, by rw [f_window]; exact hwf, wblk, hwin_blk ▸ hmb, rest⟩
  · rcases hsc with ⟨ho, bi, le, off, ex, lb, db, nc, nl, nd, hv, sn, bk, ws,
      h1, h2, h2b, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12b, h13, h13b, h13c, h14⟩
    refine ⟨ho, bi, sf'.length.toNat, sf'.offset.toNat, sf'.extra.toNat, lb, db, nc, nl, nd, hv, sn,
      sf'.back.toInt, sf'.was.toNat, ?_⟩
    rw [nat_eq_of f_hold, nat_eq_of f_bits,
      nat_eq_of f_lenbits, nat_eq_of f_distbits, nat_eq_of f_ncode, nat_eq_of f_nlen,
      nat_eq_of f_ndist, nat_eq_of f_have, int_eq_of f_sane]
    exact ⟨h1, h2, h2b, by unfold readNatField?; rw [r_length]; rfl,
      by unfold readNatField?; rw [r_offset]; rfl, by unfold readNatField?; rw [r_extra]; rfl,
      h6, h7, h8, h9, h10, h11, h12, h12b, by unfold readIntField?; rw [r_back]; rfl, hbk.1, hbk.2,
      by unfold readNatField?; rw [r_was]; rfl⟩
  · rw [f_next]; exact hnext
  · rcases hcodes with ⟨lc, dc, hlc, hdc, hcds⟩
    refine ⟨lc, dc, by rw [f_lencode]; exact hlc, by rw [f_distcode]; exact hdc, ?_⟩
    rcases hcds with ⟨rfl, doff, rfl, hdoff⟩ |
      ⟨b_lf, blk_lf, b_df, blk_df, hlu_lf, hm_lf, hk_lf, hp_lf, rfl, hlu_df, hm_df, hk_df, hp_df, rfl⟩
    · exact Or.inl ⟨rfl, doff, rfl, hdoff⟩
    · have hlf0 : (ctx.m0.blocks b_lf).isSome = true := by
        rcases ctx.h.lenfix_prop with ⟨b', blk', hlu', hm0b, _⟩
        rw [hlu_lf] at hlu'; cases hlu'; rw [hm0b]; rfl
      have hdf0 : (ctx.m0.blocks b_df).isSome = true := by
        rcases ctx.h.distfix_prop with ⟨b', blk', hlu', hm0b, _⟩
        rw [hlu_df] at hlu'; cases hlu'; rw [hm0b]; rfl
      exact Or.inr ⟨b_lf, blk_lf, b_df, blk_df, hlu_lf,
        (m0_block_pinned hfr hfr' hlf0 hm_lf hp_lf).symm ▸ hm_lf, hk_lf, hp_lf, rfl, hlu_df,
        (m0_block_pinned hfr hfr' hdf0 hm_df hp_df).symm ▸ hm_df, hk_df, hp_df, rfl⟩
  · intro mode hmd
    rw [hrm] at hmd
    have hme : mode = sf'.mode.toNat := (Option.some.inj hmd).symm
    subst hme
    refine ⟨fun h1 => by rcases hmo' with ⟨_, _⟩ | _ <;> omega,
      fun h1 => by rcases hmo' with ⟨_, _⟩ | _ <;> omega, fun _ => ?_⟩
    obtain ⟨lcode, dcode, lb, db, _, _, _, _, _, g1, g2, g3, g4, _, _, _, _, _, g10, g11,
      ⟨lcnt, hlct, hlc1332⟩, ⟨dcnt, hdct, hdlay⟩, _, _, _, _⟩ := hcl0.2.2 hmo
    obtain ⟨m1, m2, m3, m4⟩ := hmc
    refine ⟨lcode, dcode, lb, db, sf'.length.toNat, sf'.offset.toNat, sf'.extra.toNat, sf'.was.toNat,
      sf'.back.toInt, by rw [f_lencode]; exact g1, by rw [f_distcode]; exact g2,
      by rw [nat_eq_of f_lenbits]; exact g3, by rw [nat_eq_of f_distbits]; exact g4,
      by unfold readNatField?; rw [r_length]; rfl, by unfold readNatField?; rw [r_offset]; rfl,
      by unfold readNatField?; rw [r_extra]; rfl, by unfold readNatField?; rw [r_was]; rfl,
      by unfold readIntField?; rw [r_back]; rfl, g10, g11,
      ⟨lcnt, htabL _ _ _ g1 hlct, hlc1332⟩, ⟨dcnt, htabD _ _ _ g2 hdct hdlay, hdlay⟩,
      m1, m2, m3, m4⟩

end Zlib.Proof.InflateMain.Dx
