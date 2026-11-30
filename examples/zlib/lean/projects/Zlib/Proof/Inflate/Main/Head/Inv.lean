import Zlib.Proof.Inflate.Main.Head.Base

/-!
# `Zlib.Proof.InflateMainHeadInv` — proof of the transfer lemma `IfInvStep` (gap G11)

`InflateStateInv` survives the header-mode scalar stores (`mode`, `wbits`, `check`, `dmax`,
`flags`, `length`) given `IfStateAt` at both memories, `IfBase` at both, and `IfFrame` at both.
Every unchanged field is transported through `ifFieldTable` (`fld_eq`); the decode-mode clauses
are vacuous for the new mode; the window block is pinned to `mIn` by `IfBase.win_blk`; the
`lenfix` / `distfix` blocks are pinned to `m0` by `LibGlobalsOk.roGlobals`.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

set_option maxRecDepth 200000

theorem IfStateAt.readField_of {ctx : IfCtx} {m : Mem} {sf : IfFields} (h : IfStateAt ctx m sf)
    {e : Nat × Nat × CTy × (IfFields → Val)} (he : e ∈ ifFieldTable) {fld : String} {fd : FieldDesc}
    (hf : inflateStateSchema.field? fld = some fd) (hoff : fd.off = e.1)
    (hty : ∀ mm : Mem, Sem.readVal ctx.prog.tags mm ctx.iw.stBid (Int64.ofNat e.1) fd.ty =
      Sem.readVal ctx.prog.tags mm ctx.iw.stBid (Int64.ofNat e.1) e.2.2.1) :
    readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld = some (e.2.2.2 sf) := by
  have := readField?_state_eq (ctx := ctx) (m := m) hf
  unfold IfCtx.st at this
  rw [this, hoff, hty]; exact h e he

theorem fld_eq {ctx : IfCtx} {m m' : Mem} {sf sf' : IfFields} (h : IfStateAt ctx m sf)
    (h' : IfStateAt ctx m' sf') {e : Nat × Nat × CTy × (IfFields → Val)} (he : e ∈ ifFieldTable)
    (hv : e.2.2.2 sf' = e.2.2.2 sf) {fld : String} {fd : FieldDesc}
    (hf : inflateStateSchema.field? fld = some fd) (hoff : fd.off = e.1)
    (hty : ∀ mm : Mem, Sem.readVal ctx.prog.tags mm ctx.iw.stBid (Int64.ofNat e.1) fd.ty =
      Sem.readVal ctx.prog.tags mm ctx.iw.stBid (Int64.ofNat e.1) e.2.2.1) :
    readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" fld =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" fld := by
  rw [IfStateAt.readField_of h' he hf hoff hty, IfStateAt.readField_of h he hf hoff hty, hv]

theorem nat_eq_of {tags : TypeEnv} {m m' : Mem} {p : Val} {fld : String}
    (h : readField? tags m' p "inflate_state" fld = readField? tags m p "inflate_state" fld) :
    readNatField? tags m' p "inflate_state" fld = readNatField? tags m p "inflate_state" fld := by
  unfold readNatField?; rw [h]

theorem int_eq_of {tags : TypeEnv} {m m' : Mem} {p : Val} {fld : String}
    (h : readField? tags m' p "inflate_state" fld = readField? tags m p "inflate_state" fld) :
    readIntField? tags m' p "inflate_state" fld = readIntField? tags m p "inflate_state" fld := by
  unfold readIntField?; rw [h]

/-- `lenfix` / `distfix`-style blocks of `m0` are pinned across the loop. -/
theorem m0_block_pinned {ctx : IfCtx} {m m' : Mem} {os os' : OSState}
    (hfr : IfFrame ctx m os) (hfr' : IfFrame ctx m' os') {b : BlockId} {blk : Block}
    (hm0 : (ctx.m0.blocks b).isSome = true) (hb : m.blocks b = some blk) (hp : blk.perm = .ro) :
    m'.blocks b = m.blocks b := by
  have hne : b ≠ ctx.os0.errnoBlk := by
    intro he
    obtain ⟨eblk, heb, _, _, hep, _⟩ := hfr.libOk.2.2.errnoValid
    have : os = ctx.osIn := hfr.os_eq
    have hos : os.errnoBlk = ctx.os0.errnoBlk := by
      rw [hfr.libOk.2.2.errnoBlkEq]
    rw [hos, ← he, hb] at heb; cases heb; rw [hp] at hep; cases hep
  rw [hfr'.libOk.2.2.roGlobals b hm0 hne, hfr.libOk.2.2.roGlobals b hm0 hne]

theorem ifInvStep_holds (ctx : IfCtx) : IfInvStep ctx := by
  intro m m' os os' sf sf' hinv h h' hst hb hb' hfr hfr'
  obtain ⟨hsf', hmlo, hmhi, hmdec, hwb', hm8, hm180⟩ := hst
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
  have f_offset : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "offset" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "offset" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))) (by rw [hsf']) (fd := ⟨"offset", 112, .int .u32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have f_extra : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "extra" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "extra" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))) (by rw [hsf']) (fd := ⟨"extra", 116, .int .u32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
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
  have f_back : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "back" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "back" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))))) (by rw [hsf']) (fd := ⟨"back", 8316, .int .i32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
  have f_was : readField? ctx.prog.tags m' (.ptr ctx.iw.stBid 0) "inflate_state" "was" =
      readField? ctx.prog.tags m (.ptr ctx.iw.stBid 0) "inflate_state" "was" :=
    fld_eq h h' (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))))))) (by rw [hsf']) (fd := ⟨"was", 8320, .int .u32, 4, 4⟩) (by zlib_schema_field_tac) rfl (fun _ => rfl)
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
    hb'.s_opaque, ?_, ⟨_, hrm, hmlo, hmhi, fun h => absurd h hm180⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    · rcases hwb' with he | ⟨_, h1, h2⟩
      · rw [he]; exact hwb_b
      · exact Or.inr ⟨h1, h2⟩
    · intro hw0
      rcases hwb' with he | ⟨h0, h1, _⟩
      · rw [he]; exact hw_b hw0
      · exact h1
    · cases hw_eq : ctx.iw.win? with
      | none =>
        rw [hw_eq] at hmatch
        obtain ⟨hwf, r1, r2, r3⟩ := hmatch
        exact ⟨by rw [f_window]; exact hwf, r1, r2, r3⟩
      | some winb =>
        rw [hw_eq] at hmatch
        rcases hmatch with ⟨h1, h2, hwf, wblk, hmb, rest⟩
        have hsame : sf'.wbits = sf.wbits := by
          rcases hwb' with he | ⟨h0, _, _⟩
          · exact he
          · rw [h0] at h1; exact absurd h1 (by decide)
        have hwin_blk : m'.blocks winb = m.blocks winb :=
          (hb'.win_blk winb hw_eq).2.trans (hb.win_blk winb hw_eq).2.symm
        rw [hsame]
        exact ⟨h1, h2, by rw [f_window]; exact hwf, wblk, hwin_blk ▸ hmb, rest⟩
  · rcases hsc with ⟨ho, bi, le, off, ex, lb, db, nc, nl, nd, hv, sn, bk, ws,
      h1, h2, h2b, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h12b, h13, h13b, h13c, h14⟩
    refine ⟨ho, bi, sf'.length.toNat, off, ex, lb, db, nc, nl, nd, hv, sn, bk, ws, ?_⟩
    rw [nat_eq_of f_hold, nat_eq_of f_bits, nat_eq_of f_offset, nat_eq_of f_extra,
      nat_eq_of f_lenbits, nat_eq_of f_distbits, nat_eq_of f_ncode, nat_eq_of f_nlen,
      nat_eq_of f_ndist, nat_eq_of f_have, int_eq_of f_sane, int_eq_of f_back, nat_eq_of f_was]
    exact ⟨h1, h2, h2b, by unfold readNatField?; rw [r_length]; rfl, h4, h5, h6, h7, h8, h9, h10,
      h11, h12, h12b, h13, h13b, h13c, h14⟩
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
    refine ⟨fun h1 => absurd ⟨by omega, by omega⟩ hmdec, fun h1 => absurd ⟨by omega, by omega⟩ hmdec,
      fun h1 => absurd ⟨by omega, by omega⟩ hmdec⟩

end Zlib.Proof.InflateMain
