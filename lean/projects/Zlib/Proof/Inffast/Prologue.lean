import Zlib.Proof.Inffast.Leave

namespace Zlib.Proof

open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Inffast

/-! ### 3b. `InffastCtx.of_pre` & Prologue (`ss[0..41]`) -/

theorem readField?_eq_readVal {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {st fld : String} {foff : Nat} {fty : CTy} {v : Val}
    (hfl : fieldLayout? tags (.structTy st) fld = some (foff, fty))
    (hr : readField? tags m (.ptr b off) st fld = some v) :
    Sem.readVal tags m b (Int64.ofInt (off.toInt + foff)) fty = some v := by
  simpa [readField?, hfl, bind, Option.bind] using hr

theorem readNatField?_u32_readVal {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {st fld : String} {foff : Nat} {fty : CTy} {n : Nat}
    (hfl : fieldLayout? tags (.structTy st) fld = some (foff, fty))
    (hunq : fty.unqual = .int .u32)
    (hr : readNatField? tags m (.ptr b off) st fld = some n) :
    Sem.readVal tags m b (Int64.ofInt (off.toInt + foff)) fty =
      some (.int .u32 (BitVec.ofNat 32 n)) ∧ n < 2 ^ 32 := by
  unfold readNatField? at hr
  cases hrf : readField? tags m (.ptr b off) st fld with
  | none => simp [hrf] at hr
  | some v =>
    simp only [hrf, bind, Option.bind] at hr
    have hrv := readField?_eq_readVal hfl hrf
    have hrv' := hrv
    unfold Sem.readVal at hrv'
    rw [hunq] at hrv'
    dsimp only [CTy.unqual, CTy.intKind?, Option.bind_eq_bind, Option.bind_some, guard,
      Option.pure_def] at hrv'
    rcases hm : m.blocks b with _ | blk <;> rw [hm] at hrv'
    · cases hrv'
    · dsimp only [Option.bind_some] at hrv'
      split at hrv'
      · cases hrb : m.readBytes b (Int64.ofInt (off.toInt + foff)) IntKind.u32.bytes with
        | none => rw [hrb] at hrv'; cases hrv'
        | some bs =>
          rw [hrb] at hrv'
          dsimp only [Option.bind_some] at hrv'
          cases hdec : Mem.decodeInt .u32 bs with
          | none => rw [hdec] at hrv'; cases hrv'
          | some bv =>
            rw [hdec] at hrv'
            simp only [Option.bind_some, Option.some.injEq] at hrv'
            subst hrv'
            simp only [IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq] at hr
            subst hr
            have hbv_eq : bv = BitVec.ofNat IntKind.u32.bits bv.toNat :=
              BitVec.eq_of_toNat_eq (by simp)
            have hbv_eq' : Val.int .u32 bv = Val.int .u32 (BitVec.ofNat 32 bv.toNat) :=
              congrArg (Val.int .u32) hbv_eq
            refine ⟨?_, bv.isLt⟩
            rw [← hbv_eq']
            exact hrv
      · cases hrv'

theorem readNatField?_u64_readVal {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {st fld : String} {foff : Nat} {fty : CTy} {n : Nat}
    (hfl : fieldLayout? tags (.structTy st) fld = some (foff, fty))
    (hunq : fty.unqual = .int .u64)
    (hr : readNatField? tags m (.ptr b off) st fld = some n) :
    Sem.readVal tags m b (Int64.ofInt (off.toInt + foff)) fty =
      some (.int .u64 (BitVec.ofNat 64 n)) ∧ n < 2 ^ 64 := by
  unfold readNatField? at hr
  cases hrf : readField? tags m (.ptr b off) st fld with
  | none => simp [hrf] at hr
  | some v =>
    simp only [hrf, bind, Option.bind] at hr
    have hrv := readField?_eq_readVal hfl hrf
    have hrv' := hrv
    unfold Sem.readVal at hrv'
    rw [hunq] at hrv'
    dsimp only [CTy.unqual, CTy.intKind?, Option.bind_eq_bind, Option.bind_some, guard,
      Option.pure_def] at hrv'
    rcases hm : m.blocks b with _ | blk <;> rw [hm] at hrv'
    · cases hrv'
    · dsimp only [Option.bind_some] at hrv'
      split at hrv'
      · cases hrb : m.readBytes b (Int64.ofInt (off.toInt + foff)) IntKind.u64.bytes with
        | none => rw [hrb] at hrv'; cases hrv'
        | some bs =>
          rw [hrb] at hrv'
          dsimp only [Option.bind_some] at hrv'
          cases hdec : Mem.decodeInt .u64 bs with
          | none => rw [hdec] at hrv'; cases hrv'
          | some bv =>
            rw [hdec] at hrv'
            simp only [Option.bind_some, Option.some.injEq] at hrv'
            subst hrv'
            simp only [IntKind.signed, Bool.not_false, ↓reduceIte, Option.some.injEq] at hr
            subst hr
            have hbv_eq : bv = BitVec.ofNat IntKind.u64.bits bv.toNat :=
              BitVec.eq_of_toNat_eq (by simp)
            have hbv_eq' : Val.int .u64 bv = Val.int .u64 (BitVec.ofNat 64 bv.toNat) :=
              congrArg (Val.int .u64) hbv_eq
            refine ⟨?_, bv.isLt⟩
            rw [← hbv_eq']
            exact hrv
      · cases hrv'

theorem readIntField?_i32_readVal {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {st fld : String} {foff : Nat} {fty : CTy} {z : Int}
    (hfl : fieldLayout? tags (.structTy st) fld = some (foff, fty))
    (hunq : fty.unqual = .int .i32)
    (hr : readIntField? tags m (.ptr b off) st fld = some z) :
    Sem.readVal tags m b (Int64.ofInt (off.toInt + foff)) fty =
      some (.int .i32 (BitVec.ofInt 32 z)) := by
  unfold readIntField? at hr
  cases hrf : readField? tags m (.ptr b off) st fld with
  | none => simp [hrf] at hr
  | some v =>
    simp only [hrf, bind, Option.bind] at hr
    have hrv := readField?_eq_readVal hfl hrf
    have hrv' := hrv
    unfold Sem.readVal at hrv'
    rw [hunq] at hrv'
    dsimp only [CTy.unqual, CTy.intKind?, Option.bind_eq_bind, Option.bind_some, guard,
      Option.pure_def] at hrv'
    rcases hm : m.blocks b with _ | blk <;> rw [hm] at hrv'
    · cases hrv'
    · dsimp only [Option.bind_some] at hrv'
      split at hrv'
      · cases hrb : m.readBytes b (Int64.ofInt (off.toInt + foff)) IntKind.i32.bytes with
        | none => rw [hrb] at hrv'; cases hrv'
        | some bs =>
          rw [hrb] at hrv'
          dsimp only [Option.bind_some] at hrv'
          cases hdec : Mem.decodeInt .i32 bs with
          | none => rw [hdec] at hrv'; cases hrv'
          | some bv =>
            rw [hdec] at hrv'
            simp only [Option.bind_some, Option.some.injEq] at hrv'
            subst hrv'
            simp only [Option.some.injEq] at hr
            subst hr
            have hbv_eq : bv = BitVec.ofInt IntKind.i32.bits bv.toInt := (BitVec.ofInt_toInt).symm
            have hbv_eq' : Val.int .i32 bv = Val.int .i32 (BitVec.ofInt 32 bv.toInt) :=
              congrArg (Val.int .i32) hbv_eq
            rw [← hbv_eq']
            exact hrv
      · cases hrv'

theorem readNatField?_to_readIntField?_i32 {tags : TypeEnv} {m : Mem} {p : Val}
    {st fld : String} {n : Nat}
    (hr : readNatField? tags m p st fld = some n)
    (hi : ∃ b off foff fty, p = .ptr b off ∧
      fieldLayout? tags (.structTy st) fld = some (foff, fty) ∧ fty.unqual = .int .i32) :
    readIntField? tags m p st fld = some (n : Int) := by
  rcases hi with ⟨b, off, foff, fty, rfl, hfl, hunq⟩
  unfold readNatField? at hr
  unfold readIntField?
  cases hrf : readField? tags m (.ptr b off) st fld with
  | none => simp [hrf] at hr
  | some v =>
    simp only [hrf, bind, Option.bind] at hr ⊢
    rcases v with _ | _ | ⟨k, bv⟩ | ⟨_, _⟩ | _ | _ | _
    · simp at hr
    · simp at hr
    · have hk : k = .i32 := by
        have hrv := readField?_eq_readVal hfl hrf
        unfold Sem.readVal at hrv; rw [hunq] at hrv
        dsimp only [CTy.unqual, CTy.intKind?, Option.bind_eq_bind, Option.bind_some, guard,
          Option.pure_def] at hrv
        rcases hm : m.blocks b with _ | blk <;> rw [hm] at hrv
        · cases hrv
        · dsimp only [Option.bind_some] at hrv
          split at hrv
          · cases hrb : m.readBytes b (Int64.ofInt (off.toInt + foff)) IntKind.i32.bytes with
            | none => rw [hrb] at hrv; cases hrv
            | some bs =>
              rw [hrb] at hrv; dsimp only [Option.bind_some] at hrv
              cases hdec : Mem.decodeInt .i32 bs with
              | none => rw [hdec] at hrv; cases hrv
              | some bv' => rw [hdec] at hrv; cases hrv; rfl
          · cases hrv
      subst hk
      simp only [IntKind.signed, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr
      by_cases hnonneg : 0 ≤ bv.toInt
      · simp only [hnonneg, ↓reduceIte, Option.some.injEq] at hr
        subst hr
        simp [Int.toNat_of_nonneg hnonneg]
      · simp [hnonneg] at hr
    · simp at hr
    · simp at hr
    · simp at hr
    · simp at hr

theorem structAt_zStream_of_cell {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    (htags : tags = (progOfTUs Zlib.allFiles).tags)
    (hc : TypedCell tags m (.ptr b off) (.structTy "z_stream_s")) :
    StructAt tags m b off zStreamSchema true FieldVals.empty := by
  have hok : StructLayoutOK tags zStreamSchema := htags ▸ zStreamLayoutOK
  rcases hc with ⟨b', off', blk, hptr, hb, hrw, hin, hal⟩
  cases hptr
  have hsz := hok.sizeEq
  have hal_eq := hok.alignEq
  have hty : zStreamSchema.ty = .structTy "z_stream_s" := rfl
  rw [hty] at hsz hal_eq
  refine ⟨hok, ⟨blk, hb, fun _ => hrw, ?_, ?_⟩, fun _ _ _ hv => by simp at hv⟩
  · rw [← hsz]; exact hin
  · rw [← hal_eq]; exact hal

theorem structAt_inflateState_of_heapRwBlock {tags : TypeEnv} {m : Mem} {b : BlockId}
    (htags : tags = (progOfTUs Zlib.allFiles).tags)
    (hrw : HeapRwBlock m b 8328 8)
    (hba : ∀ blk, m.blocks b = some blk → blk.baseAddr.toNat % 8 = 0) :
    StructAt tags m b 0 inflateStateSchema true FieldVals.empty := by
  rcases hrw with ⟨blk, hb, _, hperm, hsz, _⟩
  have hok : StructLayoutOK tags inflateStateSchema := htags ▸ inflateStateLayoutOK
  have hba8 : blk.baseAddr.toNat % 8 = 0 := hba blk hb
  refine ⟨hok, ⟨blk, hb, fun _ => hperm, ?_, ?_⟩, fun _ _ _ hv => by simp at hv⟩
  · rw [inBounds_iff]; refine ⟨by decide, by simpa [inflateStateSchema] using hsz⟩
  · have hz0 : (0 : Int64).toInt = 0 := rfl
    have hal_eq : inflateStateSchema.align = 8 := rfl
    simp [Mem.isAligned, hz0, hal_eq, hba8]

theorem baseAddr_mod8_of_readVal_96 {tags : TypeEnv} {m : Mem} {b : BlockId} {fty : CTy} {v : Val}
    (hrv : Sem.readVal tags m b (Int64.ofInt ((0 : Int64).toInt + 96)) fty = some v)
    (hunq : fty.unqual = .int .u64) :
    ∀ blk, m.blocks b = some blk → blk.baseAddr.toNat % 8 = 0 := by
  intro blk hb
  unfold Sem.readVal at hrv
  rw [hunq] at hrv
  dsimp only [CTy.unqual, CTy.intKind?, Option.bind_eq_bind, Option.bind_some, guard,
    Option.pure_def] at hrv
  rw [hb] at hrv
  dsimp only [Option.bind_some] at hrv
  split at hrv
  · rename_i hal
    have hoff : (Int64.ofInt ((0 : Int64).toInt + 96)).toInt.toNat = 96 := by decide
    have hal_u64 : IntKind.u64.align = 8 := rfl
    simp only [Mem.isAligned, hoff, hal_u64, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hal
    omega
  · cases hrv

theorem evalPtrAdd_block_u8 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {blk : Block} {el : CTy} {k : Nat}
    (hb : m.blocks b = some blk) (h0 : 0 ≤ off.toInt) (hk : off.toInt.toNat + k ≤ blk.size)
    (hel : el.unqual = .int .u8) :
    Sem.evalPtrAdd cfg tags m (.ptr b off) el k =
      some (.ptr b (Int64.ofInt (off.toInt + k))) := by
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hsz_ty : sizeofTy tags el = 1 := by rw [← sizeofTy_unqual, hel, sizeofTy_int]; decide
  have hmax : max (1 : Int) (sizeofTy tags el : Int) = 1 := by rw [hsz_ty]; rfl
  unfold Sem.evalPtrAdd
  rw [hmax]
  have h2 : (0 : Int) ≤ off.toInt + (k : Int) * (1 : Int) ∧ off.toInt + (k : Int) * (1 : Int) ≤ (blk.size : Int) := by omega
  simp only [hb, h2, Option.bind_eq_bind, Option.bind_some,
    guard, ↓reduceIte, Option.pure_def, decide_true, Bool.and_self]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · by_cases hallow : cfg.allowAddZeroAny = true <;> simp [hallow]
  · have hzero : (((k : Int) == 0) && cfg.allowAddZeroAny) = false := by
      have hk_ne : ((k : Int) == 0) = false := beq_false_of_ne (by omega)
      simp [hk_ne]
    simp [hzero]

theorem evalPtrSub_block_u8 {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {b : BlockId} {off : Int64} {blk : Block} {el : CTy} {k : Nat}
    (hb : m.blocks b = some blk) (h0 : 0 ≤ off.toInt) (hoff : off.toInt.toNat ≤ blk.size)
    (hk : k ≤ off.toInt.toNat) (hel : el.unqual = .int .u8) :
    Sem.evalPtrAdd cfg tags m (.ptr b off) el (-(k : Int)) =
      some (.ptr b (Int64.ofInt (off.toInt - k))) := by
  have hszlt := blk.sizeLt; rw [ptrDiffLimit_val] at hszlt
  have hsz_ty : sizeofTy tags el = 1 := by rw [← sizeofTy_unqual, hel, sizeofTy_int]; decide
  have hmax : max (1 : Int) (sizeofTy tags el : Int) = 1 := by rw [hsz_ty]; rfl
  unfold Sem.evalPtrAdd
  rw [hmax]
  have h2 : (0 : Int) ≤ off.toInt + -(k : Int) * (1 : Int) ∧ off.toInt + -(k : Int) * (1 : Int) ≤ (blk.size : Int) := by omega
  simp only [hb, h2, Option.bind_eq_bind, Option.bind_some,
    guard, ↓reduceIte, Option.pure_def, decide_true, Bool.and_self, Int.sub_eq_add_neg]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · by_cases hallow : cfg.allowAddZeroAny = true <;> simp [hallow]
  · have hzero : ((-(k : Int) == 0) && cfg.allowAddZeroAny) = false := by
      have hk_ne : ((-(k : Int) : Int) == 0) = false := beq_false_of_ne (by omega)
      simp [hk_ne]
    simp [hzero]

structure InffastInitState (ctx : InffastCtx) where
  strmVals : FieldVals
  stateVals : FieldVals
  hstrm : StructAt ctx.prog.tags ctx.mInit ctx.sb ctx.soff zStreamSchema true strmVals
  hstrm_state : strmVals "state" = some (.ptr ctx.stBid 0)
  hstrm_next_in : strmVals "next_in" = some (.ptr ctx.ib ctx.inOff0)
  hstrm_avail_in : strmVals "avail_in" = some (.int .u32 (BitVec.ofNat 32 ctx.availIn0))
  hstrm_next_out : strmVals "next_out" = some (.ptr ctx.ob ctx.outOff0)
  hstrm_avail_out : strmVals "avail_out" = some (.int .u32 (BitVec.ofNat 32 ctx.availOut0))
  hstate : StructAt ctx.prog.tags ctx.mInit ctx.stBid 0 inflateStateSchema true stateVals
  hstate_mode : stateVals "mode" = some (.int .u32 (BitVec.ofNat 32 16200))
  hstate_sane : stateVals "sane" = some (.int .i32 1)
  hstate_wsize : stateVals "wsize" = some (.int .u32 (BitVec.ofNat 32 ctx.wsize))
  hstate_whave : stateVals "whave" = some (.int .u32 (BitVec.ofNat 32 ctx.whave))
  hstate_wnext : stateVals "wnext" = some (.int .u32 (BitVec.ofNat 32 ctx.wnext))
  hstate_window : stateVals "window" = some ctx.winVal
  hstate_hold : stateVals "hold" = some (.int .u64 (BitVec.ofNat 64 ctx.hold0))
  hstate_bits : stateVals "bits" = some (.int .u32 (BitVec.ofNat 32 ctx.bits0))
  hstate_lencode : stateVals "lencode" = some ctx.lcodeVal
  hstate_distcode : stateVals "distcode" = some ctx.dcodeVal
  hstate_lenbits : stateVals "lenbits" = some (.int .u32 (BitVec.ofNat 32 ctx.lenbits))
  hstate_distbits : stateVals "distbits" = some (.int .u32 (BitVec.ofNat 32 ctx.distbits))

theorem InffastCtx.of_pre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val}
    (hlib : LibGlobalsOk prog gEnv m0 os0 m os)
    (htags : prog.tags = (progOfTUs Zlib.allFiles).tags)
    (hpre : InflateFastPre prog gEnv m0 os0 m os args) :
    ∃ (ctx : InffastCtx) (_init : InffastInitState ctx),
      ctx.prog = prog ∧ ctx.gEnv = gEnv ∧ ctx.m0 = m0 ∧ ctx.os0 = os0 ∧
      ctx.mInit = m ∧ ctx.osInit = os ∧
      args = [.ptr ctx.sb ctx.soff, .int .u32 ctx.start] := by
  rcases hpre with ⟨_hlib_pre, strmPtr, start, nextIn, nextOut, begPtr, stPtr,
    availIn, availOut, bits, stBid, hargs, hstrm_cell, hstrm_state_r, hst_ptr,
    hstrm_nin_r, hstrm_ain_r, hstrm_nout_r, hstrm_aout_r,
    hin_6, hin_read, hout_258, hout_write, hout_le_start,
    ⟨ob, ooff, hnout_eq, hbeg_eq, hbeg_read, hbeg_write, hob_st, hnin_ob, hsb_rel⟩,
    hnin_st_sb, hmode_r, hbits_r, hbits_lt8, ⟨hold0, hhold_r⟩, hwit⟩
  have ⟨sb, soff, blk_s, hstrm_ptr, _⟩ := hstrm_cell
  subst hstrm_ptr hst_ptr hnout_eq
  rcases hsb_rel sb rfl with ⟨hob_sb, hsb_st⟩
  rcases hin_read with ⟨ib, ioff, blk_i, hnin_eq, hbi, hin_inb, hbytes_i⟩
  subst hnin_eq
  have hib_st_sb := hnin_st_sb ib rfl
  have hib_st : ib ≠ stBid := fun h => hib_st_sb (Or.inl h)
  have hib_sb : ib ≠ sb := fun h => hib_st_sb (Or.inr (congrArg some h.symm))
  rcases hout_write with ⟨ob', ooff', blk_o, hout_eq, hbo, hbo_perm, hout_inb⟩
  cases hout_eq
  rcases hbeg_write with ⟨ob2, begOff, blk_o2, hbeg_eq2, hbo2, _, hbeg_inb⟩
  rw [hbeg_eq] at hbeg_eq2
  cases hbeg_eq2
  rw [hbo] at hbo2; cases hbo2
  have hbeg_inb' := inBounds_iff.mp hbeg_inb
  have hout_inb' := inBounds_iff.mp hout_inb
  have hin_inb' := inBounds_iff.mp hin_inb
  have hin0_buf : ROByteBuf m ib ioff.toInt.toNat (ioff.toInt.toNat + availIn) :=
    ⟨blk_i, hbi, by omega, by omega, fun i hi1 hi2 => by
      obtain ⟨bv, hbv⟩ := hbytes_i (i - ioff.toInt.toNat) (by omega)
      have heq : ioff.toInt.toNat + (i - ioff.toInt.toNat) = i := by omega
      rw [heq] at hbv; exact ⟨bv, hbv⟩⟩
  have hout_sz63 := blk_o.sizeLt; rw [ptrDiffLimit_val] at hout_sz63
  have hin_sz63 := blk_i.sizeLt; rw [ptrDiffLimit_val] at hin_sz63
  have hdiff_eq : (↑start.toNat : Int) - ↑availOut = ↑(start.toNat - availOut) := by omega
  rw [hdiff_eq] at hbeg_inb'
  have hbeg_off_eq : (Int64.ofInt (ooff.toInt - ↑(start.toNat - availOut))).toInt =
      ooff.toInt - ↑(start.toNat - availOut) :=
    int64_ofInt_toInt (by omega) (by omega)
  have hbeg_nonneg : 0 ≤ ooff.toInt - (start.toNat - availOut : Nat) := by
    have h1 := hbeg_inb'.1
    rw [hbeg_off_eq] at h1
    exact h1
  let begPos : Nat := (ooff.toInt - ↑(start.toNat - availOut)).toNat
  have hbegPos_eq : (begPos : Int) = ooff.toInt - ↑(start.toNat - availOut) := by omega
  have houtOff0_eq : ooff.toInt = ((begPos + (start.toNat - availOut) : Nat) : Int) := by omega
  have hib_ob : ib ≠ ob ∨ ioff.toInt.toNat + availIn ≤ ooff.toInt.toNat ∨ begPos + start.toNat ≤ ioff.toInt.toNat := by
    rcases hnin_ob with hz1 | hz2 | hne | h12 | h21
    · omega
    · omega
    · exact Or.inl hne
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  have houtCap_le : begPos + start.toNat ≤ blk_o.size := by omega
  rcases hbeg_read with ⟨ob_r, begOff_r, blk_or, hbeg_eq_r, hbor, _, hbytes_r⟩
  rw [hbeg_eq] at hbeg_eq_r
  cases hbeg_eq_r
  rw [hbo] at hbor; cases hbor
  have hout0_buf : CursorBuf m ob begPos ooff.toInt.toNat (begPos + start.toNat) :=
    ⟨blk_o, hbo, hbo_perm, by omega, by omega, houtCap_le, fun i hi1 hi2 => by
      obtain ⟨bv, hbv⟩ := hbytes_r (i - begPos) (by omega)
      have heq : (Int64.ofInt (ooff.toInt - ↑(start.toNat - availOut))).toInt.toNat + (i - begPos) = i := by
        rw [hbeg_off_eq]; omega
      rw [hdiff_eq] at hbv
      rw [heq] at hbv; exact ⟨bv, hbv⟩⟩
  have hz_fl : ∀ fld foff fty,
      (zStreamSchema.field? fld).map (fun fd => (fd.off, fd.ty)) = some (foff, fty) →
      fieldLayout? prog.tags (.structTy "z_stream_s") fld = some (foff, fty) := by
    intro fld foff fty h
    cases hfd : zStreamSchema.field? fld with
    | none => simp [hfd] at h
    | some fd =>
      simp only [hfd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [htags]
      exact zStreamLayoutOK.fieldLayout?_some rfl hfd
  have hst_fl : ∀ fld foff fty,
      (inflateStateSchema.field? fld).map (fun fd => (fd.off, fd.ty)) = some (foff, fty) →
      fieldLayout? prog.tags (.structTy "inflate_state") fld = some (foff, fty) := by
    intro fld foff fty h
    cases hfd : inflateStateSchema.field? fld with
    | none => simp [hfd] at h
    | some fd =>
      simp only [hfd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [htags]
      exact inflateStateLayoutOK.fieldLayout?_some rfl hfd
  have hstrm_state_rv := readField?_eq_readVal (hz_fl "state" _ _ rfl) hstrm_state_r
  have hstrm_nin_rv := readField?_eq_readVal (hz_fl "next_in" _ _ rfl) hstrm_nin_r
  have hstrm_ain_rv := readNatField?_u32_readVal (hz_fl "avail_in" _ _ rfl) rfl hstrm_ain_r
  have hstrm_nout_rv := readField?_eq_readVal (hz_fl "next_out" _ _ rfl) hstrm_nout_r
  have hstrm_aout_rv := readNatField?_u32_readVal (hz_fl "avail_out" _ _ rfl) rfl hstrm_aout_r
  have hst_mode_rv := readNatField?_u32_readVal (hst_fl "mode" _ _ rfl) rfl hmode_r
  have hst_bits_rv := readNatField?_u32_readVal (hst_fl "bits" _ _ rfl) rfl hbits_r
  have hst_hold_rv := readNatField?_u64_readVal (hst_fl "hold" _ _ rfl) rfl hhold_r
  have hstrm_init :=
    (((((structAt_zStream_of_cell htags hstrm_cell).withField
      (rfl : zStreamSchema.field? "state" = some _) hstrm_state_rv).withField
      (rfl : zStreamSchema.field? "next_in" = some _) hstrm_nin_rv).withField
      (rfl : zStreamSchema.field? "avail_in" = some _) hstrm_ain_rv.1).withField
      (rfl : zStreamSchema.field? "next_out" = some _) hstrm_nout_rv).withField
      (rfl : zStreamSchema.field? "avail_out" = some _) hstrm_aout_rv.1
  rcases hwit with ⟨iw0, hiw0, hiw0_st, hsb_iw0, hin_iw0, hout_iw0⟩ |
      ⟨ibw, lc, dc, lb, db, lcnt, dcnt, hibw, hibw_st, _, hnout_ibw, hstart_ibw,
        ⟨whave_ib, hwhave_ib_r, hwhave_ib_disj⟩, hnin_ibw, hlcode_ib_r, hdcode_ib_r,
        hlenb_ib_r, hdistb_ib_r, hlc_disj_ib, hdc_disj_ib, hlc_valid_ib, hdc_valid_ib⟩
  · -- Branch 1: `InflateStateInv` (`back = false`)
    subst hiw0_st
    rcases hiw0 with ⟨hcell_st, hwin_st_ne, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨reqbits, wbits, wsize, whave, wnext, wrap, reqwrap, mode_w,
        hrqb_r, hwb_r, hwsize_r, hwhave_r, hwnext_r, _, _, _, _, _, _, _, _, hw_match⟩,
      ⟨hold_w, bits_w, _, _, _, lenbits_w, distbits_w, _, _, _, _, sane_w, _, _,
        hhold_w_r, hbits_w_r, _, _, _, _, hlenb_w_r, hdistb_w_r, _, _, _, _,
        hsane_w_r, hsane_w_eq, _⟩,
      _, ⟨lc0, dc0, hlc0_r, hdc0_r, hlc0_cases⟩, hm_clauses⟩
    have hm16200 := (hm_clauses 16200 hmode_r).2.2 ⟨by decide, by decide⟩
    rcases hm16200 with ⟨lc, dc, lenbits, distbits, length_, offset_, extra, was, _,
      hlc_r, hdc_r, hlenb_r, hdistb_r, _, _, _, _, _, hlenb_le10, hdistb_le8,
      ⟨lcnt, hlc_valid, _⟩, ⟨dcnt, hdc_valid, _⟩, _⟩
    have hlc_eq : lc0 = lc := by rw [hlc0_r] at hlc_r; exact Option.some.inj hlc_r
    have hdc_eq : dc0 = dc := by rw [hdc0_r] at hdc_r; exact Option.some.inj hdc_r
    rw [← hlc_eq] at hlc_valid hlc_r
    rw [← hdc_eq] at hdc_valid hdc_r
    subst hsane_w_eq
    rcases hlc_valid with ⟨hlb_ge1, hlb_le15, hlb_pow, _, lcBid, lcOff, blk_lc, hlc_ptr, hblc, _⟩
    rcases hdc_valid with ⟨hdb_ge1, hdb_le15, hdb_pow, _, dcBid, dcOff, blk_dc, hdc_ptr, hbdc, _⟩
    have hlc_valid' : CodeTableValid prog.tags m lc0 lenbits lcnt false :=
      ⟨hlb_ge1, hlb_le15, hlb_pow, by assumption, lcBid, lcOff, blk_lc, hlc_ptr, hblc, by assumption⟩
    have hdc_valid' : CodeTableValid prog.tags m dc0 distbits dcnt true :=
      ⟨hdb_ge1, hdb_le15, hdb_pow, by assumption, dcBid, dcOff, blk_dc, hdc_ptr, hbdc, by assumption⟩
    have hlc_ne_ob : lcBid ≠ ob := by
      rcases hlc0_cases with ⟨hlce, _⟩ | ⟨b_lf, blk_lf, b_df, blk_df, _, hblf, _, hlf_ro, hlce, _⟩
      · rw [hlc_ptr] at hlce; cases hlce; exact hob_st.symm
      · rw [hlc_ptr] at hlce; cases hlce
        intro heq; subst heq; rw [hblf] at hbo; cases hbo; rw [hlf_ro] at hbo_perm; cases hbo_perm
    have hdc_ne_ob : dcBid ≠ ob := by
      rcases hlc0_cases with ⟨_, doff, hdce, _⟩ | ⟨_, _, b_df, blk_df, _, _, _, _, _, _, hbdf, _, hdf_ro, hdce⟩
      · rw [hdc_ptr] at hdce; cases hdce; exact hob_st.symm
      · rw [hdc_ptr] at hdce; cases hdce
        intro heq; subst heq; rw [hbdf] at hbo; cases hbo; rw [hdf_ro] at hbo_perm; cases hbo_perm
    -- Window spec (`back = false`)
    have hwin_all : ∃ (winVal : Val) (winBid? : Option (BlockId × Int64)),
        readField? prog.tags m (.ptr iw0.stBid 0) "inflate_state" "window" = some winVal ∧
        wsize ≤ 32768 ∧
        ((winVal = .null ∧ wsize = 0 ∧ whave = 0 ∧ wnext = 0) ∨
          ∃ wb wblk, winVal = .ptr wb 0 ∧ winBid? = some (wb, 0) ∧
            wb ≠ iw0.stBid ∧ wb ≠ ob ∧ wb ≠ ib ∧ wb ≠ sb ∧
            m.blocks wb = some wblk ∧ wsize ≤ wblk.size ∧
            whave ≤ wsize ∧ wnext ≤ whave ∧ (whave = 0 ∨ ROByteBuf m wb 0 whave) ∧
            (whave < wsize → wnext = whave)) := by
      cases hwin : iw0.win? with
      | none =>
        rw [hwin] at hw_match
        rcases hw_match with ⟨hwin_r, rfl, rfl, rfl⟩
        exact ⟨.null, none, hwin_r, Nat.zero_le _, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
      | some wb =>
        rw [hwin] at hw_match
        rcases hw_match with ⟨_, hwb_le15, hwin_r, wblk, hbw, _, _, hw_sz, _, hw_cases⟩
        have hwb_st : wb ≠ iw0.stBid := hwin_st_ne wb hwin
        have hwb_sb : wb ≠ sb := by
          have hmem : wb ∈ iw0.ownedList := by simp [InflateWitness.ownedList, hwin]
          intro heq; exact (hsb_iw0 wb (heq ▸ rfl)) hmem
        have hwb_ob : wb ≠ ob := by
          have hmem : wb ∈ iw0.ownedList := by simp [InflateWitness.ownedList, hwin]
          intro heq; exact (hout_iw0 wb (heq ▸ rfl)) hmem
        have hwb_ib : wb ≠ ib := by
          have hmem : wb ∈ iw0.ownedList := by simp [InflateWitness.ownedList, hwin]
          intro heq; exact (hin_iw0 wb (heq ▸ rfl)) hmem
        rcases hw_cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hwh_le, hwn_lt, hwn_imp, hbytes_w⟩
        · exact ⟨.ptr wb 0, some (wb, 0), hwin_r, Nat.zero_le _,
            Or.inr ⟨wb, wblk, rfl, rfl, hwb_st, hwb_ob, hwb_ib, hwb_sb, hbw,
              Nat.zero_le _, Nat.le_refl _, Nat.le_refl _, Or.inl rfl, fun _ => rfl⟩⟩
        · have hwn_le : wnext ≤ whave := by
            by_cases hlt : whave < 2 ^ wbits
            · rw [hwn_imp hlt]; exact Nat.le_refl _
            · omega
          refine ⟨.ptr wb 0, some (wb, 0), hwin_r,
            Nat.le_trans (Nat.pow_le_pow_right (by decide) hwb_le15) (by decide),
            Or.inr ⟨wb, wblk, rfl, rfl, hwb_st, hwb_ob, hwb_ib, hwb_sb, hbw,
              hw_sz, hwh_le, hwn_le, Or.inr ?_, hwn_imp⟩⟩
          refine ⟨wblk, hbw, Nat.zero_le _, Nat.le_trans hwh_le hw_sz, fun i _ hi => ?_⟩
          simpa using hbytes_w i hi
    rcases hwin_all with ⟨winVal, winBid?, hwin_r, hwsize_le32768, hwin_disj⟩
    have hst_wsize_rv := readNatField?_u32_readVal (hst_fl "wsize" _ _ rfl) rfl hwsize_r
    have hst_whave_rv := readNatField?_u32_readVal (hst_fl "whave" _ _ rfl) rfl hwhave_r
    have hst_wnext_rv := readNatField?_u32_readVal (hst_fl "wnext" _ _ rfl) rfl hwnext_r
    have hst_win_rv := readField?_eq_readVal (hst_fl "window" _ _ rfl) hwin_r
    have hst_lc_rv := readField?_eq_readVal (hst_fl "lencode" _ _ rfl) hlc_r
    have hst_dc_rv := readField?_eq_readVal (hst_fl "distcode" _ _ rfl) hdc_r
    have hst_lb_rv := readNatField?_u32_readVal (hst_fl "lenbits" _ _ rfl) rfl hlenb_r
    have hst_db_rv := readNatField?_u32_readVal (hst_fl "distbits" _ _ rfl) rfl hdistb_r
    have hst_sane_rv := readIntField?_i32_readVal (hst_fl "sane" _ _ rfl) rfl hsane_w_r
    have hstate_init :=
      ((((((((((((structAt_inflateState_of_heapRwBlock htags hcell_st
          (baseAddr_mod8_of_readVal_96 hst_hold_rv.1 rfl)).withField
        (rfl : inflateStateSchema.field? "mode" = some _) hst_mode_rv.1).withField
        (rfl : inflateStateSchema.field? "sane" = some _) hst_sane_rv).withField
        (rfl : inflateStateSchema.field? "wsize" = some _) hst_wsize_rv.1).withField
        (rfl : inflateStateSchema.field? "whave" = some _) hst_whave_rv.1).withField
        (rfl : inflateStateSchema.field? "wnext" = some _) hst_wnext_rv.1).withField
        (rfl : inflateStateSchema.field? "window" = some _) hst_win_rv).withField
        (rfl : inflateStateSchema.field? "hold" = some _) hst_hold_rv.1).withField
        (rfl : inflateStateSchema.field? "bits" = some _) hst_bits_rv.1).withField
        (rfl : inflateStateSchema.field? "lencode" = some _) hst_lc_rv).withField
        (rfl : inflateStateSchema.field? "distcode" = some _) hst_dc_rv).withField
        (rfl : inflateStateSchema.field? "lenbits" = some _) hst_lb_rv.1).withField
        (rfl : inflateStateSchema.field? "distbits" = some _) hst_db_rv.1
    have hiw_disj : ∀ iw : InflateWitness,
        InflateStateInv prog.tags gEnv m (.ptr sb soff) iw →
        iw.stBid = iw0.stBid ∧ sb ∉ iw.ownedList ∧ ob ∉ iw.ownedList := by
      intro iw hiw
      rcases hiw with ⟨_, _, hst_iw_r, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hw_iw⟩, _⟩
      have hst_eq : iw.stBid = iw0.stBid := by
        rw [hstrm_state_r] at hst_iw_r
        injection hst_iw_r with hpt
        exact (Val.ptr.inj hpt).1.symm
      refine ⟨hst_eq, ?_, ?_⟩
      · simp only [InflateWitness.ownedList, List.mem_cons, not_or]
        refine ⟨fun h => hsb_st (h ▸ hst_eq), ?_⟩
        cases hwiw : iw.win? with
        | none => simp
        | some wb =>
          simp only [Option.toList_some, List.mem_singleton]
          rw [hwiw, hst_eq] at hw_iw
          rcases hw_iw with ⟨_, _, hwin_iw_r, _⟩
          cases hwin0 : iw0.win? with
          | none =>
            rw [hwin0] at hw_match
            rw [hw_match.1] at hwin_iw_r; cases hwin_iw_r
          | some wb0 =>
            rw [hwin0] at hw_match
            rw [hw_match.2.2.1] at hwin_iw_r; cases hwin_iw_r
            exact fun h => (hsb_iw0 sb rfl) (by simp [InflateWitness.ownedList, hwin0, h])
      · simp only [InflateWitness.ownedList, List.mem_cons, not_or]
        refine ⟨fun h => hob_st (h ▸ hst_eq), ?_⟩
        cases hwiw : iw.win? with
        | none => simp
        | some wb =>
          simp only [Option.toList_some, List.mem_singleton]
          rw [hwiw, hst_eq] at hw_iw
          rcases hw_iw with ⟨_, _, hwin_iw_r, _⟩
          cases hwin0 : iw0.win? with
          | none =>
            rw [hwin0] at hw_match
            rw [hw_match.1] at hwin_iw_r; cases hwin_iw_r
          | some wb0 =>
            rw [hwin0] at hw_match
            rw [hw_match.2.2.1] at hwin_iw_r; cases hwin_iw_r
            exact fun h => (hout_iw0 ob rfl) (by simp [InflateWitness.ownedList, hwin0, h])
    refine ⟨{
      prog := prog, gEnv := gEnv, m0 := m0, os0 := os0, mInit := m, osInit := os,
      hlib := hlib, htags := htags, sb := sb, stBid := iw0.stBid, ob := ob, ib := ib,
      soff := soff, inOff0 := ioff, outOff0 := ooff, start := start,
      availIn0 := availIn, availOut0 := availOut, bits0 := bits, hold0 := hold0,
      begPos := begPos, outCap := begPos + start.toNat,
      inCap := ioff.toInt.toNat + availIn,
      wsize := wsize, whave := whave, wnext := wnext, winVal := winVal,
      winBid? := winBid?, back := false,
      lcodeVal := lc0, dcodeVal := dc0, lcBid := lcBid, dcBid := dcBid,
      lcOff := lcOff, dcOff := dcOff, lenbits := lenbits, distbits := distbits,
      lcnt := lcnt, dcnt := dcnt,
      lmask := BitVec.ofNat 32 (2 ^ lenbits - 1),
      distmask := BitVec.ofNat 32 (2 ^ distbits - 1),
      hob_st := hob_st, hob_sb := hob_sb, hsb_st := hsb_st,
      hib_st := hib_st, hib_sb := hib_sb, hib_ob := hib_ob,
      hin0 := hin_6, hin0_u32 := hstrm_ain_rv.2, hinOff0_nonneg := hin_inb'.1,
      hinCap := rfl, hout0 := hout_258, hout0_le := hout_le_start,
      hstart_u32 := start.isLt, houtOff0_nonneg := hout_inb'.1,
      houtOff0_eq := houtOff0_eq, houtCap := rfl, hbits0 := hbits_lt8,
      hhold0_lt := hst_hold_rv.2, hwsize_u32 := hst_wsize_rv.2,
      hwsize_le := hwsize_le32768,
      hwhave_u32 := hst_whave_rv.2, hwnext_u32 := hst_wnext_rv.2,
      hlcodeVal := hlc_ptr, hdcodeVal := hdc_ptr, hlc_ne_ob := hlc_ne_ob,
      hdc_ne_ob := hdc_ne_ob, hlc_ne_st := Or.inr trivial,
      hlbits := ⟨hlb_ge1, hlb_le15, hlb_pow⟩, hdbits := ⟨hdb_ge1, hdb_le15, hdb_pow⟩,
      hlmask := rfl, hdmask := rfl, hlc := hlc_valid', hdc := hdc_valid',
      hstrm0_cell := hstrm_cell, hstrm0_state := hstrm_state_r,
      hstrm0_next_in := hstrm_nin_r, hstrm0_avail_in := hstrm_ain_r,
      hstrm0_next_out := hstrm_nout_r, hstrm0_avail_out := hstrm_aout_r,
      hstate0_cell := hcell_st, hstate0_mode := hmode_r, hstate0_bits := hbits_r,
      hob0_rw := ⟨blk_o, hbo, hbo_perm⟩, hob0_size := ⟨blk_o, hbo, houtCap_le⟩,
      hin0_buf := hin0_buf, hout0_buf := hout0_buf,
      hstate0_window := hwin_r, hstate0_wsize := hwsize_r,
      hstate0_whave := hwhave_r, hstate0_wnext := hwnext_r,
      hstate0_hold := hhold_r, hstate0_lencode := hlc_r,
      hstate0_distcode := hdc_r, hstate0_lenbits := hlenb_r,
      hstate0_distbits := hdistb_r, hstate0_sane := hsane_w_r,
      hiw_disj := fun _ iw hiw => hiw_disj iw hiw,
      hback_spec := ⟨fun _ => hwin_disj, fun h => by cases h⟩ },
      { strmVals := _, stateVals := _,
        hstrm := hstrm_init,
        hstrm_state := rfl, hstrm_next_in := rfl, hstrm_avail_in := rfl,
        hstrm_next_out := rfl, hstrm_avail_out := rfl,
        hstate := hstate_init,
        hstate_mode := rfl, hstate_sane := rfl, hstate_wsize := rfl,
        hstate_whave := rfl, hstate_wnext := rfl, hstate_window := rfl,
        hstate_hold := rfl, hstate_bits := rfl, hstate_lencode := rfl,
        hstate_distcode := rfl, hstate_lenbits := rfl, hstate_distbits := rfl },
      rfl, rfl, rfl, rfl, rfl, rfl, hargs⟩
  · -- Branch 2: `InflateBackInv` (`back = true`)
    subst hibw_st
    rcases hibw with ⟨hcell_st, _, _, hwbits_ge8, hwbits_le15, hwin_write_ib, _, _, _, _,
      hwin_r_ib, _, hwsize_r_ib, hwnext_r_ib, ⟨whave_ib2, hwhave_r_ib2, _⟩, hsane_nat_r_ib, _⟩
    have hsane_r_ib : readIntField? prog.tags m (.ptr ibw.stBid 0) "inflate_state" "sane" = some 1 :=
      readNatField?_to_readIntField?_i32 hsane_nat_r_ib
        ⟨ibw.stBid, 0, _, _, rfl, hst_fl "sane" _ _ rfl, rfl⟩
    have hwhave_eq : whave_ib2 = whave_ib := by
      rw [hwhave_r_ib2] at hwhave_ib_r; exact Option.some.inj hwhave_ib_r
    subst hwhave_eq
    rcases hwin_write_ib with ⟨wblk_ib, winOff_ib, blk_wib, hwptr_eq, hbwib, _, hwinb_ib⟩
    cases hwptr_eq
    have hwinb_ib' := inBounds_iff.mp hwinb_ib
    have hsz_wib := blk_wib.sizeLt; rw [ptrDiffLimit_val] at hsz_wib
    cases hnout_ibw
    have hpow_int : ((2 : Int) ^ ibw.wbits) = ↑((2 : Nat) ^ ibw.wbits) := by simp
    have hooff_sub : (2 : Int) ^ ibw.wbits - (availOut : Int) = ↑((2 : Nat) ^ ibw.wbits - availOut) := by
      rw [hpow_int]; omega
    have hooff_eq : (Int64.ofInt (ibw.winOff.toInt + ((2 : Int) ^ ibw.wbits - (availOut : Int)))).toInt =
        ibw.winOff.toInt + ((2 : Nat) ^ ibw.wbits - availOut : Nat) := by
      rw [hooff_sub]
      exact int64_ofInt_toInt (by omega) (by omega)
    have hbegPos_ib : begPos = ibw.winOff.toInt.toNat := by omega
    have hbegOff_ib : Int64.ofNat begPos = ibw.winOff := by
      apply int64_eq_of_toInt_eq
      rw [hbegPos_ib, int64_ofNat_toInt (by have := hwinb_ib'.2; omega)]
      omega
    rcases hlc_valid_ib with ⟨hlb_ge1, hlb_le15, hlb_pow, hlc_cnt_le, lcBid, lcOff, blk_lc, hlc_ptr, hblc, hlc_inb, hlc_al, hlc_slots⟩
    rcases hdc_valid_ib with ⟨hdb_ge1, hdb_le15, hdb_pow, hdc_cnt_le, dcBid, dcOff, blk_dc, hdc_ptr, hbdc, hdc_inb, hdc_al, hdc_slots⟩
    have hlc_ne_ob : lcBid ≠ ibw.winBid := fun heq => hlc_disj_ib lcBid (by rw [hlc_ptr]; rfl) heq
    have hdc_ne_ob : dcBid ≠ ibw.winBid := fun heq => hdc_disj_ib dcBid (by rw [hdc_ptr]; rfl) heq
    have hst_wsize_rv := readNatField?_u32_readVal (hst_fl "wsize" _ _ rfl) rfl hwsize_r_ib
    have hst_whave_rv := readNatField?_u32_readVal (hst_fl "whave" _ _ rfl) rfl hwhave_ib_r
    have hst_wnext_rv := readNatField?_u32_readVal (hst_fl "wnext" _ _ rfl) rfl hwnext_r_ib
    have hst_win_rv := readField?_eq_readVal (hst_fl "window" _ _ rfl) hwin_r_ib
    have hst_lc_rv := readField?_eq_readVal (hst_fl "lencode" _ _ rfl) hlcode_ib_r
    have hst_dc_rv := readField?_eq_readVal (hst_fl "distcode" _ _ rfl) hdcode_ib_r
    have hst_lb_rv := readNatField?_u32_readVal (hst_fl "lenbits" _ _ rfl) rfl hlenb_ib_r
    have hst_db_rv := readNatField?_u32_readVal (hst_fl "distbits" _ _ rfl) rfl hdistb_ib_r
    have hst_sane_rv := readIntField?_i32_readVal (hst_fl "sane" _ _ rfl) rfl hsane_r_ib
    have hstate_init :=
      ((((((((((((structAt_inflateState_of_heapRwBlock htags hcell_st
          (baseAddr_mod8_of_readVal_96 hst_hold_rv.1 rfl)).withField
        (rfl : inflateStateSchema.field? "mode" = some _) hst_mode_rv.1).withField
        (rfl : inflateStateSchema.field? "sane" = some _) hst_sane_rv).withField
        (rfl : inflateStateSchema.field? "wsize" = some _) hst_wsize_rv.1).withField
        (rfl : inflateStateSchema.field? "whave" = some _) hst_whave_rv.1).withField
        (rfl : inflateStateSchema.field? "wnext" = some _) hst_wnext_rv.1).withField
        (rfl : inflateStateSchema.field? "window" = some _) hst_win_rv).withField
        (rfl : inflateStateSchema.field? "hold" = some _) hst_hold_rv.1).withField
        (rfl : inflateStateSchema.field? "bits" = some _) hst_bits_rv.1).withField
        (rfl : inflateStateSchema.field? "lencode" = some _) hst_lc_rv).withField
        (rfl : inflateStateSchema.field? "distcode" = some _) hst_dc_rv).withField
        (rfl : inflateStateSchema.field? "lenbits" = some _) hst_lb_rv.1).withField
        (rfl : inflateStateSchema.field? "distbits" = some _) hst_db_rv.1
    have hback_t : (Val.ptr ibw.winBid ibw.winOff = Val.ptr ibw.winBid (Int64.ofNat begPos)) ∧
        (some (ibw.winBid, ibw.winOff) = some (ibw.winBid, Int64.ofNat begPos)) ∧
        (0 = 0) ∧ (2 ^ ibw.wbits = start.toNat) ∧
        (whave_ib2 = 0 ∨ whave_ib2 = 2 ^ ibw.wbits ∧ ROByteBuf m ibw.winBid begPos (begPos + 2 ^ ibw.wbits)) := by
      refine ⟨by rw [hbegOff_ib], by rw [hbegOff_ib], rfl, hstart_ibw.symm, ?_⟩
      rcases hwhave_ib_disj with rfl | ⟨rfl, hr_ib⟩
      · exact Or.inl rfl
      · rcases hr_ib with ⟨b2, off2, blk2, hptr2, hb2, hinb2, hbytes2⟩
        cases hptr2
        rw [hbwib] at hb2; cases hb2
        refine Or.inr ⟨rfl, blk_wib, hbwib, by omega, by omega, fun i hi1 hi2 => ?_⟩
        have h1 := hbytes2 (i - begPos) (by omega)
        have hidx : ibw.winOff.toInt.toNat + (i - begPos) = i := by omega
        rw [hidx] at h1; exact h1
    refine ⟨{
      prog := prog, gEnv := gEnv, m0 := m0, os0 := os0, mInit := m, osInit := os,
      hlib := hlib, htags := htags, sb := sb, stBid := ibw.stBid, ob := ibw.winBid, ib := ib,
      soff := soff, inOff0 := ioff,
      outOff0 := Int64.ofInt (ibw.winOff.toInt + (2 ^ ibw.wbits - (availOut : Int))),
      start := start,
      availIn0 := availIn, availOut0 := availOut, bits0 := bits, hold0 := hold0,
      begPos := begPos, outCap := begPos + start.toNat,
      inCap := ioff.toInt.toNat + availIn,
      wsize := 2 ^ ibw.wbits, whave := whave_ib2, wnext := 0,
      winVal := .ptr ibw.winBid ibw.winOff,
      winBid? := some (ibw.winBid, ibw.winOff), back := true,
      lcodeVal := lc, dcodeVal := dc, lcBid := lcBid, dcBid := dcBid,
      lcOff := lcOff, dcOff := dcOff, lenbits := lb, distbits := db,
      lcnt := lcnt, dcnt := dcnt,
      lmask := BitVec.ofNat 32 (2 ^ lb - 1),
      distmask := BitVec.ofNat 32 (2 ^ db - 1),
      hob_st := hob_st, hob_sb := hob_sb, hsb_st := hsb_st,
      hib_st := hib_st, hib_sb := hib_sb, hib_ob := hib_ob,
      hin0 := hin_6, hin0_u32 := hstrm_ain_rv.2, hinOff0_nonneg := hin_inb'.1,
      hinCap := rfl, hout0 := hout_258, hout0_le := hout_le_start,
      hstart_u32 := start.isLt, houtOff0_nonneg := hout_inb'.1,
      houtOff0_eq := houtOff0_eq, houtCap := rfl, hbits0 := hbits_lt8,
      hhold0_lt := hst_hold_rv.2, hwsize_u32 := hst_wsize_rv.2,
      hwsize_le := Nat.le_trans (Nat.pow_le_pow_right (by decide) hwbits_le15) (by decide),
      hwhave_u32 := hst_whave_rv.2, hwnext_u32 := hst_wnext_rv.2,
      hlcodeVal := hlc_ptr, hdcodeVal := hdc_ptr, hlc_ne_ob := hlc_ne_ob,
      hdc_ne_ob := hdc_ne_ob, hlc_ne_st := Or.inr trivial,
      hlbits := ⟨hlb_ge1, hlb_le15, hlb_pow⟩, hdbits := ⟨hdb_ge1, hdb_le15, hdb_pow⟩,
      hlmask := rfl, hdmask := rfl,
      hlc := ⟨hlb_ge1, hlb_le15, hlb_pow, hlc_cnt_le, lcBid, lcOff, blk_lc, hlc_ptr, hblc, hlc_inb, hlc_al, hlc_slots⟩,
      hdc := ⟨hdb_ge1, hdb_le15, hdb_pow, hdc_cnt_le, dcBid, dcOff, blk_dc, hdc_ptr, hbdc, hdc_inb, hdc_al, hdc_slots⟩,
      hstrm0_cell := hstrm_cell, hstrm0_state := hstrm_state_r,
      hstrm0_next_in := hstrm_nin_r, hstrm0_avail_in := hstrm_ain_r,
      hstrm0_next_out := hstrm_nout_r, hstrm0_avail_out := hstrm_aout_r,
      hstate0_cell := hcell_st, hstate0_mode := hmode_r, hstate0_bits := hbits_r,
      hob0_rw := ⟨blk_o, hbo, hbo_perm⟩, hob0_size := ⟨blk_o, hbo, houtCap_le⟩,
      hin0_buf := hin0_buf, hout0_buf := hout0_buf,
      hstate0_window := hwin_r_ib, hstate0_wsize := hwsize_r_ib,
      hstate0_whave := hwhave_ib_r, hstate0_wnext := hwnext_r_ib,
      hstate0_hold := hhold_r, hstate0_lencode := hlcode_ib_r,
      hstate0_distcode := hdcode_ib_r, hstate0_lenbits := hlenb_ib_r,
      hstate0_distbits := hdistb_ib_r, hstate0_sane := hsane_r_ib,
      hiw_disj := fun h => (by cases h),
      hback_spec := ⟨fun h => (by cases h), fun _ => hback_t⟩ },
      { strmVals := _, stateVals := _,
        hstrm := hstrm_init,
        hstrm_state := rfl, hstrm_next_in := rfl, hstrm_avail_in := rfl,
        hstrm_next_out := rfl, hstrm_avail_out := rfl,
        hstate := hstate_init,
        hstate_mode := rfl, hstate_sane := rfl, hstate_wsize := rfl,
        hstate_whave := rfl, hstate_wnext := rfl, hstate_window := rfl,
        hstate_hold := rfl, hstate_bits := rfl, hstate_lencode := rfl,
        hstate_distcode := rfl, hstate_lenbits := rfl, hstate_distbits := rfl },
      rfl, rfl, rfl, rfl, rfl, rfl, hargs⟩

def inffastDeclsStmts : List CStmt := inffastBodyStmts.take 25
def inffastInitStmts : List CStmt := (inffastBodyStmts.drop 25).take 17
def inffastPrologueStmts : List CStmt := inffastBodyStmts.take 42

theorem inffastPrologueStmts_split :
    inffastPrologueStmts = inffastDeclsStmts ++ inffastInitStmts := rfl

theorem inffastBodyStmts_split :
    inffastBodyStmts = inffastPrologueStmts ++ inffastBodyStmts.drop 42 :=
  (List.take_append_drop 42 inffastBodyStmts).symm

def inffastDeclsAnn : List AnnStmt := AnnStmt.ofCStmtList inffastDeclsStmts
def inffastInitAnn : List AnnStmt := AnnStmt.ofCStmtList inffastInitStmts
def inffastPrologueAnn : List AnnStmt := AnnStmt.ofCStmtList inffastPrologueStmts

theorem inffastPrologueAnn_erase :
    AnnStmt.eraseList inffastPrologueAnn = inffastPrologueStmts := rfl

theorem isPtr_eq_unqual : ∀ t : CTy, t.isPtr = t.unqual.isPtr
  | .const_ t => isPtr_eq_unqual t
  | .typedef _ t => isPtr_eq_unqual t
  | .void | .int _ | .ptr _ | .array _ _ | .structTy _ | .unionTy _ | .enumTy _ _
  | .fnPtr _ _ _ | .vaList | .anonStruct _ | .anonUnion _ | .bitField _ _ _
  | .bool | .flt _ | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => rfl

theorem isFnCTy_eq_unqual : ∀ t : CTy, isFnCTy t = isFnCTy t.unqual
  | .const_ t => isFnCTy_eq_unqual t
  | .typedef _ t => isFnCTy_eq_unqual t
  | .void | .int _ | .ptr _ | .array _ _ | .structTy _ | .unionTy _ | .enumTy _ _
  | .fnPtr _ _ _ | .vaList | .anonStruct _ | .anonUnion _ | .bitField _ _ _
  | .bool | .flt _ | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => rfl

theorem intKind?_eq_unqual : ∀ t : CTy, t.intKind? = t.unqual.intKind?
  | .const_ t => intKind?_eq_unqual t
  | .typedef _ t => intKind?_eq_unqual t
  | .void | .int _ | .ptr _ | .array _ _ | .structTy _ | .unionTy _ | .enumTy _ _
  | .fnPtr _ _ _ | .vaList | .anonStruct _ | .anonUnion _ | .bitField _ _ _
  | .bool | .flt _ | .aligned _ _ | .atomic _ | .int128 _ | .vector _ _ => rfl

theorem isPtr_of_unqual_ptr {t el : CTy} (h : t.unqual = .ptr el) : t.isPtr = true := by
  rw [isPtr_eq_unqual, h]; rfl

theorem isFnCTy_of_unqual_ptr {t el : CTy} (h : t.unqual = .ptr el) : isFnCTy t = false := by
  rw [isFnCTy_eq_unqual, h]; rfl

theorem intKind?_of_unqual_ptr {t el : CTy} (h : t.unqual = .ptr el) : t.intKind? = none := by
  rw [intKind?_eq_unqual, h]; rfl

theorem intKind?_of_unqual_int {t : CTy} {k : IntKind} (h : t.unqual = .int k) :
    t.intKind? = some k := by
  rw [intKind?_eq_unqual, h]; rfl

theorem ite_bool_true {α} (a b : α) : (if true = true then a else b) = a := rfl
theorem ite_bool_false {α} (a b : α) : (if false = true then a else b) = b := rfl

theorem vcBinary_sub_u32_u32 {cfg tags m} (a b : Nat) (hba : b ≤ a) (ha : a < 2 ^ 32)
    {t1 t2 : CTy} (ht1 : t1.unqual = .int .u32) (ht2 : t2.unqual = .int .u32)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .sub
        (.int .u32 (BitVec.ofNat IntKind.u32.bits a)) t1
        (.int .u32 (BitVec.ofNat IntKind.u32.bits b)) t2 K =
      K (.int .u32 (BitVec.ofNat IntKind.u32.bits (a - b))) (.int .u32) := by
  have hmk := vcBinary_int_mk (cfg := cfg) (tags := tags) (m := m) (op := .sub)
    (k1 := .u32) (k2 := .u32) (bv1 := BitVec.ofNat IntKind.u32.bits a)
    (bv2 := BitVec.ofNat IntKind.u32.bits b)
    (t1 := t1) (t2 := t2) (K := K)
  rw [intKind?_of_unqual_int ht1, intKind?_of_unqual_int ht2] at hmk
  dsimp only [vcBinaryIntCont] at hmk
  have hnotsh : (BinOp.sub == .shl || BinOp.sub == .shr) = false := rfl
  have hua : IntKind.u32.usualArith .u32 = .u32 := rfl
  rw [hnotsh, ite_bool_false, hua, vcArithBody_u32] at hmk
  dsimp only at hmk
  have hsub : BitVec.ofInt IntKind.u32.bits (valIntNum .u32 (BitVec.ofNat IntKind.u32.bits a)) -
      BitVec.ofInt IntKind.u32.bits (valIntNum .u32 (BitVec.ofNat IntKind.u32.bits b)) =
      BitVec.ofNat IntKind.u32.bits (a - b) := by
    rw [bv_ofInt_valIntNum, bv_ofInt_valIntNum]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have hb32 : b < 2 ^ 32 := by omega
    have hu32 : IntKind.u32.bits = 32 := rfl
    simp only [hu32, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb32,
      Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 32)]
    omega
  rw [hsub] at hmk
  exact hmk.trans (true_and _)

theorem vcBinary_sub_u32_i32 {cfg tags m} (a b : Nat) (hba : b ≤ a) (ha : a < 2 ^ 32)
    (hb : (b : Int) < 2 ^ 31) {t1 t2 : CTy} (ht1 : t1.unqual = .int .u32)
    (ht2 : t2.unqual = .int .i32) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .sub
        (.int .u32 (BitVec.ofNat IntKind.u32.bits a)) t1
        (.int .i32 (BitVec.ofNat IntKind.i32.bits b)) t2 K =
      K (.int .u32 (BitVec.ofNat IntKind.u32.bits (a - b))) (.int .u32) := by
  have hmk := vcBinary_int_mk (cfg := cfg) (tags := tags) (m := m) (op := .sub)
    (k1 := .u32) (k2 := .i32) (bv1 := BitVec.ofNat IntKind.u32.bits a)
    (bv2 := BitVec.ofNat IntKind.i32.bits b)
    (t1 := t1) (t2 := t2) (K := K)
  rw [intKind?_of_unqual_int ht1, intKind?_of_unqual_int ht2] at hmk
  dsimp only [vcBinaryIntCont] at hmk
  have hnotsh : (BinOp.sub == .shl || BinOp.sub == .shr) = false := rfl
  have hua : IntKind.u32.usualArith .i32 = .u32 := rfl
  rw [hnotsh, ite_bool_false, hua, vcArithBody_u32] at hmk
  dsimp only at hmk
  have hsub : BitVec.ofInt IntKind.u32.bits (valIntNum .u32 (BitVec.ofNat IntKind.u32.bits a)) -
      BitVec.ofInt IntKind.u32.bits (valIntNum .i32 (BitVec.ofNat IntKind.i32.bits b)) =
      BitVec.ofNat IntKind.u32.bits (a - b) := by
    apply BitVec.eq_of_toNat_eq
    have hb32 : b < 2 ^ 32 := by omega
    have hu32 : IntKind.u32.bits = 32 := rfl
    have hv1 : valIntNum .u32 (BitVec.ofNat IntKind.u32.bits a) = a := by
      simp [valIntNum, IntKind.signed, BitVec.toNat_ofNat, hu32, Nat.mod_eq_of_lt ha]
    have hv2 : valIntNum .i32 (BitVec.ofNat IntKind.i32.bits b) = b := by
      have hs : IntKind.i32.signed = true := rfl
      have hbi : (BitVec.ofNat IntKind.i32.bits b).toInt = b := by
        unfold BitVec.toInt
        simp [BitVec.toNat_ofNat, IntKind.bits, Nat.mod_eq_of_lt hb32]
        omega
      simp [valIntNum, hs, hbi]
    rw [hv1, hv2]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofNat, hu32]
    have h1 : (a : Int) % (2 ^ 32 : Int) = a := Int.emod_eq_of_lt (by omega) (by omega)
    have h2 : (b : Int) % (2 ^ 32 : Int) = b := Int.emod_eq_of_lt (by omega) (by omega)
    have h2p : ((2 ^ 32 : Nat) : Int) = 2 ^ 32 := rfl
    rw [h2p, h1, h2]
    simp only [Int.toNat_natCast]
    rw [Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 32)]
    omega
  rw [hsub] at hmk
  exact hmk.trans (true_and _)

theorem vcBinary_shl1_u32 {cfg tags m} (k : Nat) (hk : k ≤ 15)
    {t1 t2 : CTy} (ht1 : t1.unqual = .int .u32) (ht2 : t2.unqual = .int .u32)
    {K : Val → CTy → Prop} :
    vcBinary cfg tags m .shl
        (.int .u32 1) t1 (.int .u32 (BitVec.ofNat IntKind.u32.bits k)) t2 K =
      K (.int .u32 (BitVec.ofNat IntKind.u32.bits (2 ^ k))) (.int .u32) := by
  have hmk := vcBinary_int_mk (cfg := cfg) (tags := tags) (m := m) (op := .shl)
    (k1 := .u32) (k2 := .u32) (bv1 := (1 : BitVec IntKind.u32.bits))
    (bv2 := BitVec.ofNat IntKind.u32.bits k)
    (t1 := t1) (t2 := t2) (K := K)
  rw [intKind?_of_unqual_int ht1, intKind?_of_unqual_int ht2] at hmk
  dsimp only [vcBinaryIntCont] at hmk
  have hshl : (BinOp.shl == .shl || BinOp.shl == .shr) = true := rfl
  have hprom : IntKind.u32.promote = .u32 := rfl
  rw [hshl, ite_bool_true, hprom, vcShiftBody_u32] at hmk
  have hk32 : k < 2 ^ 32 := by omega
  have hu32 : IntKind.u32.bits = 32 := rfl
  have hv2 : valIntNum .u32 (BitVec.ofNat IntKind.u32.bits k) = k := by
    simp [valIntNum, IntKind.signed, BitVec.toNat_ofNat, hu32, Nat.mod_eq_of_lt hk32]
  have hshl' : (BinOp.shl == .shl) = true := rfl
  have hpow : BitVec.ofInt IntKind.u32.bits (valIntNum .u32 (1 : BitVec IntKind.u32.bits)) <<<
      ((k : Int)).toNat = BitVec.ofNat IntKind.u32.bits (2 ^ k) := by
    rw [bv_ofInt_valIntNum]
    apply BitVec.eq_of_toNat_eq
    have hlt : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
    have h1 : (1 : BitVec IntKind.u32.bits).toNat = 1 := rfl
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, hu32, h1, Int.toNat_natCast,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hlt]
  rw [hshl', ite_bool_true, hv2] at hmk
  rw [hpow] at hmk
  have h0k : (0 : Int) ≤ k ∧ (k : Int) < 32 := by omega
  simp only [h0k, true_and] at hmk
  exact hmk

theorem bv_sub_u32_i32 (a : Nat) (b : Int) (hb0 : 0 ≤ b) (hb31 : b < 2 ^ 31)
    (hba : b.toNat ≤ a) (ha : a < 2 ^ 32) :
    BitVec.ofNat IntKind.u32.bits a -
        BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits b).toInt =
      BitVec.ofNat IntKind.u32.bits (a - b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hu32 : IntKind.u32.bits = 32 := rfl
  have hbi : (BitVec.ofInt IntKind.i32.bits b).toInt = b := by
    unfold BitVec.toInt
    simp only [BitVec.toNat_ofInt, IntKind.bits]
    have hbmod : b % ((2 ^ 32 : Nat) : Int) = b := Int.emod_eq_of_lt hb0 (by omega)
    rw [hbmod]
    split <;> omega
  rw [hbi]
  simp only [BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofNat, hu32]
  have h1 : a % 2 ^ 32 = a := Nat.mod_eq_of_lt ha
  have h2 : b % ((2 ^ 32 : Nat) : Int) = b := Int.emod_eq_of_lt hb0 (by omega)
  rw [h1, h2]
  have hsub32 : a - b.toNat < 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt hsub32]
  omega

theorem bv_shl1_sub1_u32 (k : Nat) (hk : k ≤ 15) :
    BitVec.ofInt IntKind.u32.bits 1 <<<
        ((BitVec.ofNat IntKind.u32.bits k).toNat : Int).toNat -
      BitVec.ofInt IntKind.u32.bits (BitVec.ofInt IntKind.i32.bits 1).toInt =
      BitVec.ofNat IntKind.u32.bits (2 ^ k - 1) := by
  have hk32 : k < 2 ^ 32 := by omega
  have hu32 : IntKind.u32.bits = 32 := rfl
  have h1i : (BitVec.ofInt IntKind.i32.bits 1).toInt = 1 := by decide
  rw [h1i]
  apply BitVec.eq_of_toNat_eq
  have hpow_lt : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
  simp only [Int.toNat_natCast, BitVec.toNat_sub, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofInt, BitVec.toNat_ofNat, hu32]
  have hmodk : k % 2 ^ 32 = k := Nat.mod_eq_of_lt hk32
  have hmod1 : (1 : Int) % ((2 ^ 32 : Nat) : Int) = 1 := rfl
  rw [hmodk, hmod1]
  simp only [Int.toNat_one, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpow_lt,
    Nat.mod_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ 32)]
  have hpow_ge : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

theorem applyBinary_ptr_add_u32 {cfg tags m b off blk t1 t2 k el}
    (ht1 : t1.unqual = .ptr el) (hel : el.unqual = .int .u8) (ht2 : t2.unqual = .int .u32)
    (hb : m.blocks b = some blk) (h0 : 0 ≤ off.toInt) (hk : off.toInt.toNat + k ≤ blk.size)
    (hk32 : k < 2 ^ 32) :
    Sem.applyBinary cfg tags m .add (.ptr b off) t1 (.int .u32 (BitVec.ofNat IntKind.u32.bits k)) t2 =
      some (.ptr b (Int64.ofInt (off.toInt + k)), .ptr el) := by
  have h1 := isPtr_of_unqual_ptr ht1
  have _ht2 := ht2
  have hadd := evalPtrAdd_block_u8 (cfg := cfg) (tags := tags) hb h0 hk hel
  unfold Sem.applyBinary
  simp only [h1, Bool.true_or, ↓reduceIte, ht1]
  simp [Sem.valAsInt?, IntKind.bits, IntKind.signed, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk32, hadd]

theorem vcBinary_ptr_add_u32 {cfg tags m b off blk t1 t2 k el}
    (ht1 : t1.unqual = .ptr el) (hel : el.unqual = .int .u8) (ht2 : t2.unqual = .int .u32)
    (hb : m.blocks b = some blk) (h0 : 0 ≤ off.toInt) (hk : off.toInt.toNat + k ≤ blk.size)
    (hk32 : k < 2 ^ 32) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .add (.ptr b off) t1 (.int .u32 (BitVec.ofNat IntKind.u32.bits k)) t2 K =
      K (.ptr b (Int64.ofInt (off.toInt + k))) (.ptr el) := by
  dsimp only [vcBinary]
  have hne : (BinOp.add == .eq || BinOp.add == .ne) = false := rfl
  rw [hne, Bool.and_false, ite_bool_false]
  rw [applyBinary_ptr_add_u32 ht1 hel ht2 hb h0 hk hk32]

theorem applyBinary_ptr_sub_u32 {cfg tags m b off blk t1 t2 k el}
    (ht1 : t1.unqual = .ptr el) (hel : el.unqual = .int .u8) (ht2 : t2.unqual = .int .u32)
    (hb : m.blocks b = some blk) (h0 : 0 ≤ off.toInt) (hoff : off.toInt.toNat ≤ blk.size)
    (hk : k ≤ off.toInt.toNat) (hk32 : k < 2 ^ 32) :
    Sem.applyBinary cfg tags m .sub (.ptr b off) t1 (.int .u32 (BitVec.ofNat IntKind.u32.bits k)) t2 =
      some (.ptr b (Int64.ofInt (off.toInt - k)), .ptr el) := by
  have h1 := isPtr_of_unqual_ptr ht1
  have h2 : t2.isPtr = false := by rw [isPtr_eq_unqual, ht2]; rfl
  have hsub := evalPtrSub_block_u8 (cfg := cfg) (tags := tags) hb h0 hoff hk hel
  unfold Sem.applyBinary
  simp only [h1, h2, Bool.true_or, ↓reduceIte, ht1]
  simp [Sem.valAsInt?, IntKind.bits, IntKind.signed, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk32, hsub]

theorem vcBinary_ptr_sub_u32 {cfg tags m b off blk t1 t2 k el}
    (ht1 : t1.unqual = .ptr el) (hel : el.unqual = .int .u8) (ht2 : t2.unqual = .int .u32)
    (hb : m.blocks b = some blk) (h0 : 0 ≤ off.toInt) (hoff : off.toInt.toNat ≤ blk.size)
    (hk : k ≤ off.toInt.toNat) (hk32 : k < 2 ^ 32) {K : Val → CTy → Prop} :
    vcBinary cfg tags m .sub (.ptr b off) t1 (.int .u32 (BitVec.ofNat IntKind.u32.bits k)) t2 K =
      K (.ptr b (Int64.ofInt (off.toInt - k))) (.ptr el) := by
  dsimp only [vcBinary]
  have hne : (BinOp.sub == .eq || BinOp.sub == .ne) = false := rfl
  rw [hne, Bool.and_false, ite_bool_false]
  rw [applyBinary_ptr_sub_u32 ht1 hel ht2 hb h0 hoff hk hk32]

theorem vcStmtListGen_decl_reg_cons {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {nm : String} {ty : CTy} {hd2 : AnnStmt} {tl : List AnnStmt} :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k
        { regs := r, stack := stk, mem := m, os := os }
        (.decl { name := nm, ty := ty, isStatic := false, init? := none } :: hd2 :: tl) =
      (max 1 (sizeofTy prog.tags ty) < ptrDiffLimit ∧
       0 < max 1 (alignofTy prog.tags ty) ∧
       stk.lookup nm = none ∧
       vcStmtListGen strict prog cfg contracts baseEnv retTy k
         { regs := (nm, .undef, ty) :: r, stack := stk, mem := m, os := os } (hd2 :: tl)) := by
  rw [vcStmtListGen_cons_mk, vcStmtGen_decl_mk, vcDeclList_reg_none_mk, vcDeclList_nil_mk]

theorem vcStmtListGen_expr_cons {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {r : RegEnv} {stk : Env} {m : Mem} {os : OSState}
    {e : CExpr} {hd2 : AnnStmt} {tl : List AnnStmt} :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k
        { regs := r, stack := stk, mem := m, os := os } (.expr e :: hd2 :: tl) =
      vcExprDiscard prog cfg contracts baseEnv
        { regs := r, stack := stk, mem := m, os := os } [] [] e
        fun s1 _ _ => vcStmtListGen strict prog cfg contracts baseEnv retTy k s1 (hd2 :: tl) := by
  rw [vcStmtListGen_cons_mk, vcStmtGen_expr_mk]

def inffastCodePtrTy : CTy :=
  (CTy.typedef "code" (CTy.anonStruct
    [("op", .int .u8), ("bits", .int .u8), ("val", .int .u16)])).const_.ptr

def inffastDeclsVars : List VarDecl :=
  [ { name := "state", ty := (CTy.structTy "inflate_state").ptr },
    { name := "in", ty := (CTy.int .u8).const_.ptr },
    { name := "last", ty := (CTy.int .u8).const_.ptr },
    { name := "out", ty := (CTy.int .u8).ptr },
    { name := "beg", ty := (CTy.int .u8).ptr },
    { name := "end", ty := (CTy.int .u8).ptr },
    { name := "wsize", ty := .int .u32 },
    { name := "whave", ty := .int .u32 },
    { name := "wnext", ty := .int .u32 },
    { name := "window", ty := (CTy.int .u8).ptr },
    { name := "back", ty := .int .i32 },
    { name := "hold", ty := .int .u64 },
    { name := "bits", ty := .int .u32 },
    { name := "lcode", ty := inffastCodePtrTy },
    { name := "dcode", ty := inffastCodePtrTy },
    { name := "lmask", ty := .int .u32 },
    { name := "dmask", ty := .int .u32 },
    { name := "here", ty := inffastCodePtrTy },
    { name := "op", ty := .int .u32 },
    { name := "len", ty := .int .u32 },
    { name := "dist", ty := .int .u32 },
    { name := "from", ty := (CTy.int .u8).ptr },
    { name := "hold8", ty := CTy.typedef "Z_U8" (.int .u64) },
    { name := "last8", ty := (CTy.int .u8).const_.ptr },
    { name := "end8", ty := (CTy.int .u8).ptr } ]

theorem inffastDeclsAnn_eq :
    inffastDeclsAnn = inffastDeclsVars.map AnnStmt.decl := rfl

def inffastInitExprs : List CExpr :=
  [ CExpr.assign .eq (CExpr.var "state")
      (CExpr.cast (CTy.structTy "inflate_state").ptr ((CExpr.var "strm").arrow "state")),
    CExpr.assign .eq (CExpr.var "in") ((CExpr.var "strm").arrow "next_in"),
    CExpr.assign .eq (CExpr.var "last")
      (CExpr.binary .add (CExpr.var "in")
        (CExpr.binary .sub ((CExpr.var "strm").arrow "avail_in") (CExpr.lit 5)).paren),
    CExpr.assign .eq (CExpr.var "out") ((CExpr.var "strm").arrow "next_out"),
    CExpr.assign .eq (CExpr.var "beg")
      (CExpr.binary .sub (CExpr.var "out")
        (CExpr.binary .sub (CExpr.var "start") ((CExpr.var "strm").arrow "avail_out")).paren),
    CExpr.assign .eq (CExpr.var "end")
      (CExpr.binary .add (CExpr.var "out")
        (CExpr.binary .sub ((CExpr.var "strm").arrow "avail_out") (CExpr.lit 257)).paren),
    CExpr.assign .eq (CExpr.var "wsize") ((CExpr.var "state").arrow "wsize"),
    CExpr.assign .eq (CExpr.var "whave") ((CExpr.var "state").arrow "whave"),
    CExpr.assign .eq (CExpr.var "wnext") ((CExpr.var "state").arrow "wnext"),
    CExpr.assign .eq (CExpr.var "window") ((CExpr.var "state").arrow "window"),
    CExpr.assign .eq (CExpr.var "back")
      ((CExpr.binary .ne (CExpr.var "window") (CExpr.lit 0)).logAnd
        (CExpr.binary .eq
          (CExpr.binary .add (CExpr.var "out") ((CExpr.var "strm").arrow "avail_out"))
          (CExpr.binary .add (CExpr.var "window") (CExpr.var "wsize")))),
    CExpr.assign .eq (CExpr.var "hold") ((CExpr.var "state").arrow "hold"),
    CExpr.assign .eq (CExpr.var "bits") ((CExpr.var "state").arrow "bits"),
    CExpr.assign .eq (CExpr.var "lcode") ((CExpr.var "state").arrow "lencode"),
    CExpr.assign .eq (CExpr.var "dcode") ((CExpr.var "state").arrow "distcode"),
    CExpr.assign .eq (CExpr.var "lmask")
      (CExpr.binary .sub
        (CExpr.binary .shl (CExpr.lit 1 .u32 .U) ((CExpr.var "state").arrow "lenbits")).paren
        (CExpr.lit 1)),
    CExpr.assign .eq (CExpr.var "dmask")
      (CExpr.binary .sub
        (CExpr.binary .shl (CExpr.lit 1 .u32 .U) ((CExpr.var "state").arrow "distbits")).paren
        (CExpr.lit 1)) ]

theorem inffastInitAnn_eq :
    inffastInitAnn = inffastInitExprs.map AnnStmt.expr := rfl

theorem decl_bounds_ok (tags : TypeEnv) (ty : CTy)
    (h : (∃ el, ty = .ptr el) ∨ (∃ k, ty = .int k) ∨ ty = .typedef "Z_U8" (.int .u64)) :
    max 1 (sizeofTy tags ty) < ptrDiffLimit ∧ 0 < max 1 (alignofTy tags ty) := by
  rcases h with ⟨el, rfl⟩ | ⟨k, rfl⟩ | rfl
  · rw [sizeofTy_ptr, alignofTy_ptr]; decide
  · rw [sizeofTy_int, alignofTy_int]; cases k <;> decide
  · rw [← sizeofTy_unqual, ← alignofTy_unqual]
    change max 1 (sizeofTy tags (.int .u64)) < ptrDiffLimit ∧ 0 < max 1 (alignofTy tags (.int .u64))
    rw [sizeofTy_int, alignofTy_int]; decide

theorem list_append_eq_foldr {α} (xs ys : List α) :
    xs ++ ys = List.foldr List.cons ys xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, ih]; rfl

theorem inffastDeclsAnn_append (rest : List AnnStmt) :
    inffastDeclsAnn ++ rest = List.foldr List.cons rest (inffastDeclsVars.map AnnStmt.decl) := by
  rw [inffastDeclsAnn_eq, list_append_eq_foldr]

theorem inffastInitAnn_append (rest : List AnnStmt) :
    inffastInitAnn ++ rest = List.foldr List.cons rest (inffastInitExprs.map AnnStmt.expr) := by
  rw [inffastInitAnn_eq, list_append_eq_foldr]

theorem inflate_fast_decls_prefix {ctx : InffastCtx} {contracts : ContractEnv}
    {k : ContPost} {hd2 : AnnStmt} {tl : List AnnStmt} {startVal : Val}
    (hk : vcStmtListGen true ctx.prog zlibPointerConfig contracts ctx.gEnv .void k
      { regs := ({
        strm := .ptr ctx.sb ctx.soff, start := startVal,
        state := .undef, inPtr := .undef, lastPtr := .undef, outPtr := .undef,
        begPtr := .undef, endPtr := .undef, wsize := .undef, whave := .undef,
        wnext := .undef, window := .undef, back := .undef, hold := .undef,
        bits := .undef, lcode := .undef, dcode := .undef, lmask := .undef,
        dmask := .undef, here := .undef, op := .undef, len := .undef,
        dist := .undef, fromPtr := .undef, hold8 := .undef, last8 := .undef,
        end8 := .undef } : InffastRegs).toEnv,
        stack := [], mem := ctx.mInit, os := ctx.osInit } (hd2 :: tl)) :
    vcStmtListGen true ctx.prog zlibPointerConfig contracts ctx.gEnv .void k
      { regs := [("start", startVal, .int .u32),
                 ("strm", .ptr ctx.sb ctx.soff, strmParamTy)],
        stack := [], mem := ctx.mInit, os := ctx.osInit }
      (inffastDeclsAnn ++ (hd2 :: tl)) := by
  rw [inffastDeclsAnn_append]
  dsimp only [inffastDeclsVars, inffastCodePtrTy, List.map, List.foldr]
  repeat' (
    rw [vcStmtListGen_decl_reg_cons]
    refine ⟨(decl_bounds_ok ctx.prog.tags _ (by
      first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr (Or.inl ⟨_, rfl⟩) | exact Or.inr (Or.inr rfl))).1,
      (decl_bounds_ok ctx.prog.tags _ (by
      first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr (Or.inl ⟨_, rfl⟩) | exact Or.inr (Or.inr rfl))).2,
      rfl, ?_⟩)
  exact hk

theorem inflate_fast_prologue_tail_vc {ctx : InffastCtx} (init : InffastInitState ctx)
    {contracts : ContractEnv} {k : ContPost} {hdRest : AnnStmt} {tlRest : List AnnStmt}
    {startVal : Val} (hstartVal : startVal = .int .u32 ctx.start)
    (hk : ∀ (rv : InffastRegs),
      InffastMut ctx rv ctx.mInit ctx.osInit ctx.inOff0.toInt.toNat ctx.outOff0.toInt.toNat
        ctx.bits0 ctx.hold0 16200 init.strmVals init.stateVals false false →
      vcStmtListGen true ctx.prog zlibPointerConfig contracts ctx.gEnv .void k
        { regs := rv.toEnv, stack := [], mem := ctx.mInit, os := ctx.osInit } (hdRest :: tlRest))
    (bval : Bool) (hbval : bval = ctx.back) :
    vcStmtListGen true ctx.prog zlibPointerConfig contracts ctx.gEnv .void k
      { regs := ({
          strm := .ptr ctx.sb ctx.soff, start := startVal,
          state := .ptr ctx.stBid 0, inPtr := .ptr ctx.ib ctx.inOff0,
          lastPtr := .ptr ctx.ib (Int64.ofInt (ctx.inOff0.toInt + ↑(ctx.availIn0 - 5))),
          outPtr := .ptr ctx.ob ctx.outOff0,
          begPtr := .ptr ctx.ob (Int64.ofInt (ctx.outOff0.toInt - ↑(ctx.start.toNat - ctx.availOut0))),
          endPtr := .ptr ctx.ob (Int64.ofInt (ctx.outOff0.toInt + ↑(ctx.availOut0 - 257))),
          wsize := .int .u32 (BitVec.ofNat IntKind.u32.bits ctx.wsize),
          whave := .int .u32 (BitVec.ofNat IntKind.u32.bits ctx.whave),
          wnext := .int .u32 (BitVec.ofNat IntKind.u32.bits ctx.wnext),
          window := ctx.winVal, back := .int .i32 (if bval then 1 else 0),
          hold := .undef, bits := .undef, lcode := .undef, dcode := .undef,
          lmask := .undef, dmask := .undef, here := .undef, op := .undef,
          len := .undef, dist := .undef, fromPtr := .undef, hold8 := .undef,
          last8 := .undef, end8 := .undef } : InffastRegs).toEnv,
        stack := [], mem := ctx.mInit, os := ctx.osInit }
      (AnnStmt.expr (CExpr.assign .eq (CExpr.var "hold") ((CExpr.var "state").arrow "hold")) ::
       AnnStmt.expr (CExpr.assign .eq (CExpr.var "bits") ((CExpr.var "state").arrow "bits")) ::
       AnnStmt.expr (CExpr.assign .eq (CExpr.var "lcode") ((CExpr.var "state").arrow "lencode")) ::
       AnnStmt.expr (CExpr.assign .eq (CExpr.var "dcode") ((CExpr.var "state").arrow "distcode")) ::
       AnnStmt.expr (CExpr.assign .eq (CExpr.var "lmask")
         (CExpr.binary .sub (CExpr.binary .shl (.lit 1 .u32 .U) ((CExpr.var "state").arrow "lenbits")).paren (.lit 1))) ::
       AnnStmt.expr (CExpr.assign .eq (CExpr.var "dmask")
         (CExpr.binary .sub (CExpr.binary .shl (.lit 1 .u32 .U) ((CExpr.var "state").arrow "distbits")).paren (.lit 1))) ::
       hdRest :: tlRest) := by
  subst hbval
  have hstate := init.hstate
  have hbo_sz := ctx.hob0_size.choose_spec.2
  have hbo_sz63 := ctx.hob0_size.choose.sizeLt; rw [ptrDiffLimit_val] at hbo_sz63
  have hin_sz63 : ctx.inCap < 2 ^ 63 := by
    rcases ctx.hin0_buf with ⟨blk_i, _, _, hbi_sz, _⟩
    have := blk_i.sizeLt; rw [ptrDiffLimit_val] at this; omega
  have hfv_hold : init.stateVals "hold" = some (.int .u64 (BitVec.ofNat IntKind.u64.bits ctx.hold0)) :=
    init.hstate_hold
  have hfv_bits : init.stateVals "bits" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits ctx.bits0)) :=
    init.hstate_bits
  have hfv_lc := init.hstate_lencode
  have hfv_dc := init.hstate_distcode
  have hfv_lb : init.stateVals "lenbits" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits ctx.lenbits)) :=
    init.hstate_lenbits
  have hfv_db : init.stateVals "distbits" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits ctx.distbits)) :=
    init.hstate_distbits
  -- `[36]` `hold = state->hold;`
  rw [vcStmtListGen_expr_cons]; vc_unfold_to_loop
  rw [InffastRegs.lookup_hold]; vc_unfold_to_loop
  vc_arrow_read
  vc_unfold_to_loop
  rw [InffastRegs.lookup_hold]; vc_unfold_to_loop
  refine ⟨⟨_, rfl⟩, ?_⟩; intro bv' hbv'; subst hbv'
  rw [InffastRegs.set_hold]
  -- `[37]` `bits = state->bits;`
  rw [vcStmtListGen_expr_cons]; vc_unfold_to_loop
  rw [InffastRegs.lookup_bits]; vc_unfold_to_loop
  vc_arrow_read
  vc_unfold_to_loop
  rw [InffastRegs.lookup_bits]; vc_unfold_to_loop
  refine ⟨⟨_, rfl⟩, ?_⟩; intro bv' hbv'; subst hbv'
  rw [InffastRegs.set_bits]
  -- `[38]` `lcode = state->lencode;`
  rw [vcStmtListGen_expr_cons]; vc_unfold_to_loop
  rw [InffastRegs.lookup_lcode]; vc_unfold_to_loop
  vc_arrow_read
  vc_unfold_to_loop
  rw [InffastRegs.lookup_lcode]; vc_unfold_to_loop
  rw [ctx.hlcodeVal]
  dsimp only [vcCast, vcPureCast?, ValScalarTyped, vcBindVal]
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun off' hoff' => ?_⟩; subst hoff'
  rw [← ctx.hlcodeVal, InffastRegs.set_lcode]
  -- `[39]` `dcode = state->distcode;`
  rw [vcStmtListGen_expr_cons]; vc_unfold_to_loop
  rw [InffastRegs.lookup_dcode]; vc_unfold_to_loop
  vc_arrow_read
  vc_unfold_to_loop
  rw [InffastRegs.lookup_dcode]; vc_unfold_to_loop
  rw [ctx.hdcodeVal]
  dsimp only [vcCast, vcPureCast?, ValScalarTyped, vcBindVal]
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun off' hoff' => ?_⟩; subst hoff'
  rw [← ctx.hdcodeVal, InffastRegs.set_dcode]
  -- `[40]` `lmask = (1U << state->lenbits) - 1;`
  rw [vcStmtListGen_expr_cons]; vc_unfold_to_loop
  rw [InffastRegs.lookup_lmask]; vc_unfold_to_loop
  vc_arrow_read
  vc_unfold_to_loop
  have hlb15 := ctx.hlbits.2.1
  refine ⟨⟨by simp [IntKind.bits]; omega, by simp [IntKind.bits]; omega⟩, ?_⟩
  rw [bv_shl1_sub1_u32 ctx.lenbits hlb15]
  rw [InffastRegs.lookup_lmask]; vc_unfold_to_loop
  refine ⟨⟨_, rfl⟩, ?_⟩; intro bv' hbv'; subst hbv'
  rw [InffastRegs.set_lmask]
  -- `[41]` `dmask = (1U << state->distbits) - 1;`
  rw [vcStmtListGen_expr_cons]; vc_unfold_to_loop
  rw [InffastRegs.lookup_dmask]; vc_unfold_to_loop
  vc_arrow_read
  vc_unfold_to_loop
  have hdb15 := ctx.hdbits.2.1
  refine ⟨⟨by simp [IntKind.bits]; omega, by simp [IntKind.bits]; omega⟩, ?_⟩
  rw [bv_shl1_sub1_u32 ctx.distbits hdb15]
  rw [InffastRegs.lookup_dmask]; vc_unfold_to_loop
  refine ⟨⟨_, rfl⟩, ?_⟩; intro bv' hbv'; subst hbv'
  rw [InffastRegs.set_dmask]
  rw [hstartVal]
  apply hk _
  refine {
    hm_next := Nat.le_refl _
    hos := rfl
    heff := (LocalEffect.refl ctx.mInit ctx.osInit).mono
      (fun x i hx => False.elim (inMutRanges_nil x i hx))
      (fun x hx => False.elim (touchesBlock_nil x hx))
      (fun _ h => h) (fun _ h => h)
    hin_bounds := ⟨Nat.le_refl _, by have := ctx.hinOff0_nonneg; have := ctx.hinCap; omega⟩
    hout_bounds := ⟨Nat.le_refl _, by
      have := ctx.houtOff0_nonneg; have := ctx.houtCap; have := ctx.houtOff0_eq; have := ctx.hout0_le; omega⟩
    hbits_bound := by
      have h32 : (if false = true then 64 else 32) = 32 := rfl
      rw [h32]; have := ctx.hbits0; omega
    hhold_bound := ctx.hhold0_lt
    hconserve := by
      have h0 : (if false = true then (1 : Int) else 0) = 0 := rfl
      rw [h0, Int.toNat_of_nonneg ctx.hinOff0_nonneg]; omega
    hmode := Or.inl rfl
    hmsg_ok := ⟨(fun h => nomatch h), fun _ => rfl⟩
    hob_same := fun _ => rfl
    hstrm := init.hstrm
    hstrm_state := init.hstrm_state
    hstate := init.hstate
    hstate_mode := init.hstate_mode
    hstate_sane := init.hstate_sane
    hin_buf := ctx.hin0_buf
    hout_buf := ctx.hout0_buf
    hback_win := fun hb hweq => by
      rcases (ctx.hback_spec.2 hb).2.2.2.2 with h0 | ⟨_, hrb⟩
      · exact absurd hweq (by have := (ctx.hback_spec.2 hb).2.2.2.1; have := ctx.hout0; have := ctx.hout0_le; omega)
      · exact hrb
    hwin_buf := fun hb wb hwb hwh => by
      rcases ctx.hback_spec.1 hb with ⟨_, _, hwh0, _⟩ |
          ⟨wb', wblk, _, hwb_eq, _, _, _, _, _, _, _, _, hrb, _⟩
      · omega
      · rw [hwb] at hwb_eq; cases hwb_eq
        rcases hrb with h0 | hrb
        · omega
        · exact hrb
    hrv_strm := rfl
    hrv_start := rfl
    hrv_state := rfl
    hrv_in := by
      dsimp only; congr 1; apply int64_eq_of_toInt_eq
      have := ctx.hinOff0_nonneg; have := ctx.hinCap
      rw [int64_ofNat_toInt (by omega), Int.toNat_of_nonneg ctx.hinOff0_nonneg]
    hrv_last := by
      dsimp only; congr 1; apply int64_eq_of_toInt_eq
      have := ctx.hinOff0_nonneg; have := ctx.hinCap; have := ctx.hin0
      rw [int64_ofNat_toInt (by omega), int64_ofInt_toInt (by omega) (by omega)]
      omega
    hrv_out := by
      dsimp only; congr 1; apply int64_eq_of_toInt_eq
      have := ctx.houtOff0_nonneg; have := ctx.houtCap; have := ctx.houtOff0_eq; have := ctx.hout0_le
      rw [int64_ofNat_toInt (by omega), Int.toNat_of_nonneg ctx.houtOff0_nonneg]
    hrv_beg := by
      dsimp only; congr 1; apply int64_eq_of_toInt_eq
      have := ctx.begPos_le_outOff0; have := ctx.hout0; have := ctx.hout0_le
      have := ctx.houtOff0_eq; have := ctx.houtOff0_nonneg; have := ctx.houtCap
      rw [int64_ofNat_toInt (by omega), int64_ofInt_toInt (by omega) (by omega)]
      omega
    hrv_end := by
      refine congrArg (Val.ptr ctx.ob) (int64_eq_of_toInt_eq ?_)
      have := ctx.hout0; have := ctx.hout0_le; have := ctx.houtOff0_eq
      have := ctx.houtOff0_nonneg; have := ctx.houtCap
      rw [int64_ofNat_toInt (by omega), int64_ofInt_toInt (by omega) (by omega)]
      omega
    hrv_wsize := rfl
    hrv_whave := rfl
    hrv_wnext := rfl
    hrv_window := rfl
    hrv_back := rfl
    hrv_hold := fun _ => rfl
    hrv_hold8 := fun h => by cases h
    hrv_bits := rfl
    hrv_lcode := rfl
    hrv_dcode := rfl
    hrv_lmask := by
      dsimp only; congr 1; apply BitVec.eq_of_toNat_eq
      simpa [IntKind.bits] using congrArg BitVec.toNat ctx.hlmask.symm
    hrv_dmask := by
      dsimp only; congr 1; apply BitVec.eq_of_toNat_eq
      simpa [IntKind.bits] using congrArg BitVec.toNat ctx.hdmask.symm
    hrv_last8 := fun h => by cases h
    hrv_end8 := fun h => by cases h }

theorem inflate_fast_prologue_vc {ctx : InffastCtx} (init : InffastInitState ctx)
    {contracts : ContractEnv} {k : ContPost} {hdRest : AnnStmt} {tlRest : List AnnStmt}
    (hk : ∀ (rv : InffastRegs),
      InffastMut ctx rv ctx.mInit ctx.osInit ctx.inOff0.toInt.toNat ctx.outOff0.toInt.toNat
        ctx.bits0 ctx.hold0 16200 init.strmVals init.stateVals false false →
      vcStmtListGen true ctx.prog zlibPointerConfig contracts ctx.gEnv .void k
        { regs := rv.toEnv, stack := [], mem := ctx.mInit, os := ctx.osInit } (hdRest :: tlRest)) :
    vcStmtListGen true ctx.prog zlibPointerConfig contracts ctx.gEnv .void k
      { regs := [("start", .int .u32 ctx.start, .int .u32),
                 ("strm", .ptr ctx.sb ctx.soff, strmParamTy)],
        stack := [], mem := ctx.mInit, os := ctx.osInit }
      (inffastPrologueAnn ++ (hdRest :: tlRest)) := by
  suffices hgen : ∀ startVal : Val, startVal = .int .u32 ctx.start →
      vcStmtListGen true ctx.prog zlibPointerConfig contracts ctx.gEnv .void k
        { regs := [("start", startVal, .int .u32), ("strm", .ptr ctx.sb ctx.soff, strmParamTy)],
          stack := [], mem := ctx.mInit, os := ctx.osInit }
        (inffastPrologueAnn ++ (hdRest :: tlRest)) from hgen _ rfl
  intro startVal hstartVal
  rw [show inffastPrologueAnn = inffastDeclsAnn ++ inffastInitAnn from rfl, List.append_assoc,
    inffastInitAnn_append]
  dsimp only [inffastInitExprs, List.map, List.foldr]
  apply inflate_fast_decls_prefix
  have hstrm := init.hstrm
  have hstate := init.hstate
  have hfv_state := init.hstrm_state
  have hfv_nin := init.hstrm_next_in
  have hfv_ain : init.strmVals "avail_in" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits ctx.availIn0)) :=
    init.hstrm_avail_in
  have hfv_nout := init.hstrm_next_out
  have hfv_aout : init.strmVals "avail_out" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits ctx.availOut0)) :=
    init.hstrm_avail_out
  have hfv_ws : init.stateVals "wsize" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits ctx.wsize)) :=
    init.hstate_wsize
  have hfv_wh : init.stateVals "whave" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits ctx.whave)) :=
    init.hstate_whave
  have hfv_wn : init.stateVals "wnext" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits ctx.wnext)) :=
    init.hstate_wnext
  have hfv_win := init.hstate_window
  have hfv_hold : init.stateVals "hold" = some (.int .u64 (BitVec.ofNat IntKind.u64.bits ctx.hold0)) :=
    init.hstate_hold
  have hfv_bits : init.stateVals "bits" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits ctx.bits0)) :=
    init.hstate_bits
  have hfv_lc := init.hstate_lencode
  have hfv_dc := init.hstate_distcode
  have hfv_lb : init.stateVals "lenbits" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits ctx.lenbits)) :=
    init.hstate_lenbits
  have hfv_db : init.stateVals "distbits" = some (.int .u32 (BitVec.ofNat IntKind.u32.bits ctx.distbits)) :=
    init.hstate_distbits
  have hbo_blk := ctx.hob0_size.choose_spec.1
  have hbo_sz := ctx.hob0_size.choose_spec.2
  rcases ctx.hin0_buf with ⟨blk_i, hbi_blk, _, hbi_sz, _⟩
  have hinCap_eq := ctx.hinCap
  have houtCap_eq := ctx.outCap_eq
  -- `[25]` `state = (struct inflate_state *)strm->state;`
  rw [vcStmtListGen_expr_cons]; vc_unfold_to_loop
  rw [InffastRegs.lookup_state]; vc_unfold_to_loop
  vc_arrow_read
  vc_unfold_to_loop
  rw [InffastRegs.lookup_state]; vc_unfold_to_loop
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun off' hoff' => ?_⟩; subst hoff'
  rw [InffastRegs.set_state]
  -- `[26]` `in = strm->next_in;`
  rw [vcStmtListGen_expr_cons]; vc_unfold_to_loop
  rw [InffastRegs.lookup_in]; vc_unfold_to_loop
  vc_arrow_read
  vc_unfold_to_loop
  rw [InffastRegs.lookup_in]; vc_unfold_to_loop
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun off' hoff' => ?_⟩; subst hoff'
  rw [InffastRegs.set_in]
  -- `[27]` `last = in + (strm->avail_in - 5);`
  rw [vcStmtListGen_expr_cons]; vc_unfold_to_loop
  rw [InffastRegs.lookup_last]; vc_unfold_to_loop
  rw [InffastRegs.lookup_in]; vc_unfold_to_loop
  vc_arrow_read
  vc_unfold_to_loop
  rw [bv_sub_u32_i32 ctx.availIn0 5 (by decide) (by decide) (by have := ctx.hin0; omega) ctx.hin0_u32]
  rw [applyBinary_ptr_add_u32 rfl rfl rfl hbi_blk ctx.hinOff0_nonneg
    (by have := ctx.hin0; omega) (by have := ctx.hin0_u32; omega)]
  vc_unfold_to_loop
  rw [InffastRegs.lookup_last]; vc_unfold_to_loop
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun off' hoff' => ?_⟩; subst hoff'
  rw [InffastRegs.set_last]
  -- `[28]` `out = strm->next_out;`
  rw [vcStmtListGen_expr_cons]; vc_unfold_to_loop
  rw [InffastRegs.lookup_out]; vc_unfold_to_loop
  vc_arrow_read
  vc_unfold_to_loop
  rw [InffastRegs.lookup_out]; vc_unfold_to_loop
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun off' hoff' => ?_⟩; subst hoff'
  rw [InffastRegs.set_out]
  -- `[29]` `beg = out - (start - strm->avail_out);`
  rw [vcStmtListGen_expr_cons]; vc_unfold_to_loop
  rw [InffastRegs.lookup_beg]; vc_unfold_to_loop
  rw [InffastRegs.lookup_out]; vc_unfold_to_loop
  rw [InffastRegs.lookup_start, hstartVal]; vc_unfold_to_loop
  constructor; · intro h; cases h
  vc_arrow_read
  vc_unfold_to_loop
  have hstart_eq : Val.int .u32 ctx.start =
      Val.int .u32 (BitVec.ofNat IntKind.u32.bits ctx.start.toNat) := by
    congr 1; apply BitVec.eq_of_toNat_eq; simp [IntKind.bits]
  rw [hstart_eq]
  rw [vcBinary_sub_u32_u32 ctx.start.toNat ctx.availOut0 ctx.hout0_le ctx.hstart_u32 rfl rfl]
  rw [← hstart_eq, ← hstartVal]
  rw [vcBinary_ptr_sub_u32 rfl rfl rfl hbo_blk ctx.houtOff0_nonneg
    (by have := ctx.hout0; omega)
    (by have := ctx.houtOff0_eq; have := ctx.hout0_le; omega)
    (by have := ctx.hstart_u32; omega)]
  vc_unfold_to_loop
  rw [InffastRegs.lookup_beg]; vc_unfold_to_loop
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun off' hoff' => ?_⟩; subst hoff'
  rw [InffastRegs.set_beg]
  -- `[30]` `end = out + (strm->avail_out - 257);`
  rw [vcStmtListGen_expr_cons]; vc_unfold_to_loop
  rw [InffastRegs.lookup_end]; vc_unfold_to_loop
  rw [InffastRegs.lookup_out]; vc_unfold_to_loop
  vc_arrow_read
  vc_unfold_to_loop
  rw [bv_sub_u32_i32 ctx.availOut0 257 (by decide) (by decide) (by have := ctx.hout0; omega)
    (by have := ctx.hout0_le; have := ctx.hstart_u32; omega)]
  rw [applyBinary_ptr_add_u32 rfl rfl rfl hbo_blk ctx.houtOff0_nonneg
    (by have := ctx.hout0; omega)
    (by have := ctx.hout0_le; have := ctx.hstart_u32; omega)]
  vc_unfold_to_loop
  rw [InffastRegs.lookup_end]; vc_unfold_to_loop
  refine ⟨Or.inr ⟨_, _, rfl⟩, fun off' hoff' => ?_⟩; subst hoff'
  rw [InffastRegs.set_end]
  -- `[31]` `wsize = state->wsize;`
  rw [vcStmtListGen_expr_cons]; vc_unfold_to_loop
  rw [InffastRegs.lookup_wsize]; vc_unfold_to_loop
  vc_arrow_read
  vc_unfold_to_loop
  rw [InffastRegs.lookup_wsize]; vc_unfold_to_loop
  refine ⟨⟨_, rfl⟩, ?_⟩; intro bv' hbv'; subst hbv'
  rw [InffastRegs.set_wsize]
  -- `[32]` `whave = state->whave;`
  rw [vcStmtListGen_expr_cons]; vc_unfold_to_loop
  rw [InffastRegs.lookup_whave]; vc_unfold_to_loop
  vc_arrow_read
  vc_unfold_to_loop
  rw [InffastRegs.lookup_whave]; vc_unfold_to_loop
  refine ⟨⟨_, rfl⟩, ?_⟩; intro bv' hbv'; subst hbv'
  rw [InffastRegs.set_whave]
  -- `[33]` `wnext = state->wnext;`
  rw [vcStmtListGen_expr_cons]; vc_unfold_to_loop
  rw [InffastRegs.lookup_wnext]; vc_unfold_to_loop
  vc_arrow_read
  vc_unfold_to_loop
  rw [InffastRegs.lookup_wnext]; vc_unfold_to_loop
  refine ⟨⟨_, rfl⟩, ?_⟩; intro bv' hbv'; subst hbv'
  rw [InffastRegs.set_wnext]
  -- `[34]` `window = state->window;`
  rw [vcStmtListGen_expr_cons]; vc_unfold_to_loop
  rw [InffastRegs.lookup_window]; vc_unfold_to_loop
  vc_arrow_read
  vc_unfold_to_loop
  rw [InffastRegs.lookup_window]; dsimp only [vcDiscardAssignStepCont]
  have hwin_cases : ctx.winVal = .null ∨ ∃ wb wo, ctx.winVal = .ptr wb wo := by
    cases hbk : ctx.back
    · rcases ctx.hback_spec.1 hbk with ⟨h, _⟩ | ⟨wb, _, h, _⟩
      · exact Or.inl h
      · exact Or.inr ⟨wb, 0, h⟩
    · exact Or.inr ⟨ctx.ob, Int64.ofNat ctx.begPos, (ctx.hback_spec.2 hbk).1⟩
  have hwin_step : ∀ {K : Val → Prop}, K ctx.winVal →
      vcCast ctx.mInit (.ptr (.int .u8)) ctx.winVal
        (fun cv _ => ValScalarTyped (.ptr (.int .u8)) cv ∧ vcBindVal cv K) := by
    intro K hk_win
    rcases hwin_cases with hnull | ⟨wb0, wo0, hptr⟩
    · rw [hnull] at hk_win ⊢; vc_unfold_to_loop
      exact ⟨Or.inl rfl, hk_win⟩
    · rw [hptr] at hk_win ⊢; vc_unfold_to_loop
      exact ⟨Or.inr ⟨wb0, wo0, rfl⟩, fun _ hoff' => hoff' ▸ hk_win⟩
  refine ⟨rfl, hwin_step ?_⟩
  rw [InffastRegs.set_window]
  -- `[35]` `back = window != Z_NULL && out + strm->avail_out == window + wsize;`
  rw [vcStmtListGen_expr_cons]; vc_unfold_to_loop
  rw [InffastRegs.lookup_back]; vc_unfold_to_loop
  rw [InffastRegs.lookup_window]; dsimp only
  let hback_tail := inflate_fast_prologue_tail_vc init hstartVal hk
  cases hbk : ctx.back
  · rcases ctx.hback_spec.1 hbk with ⟨hwin, hwsize0, hwhave0, hwnext0⟩ |
        ⟨wb, wblk, hwin, hwb_eq, hwb_st, hwb_ob, hwb_ib, hwb_sb, hwb_blk, hw_sz, _⟩
    · rw [hwin]; vc_unfold_to_loop
      constructor
      · intro h0; exfalso; apply h0; decide
      · intro _
        rw [InffastRegs.lookup_back]; vc_unfold_to_loop
        refine ⟨⟨_, rfl⟩, ?_⟩; intro bv' hbv'; subst hbv'
        rw [InffastRegs.set_back, ← hwin]
        exact hback_tail false hbk.symm
    · rw [hwin]; vc_unfold_to_loop
      constructor
      · intro _
        rw [InffastRegs.lookup_out]; vc_unfold_to_loop
        vc_arrow_read
        vc_unfold_to_loop
        rw [applyBinary_ptr_add_u32 rfl rfl rfl hbo_blk ctx.houtOff0_nonneg
          (by have := ctx.hout0; omega) (by have := ctx.hout0_le; have := ctx.hstart_u32; omega)]
        vc_unfold_to_loop
        rw [InffastRegs.lookup_window]; vc_unfold_to_loop
        rw [InffastRegs.lookup_wsize]; vc_unfold_to_loop
        rw [applyBinary_ptr_add_u32 rfl rfl rfl hwb_blk (by decide)
          (by simpa using hw_sz) ctx.hwsize_u32]
        dsimp only
        rw [vcBinary_ptr_ptr_eq]
        simp only [beq_false_of_ne hwb_ob.symm, Bool.false_and, ite_bool_false]
        vc_unfold_to_loop
        constructor
        · intro h0; exfalso; apply h0; decide
        · intro _
          rw [InffastRegs.lookup_back]; vc_unfold_to_loop
          refine ⟨⟨_, rfl⟩, ?_⟩; intro bv' hbv'; subst hbv'
          rw [InffastRegs.set_back, ← hwin]
          exact hback_tail false hbk.symm
      · intro h0; exfalso; apply h0; decide
  · rcases ctx.hback_spec.2 hbk with ⟨hwin, hwb_eq, hwnext0, hwsize_eq, _⟩
    rw [hwin]; vc_unfold_to_loop
    constructor
    · intro _
      rw [InffastRegs.lookup_out]; vc_unfold_to_loop
      vc_arrow_read
      vc_unfold_to_loop
      rw [applyBinary_ptr_add_u32 rfl rfl rfl hbo_blk ctx.houtOff0_nonneg
        (by have := ctx.hout0; omega) (by have := ctx.hout0_le; have := ctx.hstart_u32; omega)]
      vc_unfold_to_loop
      rw [InffastRegs.lookup_window]; vc_unfold_to_loop
      rw [InffastRegs.lookup_wsize]; vc_unfold_to_loop
      have hbo_sz63 := ctx.hob0_size.choose.sizeLt; rw [ptrDiffLimit_val] at hbo_sz63
      have hbeg_toInt : (Int64.ofNat ctx.begPos).toInt = ctx.begPos := by
        rw [int64_ofNat_toInt]; have := ctx.begPos_le_outOff0; have := ctx.hout0; omega
      have hbeg_nonneg : 0 ≤ (Int64.ofNat ctx.begPos).toInt := by omega
      have hwin_sz : (Int64.ofNat ctx.begPos).toInt.toNat + ctx.wsize ≤ (ctx.hob0_size.choose).size := by
        rw [hbeg_toInt, Int.toNat_natCast, hwsize_eq, ← ctx.houtCap]; exact hbo_sz
      rw [applyBinary_ptr_add_u32 rfl rfl rfl hbo_blk hbeg_nonneg hwin_sz ctx.hwsize_u32]
      have hoff_eq : Int64.ofInt (ctx.outOff0.toInt + ctx.availOut0) =
          Int64.ofInt ((Int64.ofNat ctx.begPos).toInt + ctx.wsize) := by
        apply int64_eq_of_toInt_eq
        have := ctx.houtOff0_nonneg; have := ctx.houtCap; have := ctx.hout0_le
        rw [int64_ofInt_toInt (by omega) (by omega), int64_ofInt_toInt (by omega) (by omega),
          hbeg_toInt, hwsize_eq, ctx.houtOff0_eq]
        omega
      rw [← hoff_eq]
      dsimp only
      rw [vcBinary_ptr_ptr_eq]
      simp only [CTy.isPtr, CTy.unqual, Bool.true_or, BEq.refl, Bool.and_self, ↓reduceIte]
      dsimp only [vcBranch, vcTruthy]
      rw [← hwin]
      constructor
      · intro _
        rw [InffastRegs.lookup_back]
        dsimp only [vcDiscardAssignStepCont, vcCast, vcPureCast?, ValScalarTyped, vcBindVal]
        refine ⟨rfl, ⟨_, rfl⟩, ?_⟩; intro bv' hbv'; subst hbv'
        rw [InffastRegs.set_back]
        exact hback_tail true hbk.symm
      · intro h0; exfalso; exact h0 (by decide : (1 : BitVec IntKind.i32.bits) ≠ 0)
    · intro h0; exfalso; exact h0 (by decide : (1 : BitVec IntKind.i32.bits) ≠ 0)

end Zlib.Proof
