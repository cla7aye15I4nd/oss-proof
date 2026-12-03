import Nghttp2.Proof.HelperCore
import Nghttp2.Proof.Simple

/-!
# Verified Safety & Termination Proofs for `lib/nghttp2_http.c` (`Nghttp2.Proof.HttpCore`)

Proves `nghttp2_http_on_remote_end_stream` (`lib/nghttp2_http.c`) on the real linked program
(`Nghttp2.Proof.linked`) using `SepLogic.PCM.ContractBridge`, plus shared `readField_liveBounded`
and `readVal_int_shape` helpers reused by `Nghttp2.Proof.SessionCore`.
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace Nghttp2.Proof.HttpCore

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM SepLogic.PCM.ContractBridge
open SepLogic.PCM.LoopFreeTerm Nghttp2.Spec Nghttp2.Proof Nghttp2.Proof.Simple
open Nghttp2.Proof.HelperCore Nghttp2.Lib.Http Nghttp2.Lib.Stream

private abbrev u32Td : CTy := .typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))
private abbrev i64Td : CTy := .typedef "int64_t" (.typedef "__int64_t" (.int .i64))
private abbrev streamTy : CTy := .typedef "nghttp2_stream" (.structTy "nghttp2_stream")

/-! ## 0. Layout & Linkage Facts -/

private abbrev streamFields : List (String × CTy) :=
  match streamTU.items.find? (fun | .tagDecl false (some "nghttp2_stream") _ _ _ => true | _ => false) with
  | some (.tagDecl false (some "nghttp2_stream") _ fs _) => fs
  | _ => []

private abbrev streamSmallEnv : TypeEnv := [("nghttp2_stream", .structDef streamFields 1)]

private theorem stream_tags_lookup :
    linked.tags.lookup "nghttp2_stream" = some (.structDef streamFields 1) := rfl

private theorem streamSmallEnv_sub : ∀ tag defn,
    streamSmallEnv.lookup tag = some defn → linked.tags.lookup tag = some defn := by
  intro tag defn h
  unfold streamSmallEnv at h; simp only [List.lookup] at h
  split at h
  · rename_i heq; have ht : tag = "nghttp2_stream" := beq_iff_eq.mp heq
    subst ht; injection h with hd; subst hd; exact stream_tags_lookup
  · cases h

theorem stream_field_content_length :
    fieldLayout? linked.tags (.structTy "nghttp2_stream") "content_length" = some (16, i64Td) := by
  rw [LayoutFast.fieldLayout_struct_eq_fast_small streamSmallEnv_sub (d := 0) rfl
    (by rw [baseProg_tags_len]; omega) (by decide)]; rfl

theorem stream_field_recv_content_length :
    fieldLayout? linked.tags (.structTy "nghttp2_stream") "recv_content_length" = some (24, i64Td) := by
  rw [LayoutFast.fieldLayout_struct_eq_fast_small streamSmallEnv_sub (d := 0) rfl
    (by rw [baseProg_tags_len]; omega) (by decide)]; rfl

theorem stream_field_http_flags :
    fieldLayout? linked.tags (.structTy "nghttp2_stream") "http_flags" = some (112, u32Td) := by
  rw [LayoutFast.fieldLayout_struct_eq_fast_small streamSmallEnv_sub (d := 0) rfl
    (by rw [baseProg_tags_len]; omega) (by decide)]; rfl

private theorem linked_fns_remote_end :
    linked.fns "nghttp2_http_on_remote_end_stream" = some httpTU_fn_nghttp2_http_on_remote_end_stream :=
  linked_fns_http (by decide) (by decide) rfl

private theorem linked_proto_remote_end :
    linked.fnProtos "nghttp2_http_on_remote_end_stream" = some (.int .i32, [.ptr streamTy], false) :=
  linked_protos_session (by decide) rfl

/-! ## Shared Concrete → PCM Bridges -/

theorem readVal_int_shape {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64}
    {ty : CTy} {k : IntKind} {v : Val}
    (hsk : scalarKind? ty = some (.int k)) (h : readVal tags m b off ty = some v) :
    ∃ bv : BitVec k.bits, v = .int k bv := by
  obtain ⟨_, _, _, _, _, _, _, henc⟩ := Nghttp2.Proof.PCM.readVal_to_raw hsk h
  unfold encodeTyped? at henc
  rw [hsk] at henc; simp only [Option.bind_some] at henc
  unfold encodeScalar? at henc
  rcases v with _ | _ | ⟨k', bv⟩ | _ | _ | _ | _ <;> try cases henc
  cases k <;> cases k' <;> try cases henc
  all_goals exact ⟨bv, rfl⟩

theorem readable0_bounds {m : Mem} {p : Val} (hr : Readable m p 0) :
    ∃ b off blk, p = .ptr b off ∧ m.blocks b = some blk ∧ 0 ≤ off.toInt ∧ off.toInt.toNat ≤ blk.size := by
  obtain ⟨b, off, blk, rfl, hb, hin, _⟩ := hr
  have ⟨h0, hhi⟩ := inBounds_iff.mp hin
  exact ⟨b, off, blk, rfl, hb, h0, by omega⟩

theorem nat_add_lt_2p63_of_nonneg {a b : Nat}
    (ha : a < ptrDiffLimit) (hb : b < 2 ^ 30)
    (hnonneg : 0 ≤ (Int64.ofInt ((a + b : Nat) : Int)).toInt) :
    ((a + b : Nat) : Int) < 2 ^ 63 := by
  refine Classical.byContradiction fun hge => ?_
  have hlt64 : ((a + b : Nat) : Int) < 2 ^ 64 := by rw [ptrDiffLimit_val] at ha; omega
  have hmod : Int64.ofInt ((a + b : Nat) : Int) = Int64.ofInt (((a + b : Nat) : Int) - 2 ^ 64) := by
    show Int64.ofUInt64 ⟨BitVec.ofInt 64 _⟩ = Int64.ofUInt64 ⟨BitVec.ofInt 64 _⟩
    congr 2; apply BitVec.eq_of_toInt_eq
    simp [BitVec.toInt_ofInt, Int.bmod_def]
  have hneg : (Int64.ofInt ((a + b : Nat) : Int)).toInt = ((a + b : Nat) : Int) - 2 ^ 64 := by
    rw [hmod]; exact C99.Proof.int64_ofInt_toInt (by omega) (by omega)
  omega

theorem readField_liveBounded {tags : TypeEnv} {m : Mem} {b : BlockId} {off : Int64} {blk : Block}
    {st fld : String} {foff : Nat} {fty : CTy} {sk : ScalarKind}
    (hfl : fieldLayout? tags (.structTy st) fld = some (foff, fty))
    (hfoffLt : foff < 2 ^ 30)
    (hval : isValueTy fty = true)
    (hsk : scalarKind? fty = some sk)
    (hb : m.blocks b = some blk)
    (h0 : 0 ≤ off.toInt) (hle : off.toInt.toNat ≤ blk.size)
    (hfi : FieldInit tags m (.ptr b off) st fld) :
    ∃ (v : Val) (h : Heaplet),
      off.toInt.toNat + foff + sizeofTy tags fty ≤ blk.size ∧
      readVal tags m b (Int64.ofInt ((off.toInt.toNat + foff : Nat) : Int)) fty = some v ∧
      PointsTo tags b (off.toInt.toNat + foff) q16 fty v h ∧
      LiveBounded m h 1 16 := by
  unfold FieldInit readField? at hfi
  rw [hfl] at hfi
  simp only [bind, Option.bind] at hfi
  obtain ⟨v, hrd⟩ := Option.isSome_iff_exists.mp hfi
  have hsumEq : Int64.ofInt (off.toInt + (foff : Nat)) = Int64.ofInt ((off.toInt.toNat + foff : Nat) : Int) := by
    congr 1; omega
  rw [hsumEq] at hrd
  obtain ⟨blk', bs, hb', hlo', hhi', _, _, henc⟩ := Nghttp2.Proof.PCM.readVal_to_raw hsk hrd
  rw [hb, Option.some.injEq] at hb'; subst hb'
  have hsz : bs.length = sizeofTy tags fty := (encodeTyped?_length tags henc).1
  have hblkLt := blk.sizeLt
  have hSum63 : ((off.toInt.toNat + foff : Nat) : Int) < 2 ^ 63 :=
    nat_add_lt_2p63_of_nonneg (Nat.lt_of_le_of_lt hle hblkLt) hfoffLt hlo'
  have hToInt : (Int64.ofInt ((off.toInt.toNat + foff : Nat) : Int)).toInt = ((off.toInt.toNat + foff : Nat) : Int) :=
    C99.Proof.int64_ofInt_toInt (by omega) hSum63
  rw [hToInt, Int.toNat_natCast, hsz] at hhi'
  have hlimF : off.toInt.toNat + foff < ptrDiffLimit := by
    have : off.toInt.toNat + foff ≤ off.toInt.toNat + foff + sizeofTy tags fty := Nat.le_add_right _ _
    exact Nat.lt_of_le_of_lt (Nat.le_trans this hhi') hblkLt
  obtain ⟨h, hPT, hLB⟩ := pointsTo_liveBounded hval hlimF hrd
  exact ⟨v, h, hhi', hrd, hPT, hLB⟩

theorem globalsKept_of_writes_nil' {m0 m m' : Mem}
    (kept : GlobalsKept 0 m0 m) (hfr : FramePreserved m m' (writes [])) :
    GlobalsKept 0 m0 m' := by
  intro b blk hb hne hk
  have hbM := kept b blk hb hne hk
  exact (hfr.1 b (by rw [hbM]; exact Option.isSome_some) (by simp [writes])).trans hbM

theorem globalsKept_of_writes_single' {m0 m m' : Mem} {p : Val}
    (kept : GlobalsKept 0 m0 m) (hdisj : DisjointFrom p (LibGlobals 0 m0))
    (hfr : FramePreserved m m' (writes [p])) : GlobalsKept 0 m0 m' := by
  intro b blk hb hne hk
  have hbM := kept b blk hb hne hk
  have hnotW : ¬ writes [p] b := by
    intro hw
    simp only [writes, List.mem_cons, List.not_mem_nil, or_false] at hw
    obtain ⟨q, rfl, hpb⟩ := hw
    exact hdisj b hpb ⟨blk, hb, hne, hk⟩
  exact (hfr.1 b (by rw [hbM]; exact Option.isSome_some) hnotW).trans hbM

theorem of_frameHalf_disjoint_slices_cb {m : Mem} {allowed : BlockSet} {b : BlockId} {q : Frac} {blk : Block}
    (hb : m.blocks b = some blk)
    (hq : q = Frac.half ∨ allowed b)
    (xs : List (Nat × Nat))
    (hpd : Nghttp2.Proof.PCM.rangesPairwiseDisjoint xs)
    (hbounds : ∀ p ∈ xs, p.1 + p.2 ≤ blk.size) :
    PCMSt m (BlockInfo b (BlockMeta.ofBlock blk) ∗ Nghttp2.Proof.PCM.slicesProp b q blk xs)
      (ContractBridge.frameHalfPCM m allowed) :=
  Nghttp2.Proof.PCM.of_frameHalf_disjoint_slices hb hq xs hpd hbounds

/-! ## `nghttp2_http_on_remote_end_stream` -/

@[irreducible] private def remoteEndStreamPost (tags : TypeEnv)
    (g : BlockId × Nat × BitVec 32 × BitVec 64 × BitVec 64) (rv : Val) : PProp :=
  let (sb, so, hflg, cl, rcl) := g
  ⌜rv = .int .i32 (-1#32) ∨ rv = .int .i32 0#32⌝ ∗
  PointsTo tags sb (so + 112) q16 u32Td (.int .u32 hflg) ∗
  PointsTo tags sb (so + 16) q16 i64Td (.int .i64 cl) ∗
  PointsTo tags sb (so + 24) q16 i64Td (.int .i64 rcl)

private def remoteEndStreamSpec (tags : TypeEnv) : PCMFnSpec where
  paramTys := [.ptr streamTy]
  retTy := .int .i32
  ghost := BlockId × Nat × BitVec 32 × BitVec 64 × BitVec 64
  pre := fun g args =>
    let (sb, so, hflg, cl, rcl) := g
    ⌜args = [.ptr sb (Int64.ofInt (so : Int))] ∧ so + 116 < ptrDiffLimit⌝ ∗
    PointsTo tags sb (so + 112) q16 u32Td (.int .u32 hflg) ∗
    PointsTo tags sb (so + 16) q16 i64Td (.int .i64 cl) ∗
    PointsTo tags sb (so + 24) q16 i64Td (.int .i64 rcl)
  post := fun g _ rv => remoteEndStreamPost tags g rv

private theorem remote_end_stream_body {n : Nat} :
    PCMBodyValid linked strict emptyExt n "nghttp2_http_on_remote_end_stream"
      httpTU_fn_nghttp2_http_on_remote_end_stream (remoteEndStreamSpec linked.tags) := by
  pcm_enter
  rcases _g with ⟨sb, so, hflg, cl, rcl⟩
  dsimp only [remoteEndStreamSpec] at _hSt
  obtain ⟨⟨hargs, hlim⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt; have _hSt := hSt0
  injection hargs with ha0 _; subst ha0
  have hflHF : fieldLayout? linked.tags (.structTy "nghttp2_stream") "http_flags" = some (112, u32Td) :=
    stream_field_http_flags
  have hflCL : fieldLayout? linked.tags (.structTy "nghttp2_stream") "content_length" = some (16, i64Td) :=
    stream_field_content_length
  have hflRCL : fieldLayout? linked.tags (.structTy "nghttp2_stream") "recv_content_length" = some (24, i64Td) :=
    stream_field_recv_content_length
  pcm_steps
  all_goals (
    unfold remoteEndStreamPost
    refine psep_pure_intro_left ?_ (Entails.refl _)
    first | (left; rfl) | (right; rfl))

theorem http_on_remote_end_stream_call {m0 m : Mem} {os : OSState} {p : Val}
    (kept : GlobalsKept 0 m0 m)
    (hty : ∀ ty a, (ty, a) ∈ [.ptr streamTy].zip [p] → ValHasCTy ty a)
    (hr0 : Readable m p 0)
    (hHF : FieldInit linked.tags m p "nghttp2_stream" "http_flags")
    (hCL : FieldInit linked.tags m p "nghttp2_stream" "content_length")
    (hRCL : FieldInit linked.tags m p "nghttp2_stream" "recv_content_length") :
    ∃ s, callState linked versionEnv m os "nghttp2_http_on_remote_end_stream" [p] = some s ∧
      Safe linked strict Libc.ExtStep s ∧ TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy (.int .i32) rv ∧ (rv = .int .i32 (-1#32) ∨ rv = .int .i32 0#32) ∧
        FramePreserved m m' (fun _ => False) ∧ GlobalsKept 0 m0 m' := by
  obtain ⟨sb, soff, sblk, rfl, hsb, h0, hle⟩ := readable0_bounds hr0
  have hcast := int64_ofInt_toNat_self h0
  obtain ⟨vHF, h1, hhi1, hrHF, hPT1, hLB1⟩ :=
    readField_liveBounded stream_field_http_flags (by decide) (by decide)
      (rfl : scalarKind? u32Td = some (.int .u32)) hsb h0 hle hHF
  obtain ⟨vCL, h2, _, hrCL, hPT2, hLB2⟩ :=
    readField_liveBounded stream_field_content_length (by decide) (by decide)
      (rfl : scalarKind? i64Td = some (.int .i64)) hsb h0 hle hCL
  obtain ⟨vRCL, h3, _, hrRCL, hPT3, hLB3⟩ :=
    readField_liveBounded stream_field_recv_content_length (by decide) (by decide)
      (rfl : scalarKind? i64Td = some (.int .i64)) hsb h0 hle hRCL
  obtain ⟨hflg, rfl⟩ := readVal_int_shape (rfl : scalarKind? u32Td = some (.int .u32)) hrHF
  obtain ⟨cl, rfl⟩ := readVal_int_shape (rfl : scalarKind? i64Td = some (.int .i64)) hrCL
  obtain ⟨rcl, rfl⟩ := readVal_int_shape (rfl : scalarKind? i64Td = some (.int .i64)) hrRCL
  have hlim116 : soff.toInt.toNat + 116 < ptrDiffLimit := by
    have hsz4 : sizeofTy linked.tags u32Td = 4 := by simp [sizeofTy, u32Td, IntKind.bytes, IntKind.bits]
    rw [hsz4] at hhi1; exact Nat.lt_of_le_of_lt hhi1 sblk.sizeLt
  obtain ⟨h23, hPT23, hLB23⟩ := liveBounded_sep (by decide) (by decide) ⟨h2, hPT2, hLB2⟩ ⟨h3, hPT3, hLB3⟩
  obtain ⟨h123, hPT123, hLB123⟩ := liveBounded_sep (by decide) (by decide) ⟨h1, hPT1, hLB1⟩ ⟨h23, hPT23, hLB23⟩
  have hSt0 := liveBounded_to_frameHalf (allowed := writes []) (by decide) (by decide) hPT123 hLB123
  have hco := coerceCallArgs_of_typed (m := m) (tys := [.ptr streamTy]) (by decide) rfl hty
  rw [← hcast] at hco ⊢
  obtain ⟨s, hs, hsafe, hterm, hres⟩ :=
    bridge_call_nonvoid (prog := linked) (cfg := strict) (extSyms := [])
      (fn := httpTU_fn_nghttp2_http_on_remote_end_stream) (S := remoteEndStreamSpec linked.tags)
      (args := [.ptr sb (Int64.ofInt (soff.toInt.toNat : Int))])
      (g := (sb, soff.toInt.toNat, hflg, cl, rcl)) (allowed := writes []) (fun _ => false)
      linked_fns_remote_end linked_proto_remote_end hco rfl emptyExt_oob (emptyExt_newBlocksOk _)
      (by decide) (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun n => PCMBodyValid.to_fnValid linked_fns_remote_end ⟨rfl, rfl, rfl⟩
        (fun i => remote_end_stream_body (n := i)) n)
      (hSt0.intro_pure_left ⟨rfl, hlim116⟩) trivial
      (Post := fun rv _ _ => ValHasCTy (.int .i32) rv ∧ (rv = .int .i32 (-1#32) ∨ rv = .int .i32 0#32))
      (fun rv _ _ hSt' _ => by
        dsimp only [remoteEndStreamSpec] at hSt'
        unfold remoteEndStreamPost at hSt'
        obtain ⟨hrv, _⟩ := hSt'.elim_pure_left
        rcases hrv with rfl | rfl
        · exact ⟨by pcm_cast, ⟨_, rfl⟩, Or.inl rfl⟩
        · exact ⟨by pcm_cast, ⟨_, rfl⟩, Or.inr rfl⟩)
  exact ⟨s, hs, hsafe, hterm, fun rv m' os' hstar =>
    let ⟨_, ⟨hvt, hpost⟩, hfr⟩ := hres rv m' os' hstar
    ⟨hvt, hpost, HelperCore.framePreserved_false_of_writes_nil hfr, globalsKept_of_writes_nil' kept hfr⟩⟩

theorem http_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ httpTUContracts)
    (m : Mem) (kept : GlobalsKept os0.errnoBlk m0 m) (os : OSState) (args : List Val)
    (hlen : args.length = c.paramTys.length)
    (hty : ∀ ty a, (ty, a) ∈ c.paramTys.zip args → ValHasCTy ty a)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    ∃ s, callState prog env m os c.fnName args = some s ∧
      Safe prog strict Libc.ExtStep s ∧
      TerminatesSafely prog strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step prog strict Libc.ExtStep) s (.returned rv m' os') →
        (c.fnName = "nghttp2_version" → rv = .null ∨ ∃ b ty,
          (prog.fnStatics c.fnName ++ prog.globalEnv).lookup "version" = some (b, ty) ∧ rv = .ptr b 0) ∧
        ValHasCTy c.retTy rv ∧
        c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' () ∧
        FramePreserved m m' (c.modSet prog.tags (LibGlobals os0.errnoBlk m0) () m args) ∧
        GlobalsKept os0.errnoBlk m0 m' := by
  obtain ⟨rfl, rfl, rfl⟩ := init_linked hi
  simp only [httpTUContracts, List.mem_singleton] at hc
  subst c
  dsimp only [nghttp2_http_on_remote_end_stream_contract] at hlen hty hpre ⊢
  rcases args with _ | ⟨p, _ | _⟩ <;> try cases hlen
  obtain ⟨hr0, hHF, hCL, hRCL⟩ := hpre
  obtain ⟨s, hs, hsafe, hterm, hres⟩ := http_on_remote_end_stream_call kept hty hr0 hHF hCL hRCL
  refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
  obtain ⟨hvt, hpost, hfr, hgk⟩ := hres rv m' os' hstar
  rcases hpost with rfl | rfl
  · exact ⟨fun h => absurd h (by decide), hvt, Or.inl rfl, hfr, hgk⟩
  · exact ⟨fun h => absurd h (by decide), hvt, Or.inr rfl, hfr, hgk⟩

end Nghttp2.Proof.HttpCore
