import Zlib.Proof.Gzread.Dc.Iter
import Zlib.Proof.Gzread.StrmLayout
import Zlib.Proof.Gzread.Look.Init2Pre

/-! # `gz_decomp` (c): the `inflate` precondition at the call (`Zlib.Proof.GzreadDcInfPre`) -/

namespace Zlib.Proof.GzreadDc
open C99 Machine C99.Sem C99.Proof VCGen Zlib.Spec Zlib.Gzread Zlib.Proof Zlib.Proof.GzlibCore
  Zlib.Proof.Gzread
set_option maxRecDepth 200000

theorem gzd_ofNat_toInt {n : Nat} (hn : n < 2 ^ 63) : (Int64.ofNat n).toInt = (n : Int) := by
  have h1 : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  change (BitVec.ofNat 64 n).toInt = (n : Int)
  rw [BitVec.toInt_eq_toNat_cond, h1, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]

/-- Ownership facts of a read witness with buffers. -/
theorem gzd_owned_nodup {gw : GzWitness} {inBid outBid : BlockId} {iw : InflateWitness}
    (hnd : gw.ownedList.Nodup) (hin : gw.in? = some inBid) (hout : gw.out? = some outBid)
    (hstr : gw.stream? = some (.inl iw)) :
    gw.gzBid ∉ iw.ownedList ∧ inBid ∉ iw.ownedList ∧ inBid ≠ gw.gzBid := by
  unfold GzWitness.ownedList at hnd
  rw [hin, hout, hstr] at hnd
  simp only [GzWitness.streamOwnedList, Option.toList_some] at hnd
  have h1 := (List.nodup_cons.mp hnd).1
  have h2 : (gw.pathBid :: gw.msg?.toList ++ [inBid] ++ [outBid] ++ iw.ownedList).Nodup := (List.nodup_cons.mp hnd).2
  have h3 := List.nodup_append.mp h2
  refine ⟨fun h => h1 (by simp [h]), fun h => h3.2.2 inBid (by simp) inBid h rfl, fun he => h1 (by rw [← he]; simp)⟩


/-- `InflatePre` for `inflate(strm, Z_NO_FLUSH)` in `gz_decomp`, from the step precondition, buffers
allocated (`size > 0`), `avail_in > 0`, and the output block facts of the loop invariant. -/
theorem gzd_inflatePre {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState} (h : InitLibzAllProps prog gEnv m0 os0)
    {m : Mem} {os : OSState} {gw : GzWitness} (hstep : GzReadStepPre prog gEnv m0 os0 m os gw)
    {sz : Nat} (hsz : readNatField? prog.tags m (.ptr gw.gzBid 0) "gz_state" "size" = some sz) (hpos : 0 < sz)
    {a : Nat} (hav : readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_in" = some a) (ha : 0 < a)
    {ob : BlockId} {o : Int64} {ao : Nat}
    (hno : readField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "next_out" = some (.ptr ob o))
    (hao : readNatField? prog.tags m (.ptr gw.gzBid 136) "z_stream_s" "avail_out" = some ao) (hao0 : 0 < ao)
    (hwr : Writable m (.ptr ob o) ao)
    (hdj : ¬ (ob = gw.gzBid ∨ ob = gw.pathBid ∨ gw.msg? = some ob ∨ ob = os.errnoBlk ∨
      os.strerrorBlk = some ob ∨ gw.in? = some ob ∨ ob ∈ GzWitness.streamOwnedList gw.stream?)) :
    InflatePre prog gEnv m0 os0 m os [.ptr gw.gzBid 136, .int .i32 (BitVec.ofInt 32 0)] := by
  obtain ⟨hlib, hinv, hmode, hfresh, _, _⟩ := hstep
  rcases hinv with ⟨hnd, hgzb, ⟨_, _, _, hpath_f⟩, _, mode, _, size, want, _, _, _, _, _, _, _, _, _,
    r1, _, r3, r4, _, _, _, _, _, _, _, _, _, _, _, c3, c4, c5, _, _, _, _, _, _, _, _, c14, _⟩
  rw [hmode] at r1; cases r1
  rw [hsz] at r3; cases r3
  obtain ⟨_, inBid, outBid, iw, inBlk, outBlk, hin, hout, hstr, hinb, _, _, hinsz, _, _, _, _, _, _, _, _, hiw,
    hacc, hhead, _, hnext, _⟩ := c14 ⟨hpos, rfl⟩
  obtain ⟨ngz, nin, ningz⟩ := gzd_owned_nodup hnd hin hout hstr
  have hgzown : gw.gzBid ∈ gw.ownedList := by simp [GzWitness.ownedList]
  obtain ⟨hgz0, hgzE⟩ := hfresh gw.gzBid hgzown
  obtain ⟨nextIn, availIn, hni, hai, hcase⟩ := hnext
  rw [hav] at hai; cases hai
  have hwant : want < 2 ^ 31 := c4
  rcases hcase with ⟨h0, _⟩ | ⟨oi, rfl, hoi, hbytes⟩
  · omega
  have hsw : sz ≤ want := by rcases c5 with h0 | h0 <;> omega
  have hoiT := gzd_ofNat_toInt (n := oi) (by omega)
  have hstrm := gzL_structAt_typedCell_zStream (gzStrm_structAt h (gzState_to_structAt_empty h hgzb hpath_f))
  refine ⟨hlib, .ptr gw.gzBid 136, 0, rfl, Or.inr ⟨gw.gzBid, 136, iw, _, .ptr ob o, a, ao, rfl, hstrm, hiw,
    hacc.1, hacc.2.1, ngz, fun b hb => hfresh b ?_, hgz0, hgzE, hni, hav, hno, hao, Or.inr ⟨?_, ?_⟩,
    Or.inr ⟨hwr, ?_⟩, Or.inr (Or.inr ?_), fun _ h0 => absurd h0 (by omega),
    ⟨fun hd hh => by rw [hhead] at hh; cases hh; exact Or.inl rfl, hiw.headLastZero⟩⟩⟩
  · simp [GzWitness.ownedList, hstr, GzWitness.streamOwnedList, hb]
  · refine ⟨inBid, Int64.ofNat oi, inBlk, rfl, hinb, ?_, fun i hi => ?_⟩
    · simp only [Mem.inBounds, hoiT, Int.toNat_natCast]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, by omega⟩
    · rw [hoiT, Int.toNat_natCast]
      obtain ⟨u, hu⟩ := hbytes i hi
      exact ⟨u, hu⟩
  · intro b hb hb'
    simp only [PtrBlock, Option.some.injEq] at hb
    subst hb
    rcases hb' with hb' | hb'
    · exact nin hb'
    · exact ningz hb'
  · intro b hb hb'
    simp only [PtrBlock, Option.some.injEq] at hb
    subst hb
    rcases hb' with hb' | hb'
    · exact hdj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hstr]; exact hb')))))))
    · exact hdj (Or.inl hb')
  · intro he
    simp only [PtrBlock, Option.some.injEq] at he
    exact hdj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hin, he])))))))

end Zlib.Proof.GzreadDc
