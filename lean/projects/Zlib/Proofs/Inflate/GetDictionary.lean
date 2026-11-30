import Zlib.Code.Inflate

/-!
# `inflate.c`: `inflateGetDictionary` (`Zlib.Proofs.Inflate.GetDictionary`)
-/

namespace Zlib.InflateSafety

open C99 C99.Sem C99.Logic C99.Proof Zlib.Code.Inflate

section
variable {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {G : PMem}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- `inflateGetDictionary`: after the stream check, two `memcpy` calls whose source is the
sliding window — an owned heap block whose address is the member `state->window` — and
whose destination is the caller's buffer; then a store through `dictLength`. The paths
through the copy are joined before the store. -/
#[proved]
theorem inflateGetDictionary_body (hL : Linked prog)
    (hmem : LibcMem prog cfg ext G (.ptr .void) (.ptr (.const_ .void)) size_t) (n : Nat)
    (hΓ : TableValid prog cfg ext G (Γ prog.tags) n) :
    BodyValid prog cfg ext G n "inflateGetDictionary" inflateTU_fn_inflateGetDictionary
      (inflateGetDictionarySpec prog.tags) := by
  have hzs := hL.z_stream
  have his := hL.inflate_state
  have hproto := hL.check_proto
  have henum := hL.fn_enum "inflateStateCheck" (by simp)
  have hunbound := hL.fn_unbound "inflateGetDictionary" "inflateStateCheck" (by simp)
  have hproto3 := hL.memcpy_proto
  have henum3 := hL.fn_enum "memcpy" (by simp)
  have hunbound3 := hL.fn_unbound "inflateGetDictionary" "memcpy" (by simp)
  c_intro
  obtain ⟨⟨b, sb, kd, vals, svals⟩, wb, W, db, dkd, dsz, lb, lkd, lv⟩ := g
  obtain ⟨dv, lpv, wv, wh, wn, rfl, ⟨hst, ⟨za, hza⟩, ⟨zf, hzf⟩, ⟨sp, hsp⟩, ⟨md, hmd⟩⟩, hwv, hwh, hwn,
    hwin, hroom, hheap⟩ := hpre
  dsimp only [dictHeap] at hst hza hzf hsp hmd hwv hwh hwn hwin hroom hheap
  -- each optional pointer is null or points to its object
  have hwc : wv = .null ∨ wv = .ptr wb 0 := sepList_fact hheap (i := 2) rfl (fun _ hh => hh.cases)
  have hdc : dv = .null ∨ dv = .ptr db 0 := sepList_fact hheap (i := 3) rfl (fun _ hh => hh.cases)
  have hlc : lpv = .null ∨ lpv = .ptr lb 0 := sepList_fact hheap (i := 4) rfl (fun _ hh => hh.cases)
  refine body_enter
    (atoms0 := [sobj prog.tags kd b zstreamL vals, sobj prog.tags .heap sb inflateStateL svals,
      orNull wv (.ptr wb 0) (buf .heap wb W), orNull dv (.ptr db 0) (buf dkd db dsz),
      orNull lpv (.ptr lb 0) (slot prog.tags lkd lb uInt lv)])
    rfl rfl ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, trivial⟩ hco hH hheap ?_
  intro m1 hS
  inflate_check
  rcases hres with rfl | ⟨rfl, _⟩
  · c_steps
    exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, _, _, _, _, rfl, hwv, hl⟩)
  · c_to_if
    -- the copy leaves the heap as it is
    c_join (fun (_ : Unit) => _) ()
    · -- `if (dictLength != Z_NULL) *dictLength = state->whave;`
      rcases hlc with rfl | rfl
      · c_steps
        exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, _, _, _, _, rfl, hwv, hl⟩)
      · replace hS := hS.imp_at (i := 8) rfl (fun _ hh => orNull.elim_ptr (by simp) hh)
        c_norm_atoms
        c_steps
        replace hS := hS.imp_at (i := 4) rfl (fun _ hh => orNull.intro (p := .ptr lb 0) hh)
        c_norm_atoms
        exact body_exit hk hS (fun _ hl => ⟨⟨_, rfl⟩, _, _, _, _, rfl, hwv, hl⟩)
    · rcases hdc with rfl | rfl
      · -- no buffer: nothing is copied
        c_run
        all_goals c_joined ()
      · c_steps
        · -- `whave` is not zero: by the invariant there is a window that holds `whave` bytes
          obtain ⟨hwnz, hnh, hhW⟩ := hwin (by assumption)
          have hds := hroom (by simp)
          rcases hwc with rfl | rfl
          · exact absurd rfl hwnz
          replace hS := hS.imp_at (i := 6) rfl (fun _ hh => orNull.elim_ptr (by simp) hh)
          c_norm_atoms
          replace hS := hS.imp_at (i := 7) rfl (fun _ hh => orNull.elim_ptr (by simp) hh)
          c_norm_atoms
          c_fn_name []
          c_steps
          -- `zmemcpy(dictionary, state->window + state->wnext, state->whave - state->wnext)`
          c_memcpy (hmem.memcpy n) [7, 6]
            (⟨dkd, db, dsz, 0, wb, wn.toNat, wh.toNat - wn.toNat, some (.heap, W)⟩ : MemcpyG)
          c_steps
          c_fn_name []
          c_steps
          -- `zmemcpy(dictionary + state->whave - state->wnext, state->window, state->wnext)`
          c_memcpy (hmem.memcpy n) [0, 1]
            (⟨dkd, db, dsz, wh.toNat - wn.toNat, wb, 0, wn.toNat, some (.heap, W)⟩ : MemcpyG)
          replace hS := hS.imp_at (i := 0) rfl (fun _ hh => orNull.intro (p := .ptr db 0) hh)
          c_norm_atoms
          replace hS := hS.imp_at (i := 1) rfl (fun _ hh => orNull.intro (p := .ptr wb 0) hh)
          c_norm_atoms
          c_steps
          c_joined ()
        · c_steps
          c_joined ()

end

end Zlib.InflateSafety
