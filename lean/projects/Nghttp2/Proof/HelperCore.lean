import Nghttp2.Proof.Init
import Nghttp2.Proof.LinkageKeys
import SepLogic.PCM.ContractBridge

/-!
# Verified Safety & Termination Proofs for Core `lib/nghttp2_helper.c`
(`Nghttp2.Proof.HelperCore`)

Proves 7 exported APIs on the real linked program (`Nghttp2.Proof.linked`) using
`SepLogic.PCM.ContractBridge`:
- `lib/nghttp2_helper.c` (7):
  1. `nghttp2_should_send_window_update`
  2. `nghttp2_strerror`
  3. `nghttp2_http2_strerror`
  4. `nghttp2_put_uint16be` (plus reusable `PCMFnValid` spec)
  5. `nghttp2_put_uint32be` (plus reusable `PCMFnValid` spec)
  6. `nghttp2_get_uint16` (plus reusable `PCMFnValid` spec)
  7. `nghttp2_get_uint32` (plus reusable `PCMFnValid` spec)
-/

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace Nghttp2.Proof.HelperCore

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM SepLogic.PCM.ContractBridge
open SepLogic.PCM.LoopFreeTerm Nghttp2.Spec Nghttp2.Proof
open Nghttp2.Lib.Helper Nghttp2.Lib.Http Nghttp2.Lib.HdHuffman Nghttp2.Lib.Alpn

private abbrev u8Td : CTy := .typedef "uint8_t" (.typedef "__uint8_t" (.int .u8))
private abbrev u16Td : CTy := .typedef "uint16_t" (.typedef "__uint16_t" (.int .u16))
private abbrev u32Td : CTy := .typedef "uint32_t" (.typedef "__uint32_t" (.int .u32))
private abbrev i32Td : CTy := .typedef "int32_t" (.typedef "__int32_t" (.int .i32))
private abbrev i64Td : CTy := .typedef "int64_t" (.typedef "__int64_t" (.int .i64))
private abbrev sizeTd : CTy := .typedef "size_t" (.int .u64)

/-! ## 0. O(1) Batched Multi-TU Lookup & PCM Helpers -/

theorem lookup_flatMap_none {α : Type} (f : TU → List (String × α)) (tus : List TU) (k : String)
    (h : tus.all (fun tu => ((f tu).map Prod.fst).all (· != k)) = true) :
    (tus.flatMap f).lookup k = none := by
  induction tus with
  | nil => rfl
  | cons tu rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.flatMap_cons, lookup_append_none (lookup_none_of_keys rfl h.1)]
    exact ih h.2

theorem all_ne_of_batch {xs batch : List String} {k : String}
    (hbatch : xs.all (fun s => batch.all (· != s)) = true)
    (hmem : batch.any (· == k) = true) :
    xs.all (· != k) = true := by
  rw [List.any_eq_true] at hmem
  obtain ⟨k', hk'Mem, hk'Eq⟩ := hmem
  have hkEq : k' = k := beq_iff_eq.mp hk'Eq
  subst hkEq
  rw [List.all_eq_true] at hbatch ⊢
  intro s hs
  have h1 := List.all_eq_true.mp (hbatch s hs) k' hk'Mem
  simp only [bne_iff_ne, ne_eq] at h1 ⊢
  exact Ne.symm h1

theorem tus_none_of_batch {α : Type} {f : TU → List (String × α)} {tus : List TU}
    {batch : List String} {k : String}
    (hbatch : tus.all (fun tu => ((f tu).map Prod.fst).all (fun s => batch.all (· != s))) = true)
    (hmem : batch.any (· == k) = true) :
    tus.all (fun tu => ((f tu).map Prod.fst).all (· != k)) = true := by
  rw [List.all_eq_true] at hbatch ⊢
  intro tu htu
  exact all_ne_of_batch (hbatch tu htu) hmem

theorem linked_fns_of_split {xs rest : List TU} {x : TU} {k : String} {fn : FnDef}
    (hsplit : Linkage.files = xs ++ x :: rest)
    (hnone : xs.all (fun tu => ((tuFnDefs tu).map Prod.fst).all (· != k)) = true)
    (hsome : (tuFnDefs x).lookup k = some fn) :
    linked.fns k = some fn := by
  change Linkage.prog.fns k = some fn
  rw [← Linkage.prog_checked, progOfTUs_fns_eq, Linkage.files_checked, hsplit, List.flatMap_append, List.flatMap_cons]
  rw [lookup_append_none (lookup_flatMap_none tuFnDefs xs k hnone)]
  exact lookup_append_some hsome

theorem linked_protos_of_split {xs rest : List TU} {x : TU} {k : String} {sig : FnSig}
    (hsplit : Linkage.files = xs ++ x :: rest)
    (hnone : xs.all (fun tu => ((tuProtos tu).map Prod.fst).all (· != k)) = true)
    (hsome : (tuProtos x).lookup k = some sig) :
    linked.fnProtos k = some sig := by
  change Linkage.prog.fnProtos k = some sig
  rw [← Linkage.prog_checked, progOfTUs_fnProtos_eq, Linkage.files_checked, hsplit, List.flatMap_append, List.flatMap_cons, List.append_assoc]
  rw [lookup_append_none (lookup_flatMap_none tuProtos xs k hnone)]
  exact lookup_append_some (lookup_append_some hsome)

theorem linked_fns_none_all {k : String}
    (hnone : Linkage.files.all (fun tu => ((tuFnDefs tu).map Prod.fst).all (· != k)) = true) :
    linked.fns k = none := by
  change Linkage.prog.fns k = none
  rw [← Linkage.prog_checked, progOfTUs_fns_eq, Linkage.files_checked]
  exact lookup_flatMap_none tuFnDefs Linkage.files k hnone

abbrev prefixBeforeHdHuff : List TU := Linkage.files.take 13

abbrev prefixBeforeFrame : List TU := Linkage.files.take 15

abbrev prefixBeforeSession : List TU := Linkage.files.take 18

abbrev prefixBeforeAlpn : List TU := Linkage.files.take 20

abbrev linkedAlpnTU := Linkage.unit 20 alpnTU
abbrev linkedHelperTU := Linkage.unit 21 helperTU
abbrev linkedHttpTU := Linkage.unit 22 httpTU

abbrev prefixBeforeHelper : List TU := prefixBeforeAlpn ++ [linkedAlpnTU]
abbrev prefixBeforeHttp : List TU := prefixBeforeHelper ++ [linkedHelperTU]

private abbrev helperFnBatch : List String := [
  "select_alpn", "nghttp2_select_alpn", "nghttp2_select_next_protocol",
  "nghttp2_should_send_window_update", "nghttp2_strerror", "nghttp2_http2_strerror",
  "__bswap_16", "#21#__bswap_32", "nghttp2_put_uint16be", "nghttp2_put_uint32be",
  "nghttp2_get_uint16", "nghttp2_get_uint32", "nghttp2_cpymem"]

private abbrev headerFnBatch : List String := [
  "nghttp2_downcase", "nghttp2_check_header_name", "nghttp2_check_nonempty_header_name",
  "nghttp2_check_header_value", "nghttp2_check_header_value_rfc9113",
  "nghttp2_check_method", "nghttp2_check_path", "nghttp2_check_authority",
  "nghttp2_http_on_remote_end_stream", "nghttp2_http_on_trailer_headers"]

private abbrev libcFnBatch : List String := ["memcpy", "memset", "memcmp", "free", "calloc"]

private abbrev wave2FnBatch := helperFnBatch ++ headerFnBatch ++ libcFnBatch

private abbrev helperProtoBatch : List String := [
  "nghttp2_strerror", "nghttp2_http2_strerror", "__bswap_16", "#21#__bswap_32",
  "nghttp2_check_header_name", "nghttp2_check_nonempty_header_name",
  "nghttp2_check_header_value", "nghttp2_check_header_value_rfc9113",
  "nghttp2_check_method", "nghttp2_check_path", "nghttp2_check_authority"
]

private abbrev alpnProtoBatch : List String := [
  "select_alpn", "nghttp2_select_alpn", "nghttp2_select_next_protocol"
]

private abbrev sessionProtoBatch : List String := [
  "nghttp2_should_send_window_update",
  "nghttp2_http_on_remote_end_stream", "nghttp2_http_on_trailer_headers"
]

private abbrev frameProtoBatch : List String := [
  "memcmp", "nghttp2_put_uint16be", "nghttp2_put_uint32be",
  "nghttp2_get_uint16", "nghttp2_get_uint32", "nghttp2_downcase"
]

private abbrev hdHuffProtoBatch : List String := ["__bswap_32", "memcpy"]

private abbrev alpnHelperProtoBatch : List String := alpnProtoBatch ++ helperProtoBatch

private def namesAbsent (rows : List (List String)) (batch : List String) :=
  rows.all fun keys => keys.all fun s => batch.all (· != s)

private theorem namesAbsent_append {rows a b}
    (ha : namesAbsent rows a = true) (hb : namesAbsent rows b = true) :
    namesAbsent rows (a ++ b) = true := by
  simp only [namesAbsent, List.all_eq_true] at ha hb ⊢
  intro keys hkeys s hs q hq
  rcases List.mem_append.mp hq with h | h
  · exact ha keys hkeys s hs q h
  · exact hb keys hkeys s hs q h

private theorem helpers_before_alpn : namesAbsent (Linkage.functionKeys.take 20) helperFnBatch = true := by decide
private theorem headers_before_alpn : namesAbsent (Linkage.functionKeys.take 20) headerFnBatch = true := by decide
private theorem libc_before_alpn : namesAbsent (Linkage.functionKeys.take 20) libcFnBatch = true := by decide

private theorem batch_fns_before_alpn :
    prefixBeforeAlpn.all (fun tu => ((tuFnDefs tu).map Prod.fst).all (fun s => wave2FnBatch.all (· != s))) = true :=
  Linkage.checkSlice Linkage.functionKeys_eq 0 20
    (fun keys => keys.all (fun s => wave2FnBatch.all (· != s)))
    (namesAbsent_append (namesAbsent_append helpers_before_alpn headers_before_alpn) libc_before_alpn)

private theorem batch_fns_helper_http_libc :
    ([linkedAlpnTU, linkedHelperTU, linkedHttpTU] : List TU).all
      (fun tu => ((tuFnDefs tu).map Prod.fst).all (fun s => libcFnBatch.all (· != s))) = true := by
  exact Linkage.checkSlice Linkage.functionKeys_eq 20 3
    (fun keys => keys.all (fun s => libcFnBatch.all (· != s))) (by decide)

private theorem batch_protos_before_alpn :
    prefixBeforeAlpn.all (fun tu => ((tuProtos tu).map Prod.fst).all (fun s => alpnHelperProtoBatch.all (· != s))) = true := by
  exact Linkage.checkSlice Linkage.prototypeKeys_eq 0 20
    (fun keys => keys.all (fun s => alpnHelperProtoBatch.all (· != s))) (by decide)

private theorem batch_protos_alpn_not_helper :
    ((tuProtos linkedAlpnTU).map Prod.fst).all (fun s => helperProtoBatch.all (· != s)) = true := by
  have h := Linkage.checkSlice Linkage.prototypeKeys_eq 20 1
    (fun keys => keys.all (fun s => helperProtoBatch.all (· != s))) (by decide)
  change (((tuProtos linkedAlpnTU).map Prod.fst).all (fun s => helperProtoBatch.all (· != s)) && true) = true at h
  simpa only [Bool.and_true] using h

private theorem batch_protos_before_session :
    prefixBeforeSession.all (fun tu => ((tuProtos tu).map Prod.fst).all (fun s => sessionProtoBatch.all (· != s))) = true := by
  exact Linkage.checkSlice Linkage.prototypeKeys_eq 0 18
    (fun keys => keys.all (fun s => sessionProtoBatch.all (· != s))) (by decide)

private theorem batch_protos_before_frame :
    prefixBeforeFrame.all (fun tu => ((tuProtos tu).map Prod.fst).all (fun s => frameProtoBatch.all (· != s))) = true := by
  exact Linkage.checkSlice Linkage.prototypeKeys_eq 0 15
    (fun keys => keys.all (fun s => frameProtoBatch.all (· != s))) (by decide)

private theorem batch_protos_before_hdHuff :
    prefixBeforeHdHuff.all (fun tu => ((tuProtos tu).map Prod.fst).all (fun s => hdHuffProtoBatch.all (· != s))) = true := by
  exact Linkage.checkSlice Linkage.prototypeKeys_eq 0 13
    (fun keys => keys.all (fun s => hdHuffProtoBatch.all (· != s))) (by decide)

theorem linked_fns_alpn {k : String} {fn : FnDef}
    (hmem : wave2FnBatch.any (· == k) = true)
    (hsome : (tuFnDefs linkedAlpnTU).lookup k = some fn) :
    linked.fns k = some fn :=
  linked_fns_of_split (xs := prefixBeforeAlpn) (x := linkedAlpnTU) (rest := [linkedHelperTU, linkedHttpTU]) rfl
    (tus_none_of_batch batch_fns_before_alpn hmem) hsome

theorem linked_fns_helper {k : String} {fn : FnDef}
    (hmem : wave2FnBatch.any (· == k) = true)
    (hnotAlpn : ((tuFnDefs linkedAlpnTU).map Prod.fst).all (· != k) = true)
    (hsome : (tuFnDefs linkedHelperTU).lookup k = some fn) :
    linked.fns k = some fn := by
  refine linked_fns_of_split (xs := prefixBeforeHelper) (x := linkedHelperTU) (rest := [linkedHttpTU]) rfl ?_ hsome
  rw [prefixBeforeHelper, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨tus_none_of_batch batch_fns_before_alpn hmem, hnotAlpn⟩

theorem linked_fns_http {k : String} {fn : FnDef}
    (hmem : wave2FnBatch.any (· == k) = true)
    (hnotAH : ([linkedAlpnTU, linkedHelperTU] : List TU).all (fun tu => ((tuFnDefs tu).map Prod.fst).all (· != k)) = true)
    (hsome : (tuFnDefs linkedHttpTU).lookup k = some fn) :
    linked.fns k = some fn := by
  refine linked_fns_of_split (xs := prefixBeforeHttp) (x := linkedHttpTU) (rest := []) rfl ?_ hsome
  have h1 : prefixBeforeHttp = prefixBeforeAlpn ++ [linkedAlpnTU, linkedHelperTU] := rfl
  rw [h1, List.all_append, Bool.and_eq_true]
  exact ⟨tus_none_of_batch batch_fns_before_alpn hmem, hnotAH⟩

theorem linked_fns_none_libc {k : String}
    (hmem : libcFnBatch.any (· == k) = true)
    (hmem2 : wave2FnBatch.any (· == k) = true) :
    linked.fns k = none := by
  refine linked_fns_none_all ?_
  have h1 : Linkage.files = prefixBeforeAlpn ++ [linkedAlpnTU, linkedHelperTU, linkedHttpTU] := rfl
  rw [h1, List.all_append, Bool.and_eq_true]
  exact ⟨tus_none_of_batch batch_fns_before_alpn hmem2, tus_none_of_batch batch_fns_helper_http_libc hmem⟩

theorem linked_protos_helper {k : String} {sig : FnSig}
    (hmem : helperProtoBatch.any (· == k) = true)
    (hsome : (tuProtos linkedHelperTU).lookup k = some sig) :
    linked.fnProtos k = some sig := by
  refine linked_protos_of_split (xs := prefixBeforeHelper) (x := linkedHelperTU) (rest := [linkedHttpTU]) rfl ?_ hsome
  rw [prefixBeforeHelper, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  have hmemAll : alpnHelperProtoBatch.any (· == k) = true := by
    rw [alpnHelperProtoBatch, List.any_append, Bool.or_eq_true]; exact Or.inr hmem
  exact ⟨tus_none_of_batch batch_protos_before_alpn hmemAll, all_ne_of_batch batch_protos_alpn_not_helper hmem⟩

theorem linked_protos_alpn {k : String} {sig : FnSig}
    (hmem : alpnProtoBatch.any (· == k) = true)
    (hsome : (tuProtos linkedAlpnTU).lookup k = some sig) :
    linked.fnProtos k = some sig := by
  have hmemAll : alpnHelperProtoBatch.any (· == k) = true := by
    rw [alpnHelperProtoBatch, List.any_append, Bool.or_eq_true]; exact Or.inl hmem
  exact linked_protos_of_split (xs := prefixBeforeAlpn) (x := linkedAlpnTU) (rest := [linkedHelperTU, linkedHttpTU]) rfl
    (tus_none_of_batch batch_protos_before_alpn hmemAll) hsome

theorem linked_protos_session {k : String} {sig : FnSig}
    (hmem : sessionProtoBatch.any (· == k) = true)
    (hsome : (tuProtos (Linkage.unit 18 Nghttp2.Lib.Session.sessionTU)).lookup k = some sig) :
    linked.fnProtos k = some sig :=
  linked_protos_of_split (xs := prefixBeforeSession) (x := Linkage.unit 18 Nghttp2.Lib.Session.sessionTU)
    (rest := Linkage.files.drop 19) rfl
    (tus_none_of_batch batch_protos_before_session hmem) hsome

theorem linked_protos_frame {k : String} {sig : FnSig}
    (hmem : frameProtoBatch.any (· == k) = true)
    (hsome : (tuProtos (Linkage.unit 15 Nghttp2.Lib.Frame.frameTU)).lookup k = some sig) :
    linked.fnProtos k = some sig :=
  linked_protos_of_split (xs := prefixBeforeFrame) (x := Linkage.unit 15 Nghttp2.Lib.Frame.frameTU)
    (rest := Linkage.files.drop 16) rfl
    (tus_none_of_batch batch_protos_before_frame hmem) hsome

theorem linked_protos_hdHuff {k : String} {sig : FnSig}
    (hmem : hdHuffProtoBatch.any (· == k) = true)
    (hsome : (tuProtos (Linkage.unit 13 hdHuffmanTU)).lookup k = some sig) :
    linked.fnProtos k = some sig :=
  linked_protos_of_split (xs := prefixBeforeHdHuff) (x := Linkage.unit 13 hdHuffmanTU)
    (rest := Linkage.files.drop 14) rfl
    (tus_none_of_batch batch_protos_before_hdHuff hmem) hsome

private abbrev enumNoneBatch : List String := [
  "__bswap_16", "__bswap_32", "#21#__bswap_32", "memcpy", "memcmp", "memset", "free",
  "nghttp2_downcase_byte", "nghttp2_check_header_value", "select_alpn"
]

private theorem enumNoneBatch_ok :
    enumNoneBatch.all (fun s => (LayoutFast.enumConstAux linked.tags s).isNone) = true := by
  decide

theorem linked_enum_none_of_batch {k : String} (hmem : enumNoneBatch.any (· == k) = true) :
    enumConst? linked.tags k = none := by
  rw [LayoutFast.enumConst_eq_aux]
  rw [List.any_eq_true] at hmem
  obtain ⟨k', hk'Mem, hk'Eq⟩ := hmem
  have hkEq : k' = k := beq_iff_eq.mp hk'Eq
  subst hkEq
  have h := List.all_eq_true.mp enumNoneBatch_ok k' hk'Mem
  exact Option.isNone_iff_eq_none.mp h

theorem globalsKept_of_framePreserved {m0 m m' : Mem} {errno : BlockId} {allowed : BlockSet}
    (kept : GlobalsKept errno m0 m)
    (hdisj : ∀ b, allowed b → ¬ LibGlobals errno m0 b)
    (hfr : FramePreserved m m' allowed) :
    GlobalsKept errno m0 m' := by
  intro b blk hb0 hne hk
  have hmb : m.blocks b = some blk := kept b blk hb0 hne hk
  have hna : ¬ allowed b := fun ha => hdisj b ha ⟨blk, hb0, hne, hk⟩
  exact (hfr.1 b (by simp [hmb]) hna).trans hmb

theorem globalsKept_of_writes_nil {m0 m m' : Mem} {errno : BlockId}
    (kept : GlobalsKept errno m0 m) (hfr : FramePreserved m m' (writes [])) :
    GlobalsKept errno m0 m' :=
  globalsKept_of_framePreserved kept (fun _ ha => by simp [writes] at ha) hfr

theorem framePreserved_false_of_writes_nil {m m' : Mem}
    (h : FramePreserved m m' (writes [])) : FramePreserved m m' (fun _ => False) :=
  ⟨fun b hb _ => h.1 b hb (by simp [writes]),
   fun b blk h0 h1 _ => h.2 b blk h0 h1 (by simp [writes])⟩

def sliceBytes (blk : Block) (o len : Nat) : List MemByte :=
  (List.range len).map fun i => blk.bytes (o + i)

@[simp] theorem sliceBytes_length (blk : Block) (o len : Nat) :
    (sliceBytes blk o len).length = len := by simp [sliceBytes]

theorem disjoint_of_full_raw {m : Mem} {b1 b2 o1 o2 : Nat} {q : Frac} {bs1 bs2 : List MemByte}
    {R : PProp} {F : Heaplet}
    (h1pos : 0 < bs1.length) (h2pos : 0 < bs2.length)
    (hs : PCMSt m (PointsToRaw b1 o1 Frac.full bs1 ∗ PointsToRaw b2 o2 q bs2 ∗ R) F) :
    b1 ≠ b2 ∨ o1 + bs1.length ≤ o2 ∨ o2 + bs2.length ≤ o1 := by
  by_cases hbe : b1 = b2
  · subst hbe
    right
    by_cases h12 : o1 + bs1.length ≤ o2
    · exact Or.inl h12
    · right
      by_cases h21 : o2 + bs2.length ≤ o1
      · exact h21
      · exfalso
        obtain ⟨_, ⟨h1, h23, hc123, _, hP1, h2, h3, _, rfl, hP2, _⟩, _⟩ := hs
        dsimp only [PointsToRaw] at hP1 hP2
        subst hP1; subst hP2
        let k := max o1 o2
        have hk1 : o1 ≤ k ∧ k < o1 + bs1.length := ⟨Nat.le_max_left _ _, by omega⟩
        have hk2 : o2 ≤ k ∧ k < o2 + bs2.length := ⟨Nat.le_max_right _ _, by omega⟩
        have he1 : (Heaplet.bytesSlice b1 o1 Frac.full bs1).bytes (b1, k) =
            some (Frac.full, bs1[k - o1]'(by omega)) := by
          simp [Heaplet.bytesSlice, hk1.1, hk1.2]
        have he2 : (Heaplet.bytesSlice b1 o2 q bs2).bytes (b1, k) =
            some (q, bs2[k - o2]'(by omega)) := by
          simp [Heaplet.bytesSlice, hk2.1, hk2.2]
        have he23 : ∃ q' v', (Heaplet.op (Heaplet.bytesSlice b1 o2 q bs2) h3).bytes (b1, k) = some (q', v') := by
          simp only [Heaplet.op, he2]
          cases h3.bytes (b1, k) with
          | none => exact ⟨q, _, rfl⟩
          | some p => exact ⟨Frac.add q p.1, _, rfl⟩
        obtain ⟨q', v', h23k⟩ := he23
        have hcomp := hc123.1 (b1, k) Frac.full _ q' v' he1 h23k
        obtain ⟨hfc, _⟩ := hcomp
        unfold Frac.Compat Frac.full at hfc
        dsimp only at hfc
        have := q'.numPos
        omega
  · exact Or.inl hbe

theorem disjoint_of_uninit_raw {m : Mem} {b1 b2 o1 o2 n1 : Nat} {q : Frac} {bs2 : List MemByte}
    {R : PProp} {F : Heaplet}
    (h1pos : 0 < n1) (h2pos : 0 < bs2.length)
    (hs : PCMSt m (Uninit b1 o1 n1 ∗ PointsToRaw b2 o2 q bs2 ∗ R) F) :
    b1 ≠ b2 ∨ o1 + n1 ≤ o2 ∨ o2 + bs2.length ≤ o1 := by
  obtain ⟨bs1, h1⟩ := (hs.conseq (psep_exists_left _ _).mp).elim_exists
  obtain ⟨hlen, h2⟩ := (h1.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have h := disjoint_of_full_raw (by omega) h2pos h2
  rwa [hlen] at h

theorem readable_of_pointsToRaw_pos {m : Mem} {b o : Nat} {q : Frac} {bs : List UInt8}
    {R : PProp} {F : Heaplet} (hpos : 0 < bs.length)
    (hs : PCMSt m (PointsToRaw b o q (bs.map MemByte.byte) ∗ R) F) :
    Readable m (.ptr b (Int64.ofInt (o : Int))) bs.length := by
  have hposM : 0 < (bs.map MemByte.byte).length := by simp [hpos]
  have hrd := PCMSt.readBytes hs hposM
  simp only [List.length_map] at hrd
  unfold Mem.readBytes at hrd
  cases hb : m.blocks b with
  | none => simp [hb] at hrd
  | some blk =>
    simp only [hb, bind, Option.bind] at hrd
    cases hin : Mem.inBounds blk (Int64.ofInt (o : Int)) bs.length with
    | false => simp [hin, guard, Alternative.failure] at hrd
    | true =>
      simp only [hin, guard, pure, Pure.pure, ↓reduceIte, Option.some.injEq] at hrd
      refine ⟨b, Int64.ofInt (o : Int), blk, rfl, hb, hin, fun i hi => ?_⟩
      have hget : ((List.range bs.length).map fun j => blk.bytes ((Int64.ofInt (o : Int)).toInt.toNat + j))[i]? =
          (bs.map MemByte.byte)[i]? := by rw [hrd]
      rw [List.getElem?_map, List.getElem?_range hi, List.getElem?_map, List.getElem?_eq_getElem hi] at hget
      simp only [Option.map_some, Option.some.injEq] at hget
      exact ⟨bs[i], hget⟩

theorem encodeInt_all_bytes (k : IntKind) (v : BitVec k.bits) :
    ∃ bs : List UInt8, bs.length = k.bytes ∧ Mem.encodeInt k v = bs.map MemByte.byte := by
  refine ⟨(List.range k.bytes).map (fun i => UInt8.ofNat ((v.toNat >>> (8 * i)) % 256)), ?_, ?_⟩
  · simp
  · simp [Mem.encodeInt, List.map_map, Function.comp]

theorem readable_to_bytes {m : Mem} {p : Val} {len : Nat}
    (hr : Readable m p len) :
    ∃ (b : BlockId) (o : Nat) (blk : Block) (bs : List UInt8),
      p = .ptr b (Int64.ofInt (o : Int)) ∧
      m.blocks b = some blk ∧ o + len ≤ blk.size ∧ o + len < ptrDiffLimit ∧
      bs.length = len ∧ sliceBytes blk o len = bs.map MemByte.byte := by
  obtain ⟨b, off, blk, rfl, hb, hin, hby⟩ := hr
  have ⟨h0, hhi⟩ := inBounds_iff.mp hin
  have hlt := blk.sizeLt
  have hof : off = Int64.ofInt ((off.toInt.toNat : Nat) : Int) := (int64_ofInt_toNat_self h0).symm
  let o := off.toInt.toNat
  let bs : List UInt8 := (List.range len).map fun i =>
    match blk.bytes (o + i) with | .byte u => u | _ => 0
  refine ⟨b, o, blk, bs, by rw [hof], hb, hhi, by omega, by simp [bs], ?_⟩
  unfold sliceBytes
  simp only [bs, List.map_map]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  obtain ⟨u, hu⟩ := hby i hi
  have hu' : blk.bytes (o + i) = .byte u := hu
  simp only [Function.comp, hu']

private theorem bytes2_to_u16 {bs : List UInt8} (hlen : bs.length = 2) :
    ∃ v : BitVec 16, encodeTyped? u16Td (.int .u16 v) = some (bs.map MemByte.byte) := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> try cases hlen
  let v : BitVec 16 := BitVec.ofNat 16 (b0.toNat + 256 * b1.toNat)
  have hb0 : b0.toNat < 256 := b0.toBitVec.isLt
  have hb1 : b1.toNat < 256 := b1.toBitVec.isLt
  have hv : v.toNat = b0.toNat + 256 * b1.toNat := by
    simp only [v, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨v, ?_⟩
  change some (Mem.encodeInt .u16 v) = some [MemByte.byte b0, MemByte.byte b1]
  simp only [Mem.encodeInt, IntKind.bytes, IntKind.bits, List.range_succ, List.range_zero,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, Option.some.injEq,
    List.cons.injEq, MemByte.byte.injEq, and_true, hv]
  constructor
  · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp only [Nat.mul_zero, Nat.shiftRight_zero]
    change ((b0.toNat + 256 * b1.toNat) % 256) % 256 = b0.toNat; omega
  · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp only [Nat.mul_one, Nat.shiftRight_eq_div_pow]
    change (((b0.toNat + 256 * b1.toNat) / 256) % 256) % 256 = b1.toNat; omega

private theorem bytes4_to_u32 {bs : List UInt8} (hlen : bs.length = 4) :
    ∃ v : BitVec 32, encodeTyped? u32Td (.int .u32 v) = some (bs.map MemByte.byte) := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> try cases hlen
  let v : BitVec 32 := BitVec.ofNat 32 (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)))
  have hb0 : b0.toNat < 256 := b0.toBitVec.isLt
  have hb1 : b1.toNat < 256 := b1.toBitVec.isLt
  have hb2 : b2.toNat < 256 := b2.toBitVec.isLt
  have hb3 : b3.toNat < 256 := b3.toBitVec.isLt
  have hv : v.toNat = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) := by
    simp only [v, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨v, ?_⟩
  change some (Mem.encodeInt .u32 v) = some [MemByte.byte b0, MemByte.byte b1, MemByte.byte b2, MemByte.byte b3]
  simp only [Mem.encodeInt, IntKind.bytes, IntKind.bits, List.range_succ, List.range_zero,
    List.nil_append, List.cons_append, List.map_cons, List.map_nil, Option.some.injEq,
    List.cons.injEq, MemByte.byte.injEq, and_true, hv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp only [Nat.mul_zero, Nat.shiftRight_zero]
    change ((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) % 256) % 256 = b0.toNat; omega
  · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp only [Nat.shiftRight_eq_div_pow]
    change (((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) / 256) % 256) % 256 = b1.toNat; omega
  · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp only [Nat.shiftRight_eq_div_pow]
    change (((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) / 65536) % 256) % 256 = b2.toNat; omega
  · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp only [Nat.shiftRight_eq_div_pow]
    change (((b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) / 16777216) % 256) % 256 = b3.toNat; omega

theorem of_frameHalf_writable {m : Mem} {p : Val} {len : Nat}
    (hw : Writable m p len) :
    ∃ (b : BlockId) (o : Nat) (blk : Block), p = .ptr b (Int64.ofInt (o : Int)) ∧
      m.blocks b = some blk ∧ blk.perm = .rw ∧ o + len ≤ blk.size ∧ o + len < ptrDiffLimit ∧
      PCMSt m (BlockInfo b (BlockMeta.ofBlock blk) ∗ Uninit b o len) (frameHalfPCM m (writes [p])) := by
  obtain ⟨b, off, blk, rfl, hb, hrw, hin⟩ := hw
  have ⟨h0, hhi⟩ := inBounds_iff.mp hin
  have hlt := blk.sizeLt
  have hof : off = Int64.ofInt ((off.toInt.toNat : Nat) : Int) := (int64_ofInt_toNat_self h0).symm
  let o : Nat := off.toInt.toNat
  have hall : writes [.ptr b off] b := ⟨.ptr b off, List.Mem.head _, rfl⟩
  have hs := of_frameHalf_uninit (m := m) (allowed := writes [.ptr b off]) hall hb hhi
  exact ⟨b, o, blk, by rw [hof], hb, hrw, hhi, by omega, hs⟩

theorem pointsToRaw_liveBounded {m : Mem} {b o : Nat} {blk : Block} {bytes : List UInt8}
    (hb : m.blocks b = some blk) (hhi : o + bytes.length ≤ blk.size)
    (hslice : sliceBytes blk o bytes.length = bytes.map MemByte.byte) :
    LiveBounded m (Heaplet.bytesSlice b o q8 (bytes.map MemByte.byte)) 1 8 := by
  refine ⟨?_, ?_, (fun _ _ e => by cases e), (fun _ => rfl)⟩
  · refine ⟨?_, (fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩
    intro x i q v e
    simp only [Heaplet.bytesSlice] at e
    split at e
    · next hcond =>
      obtain ⟨rfl, hlo, hlt⟩ := hcond
      injection e with hqv; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqv
      have hi : i - o < bytes.length := by simp only [List.length_map] at hlt; omega
      refine ⟨blk, hb, by omega, ?_⟩
      have hge := congrArg (fun l => l[i - o]?) hslice
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)] at hge
      simp only [sliceBytes, List.getElem_map, List.getElem_range, Option.some.injEq] at hge
      rw [show o + (i - o) = i by omega] at hge
      simpa [List.getElem_map] using hge
    · cases e
  · intro ⟨x, i⟩ q v e
    simp only [Heaplet.bytesSlice] at e
    split at e
    · injection e with hqv; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqv; decide
    · cases e

theorem of_frameHalf_readable_bytes {m : Mem} {p : Val} {len : Nat}
    (hr : Readable m p len) :
    ∃ (b : BlockId) (o : Nat) (blk : Block) (bytes : List UInt8),
      p = .ptr b (Int64.ofInt (o : Int)) ∧
      m.blocks b = some blk ∧ o + len ≤ blk.size ∧ o + len < ptrDiffLimit ∧
      bytes.length = len ∧
      PCMSt m (PointsToRaw b o q8 (bytes.map MemByte.byte)) (frameHalfPCM m (writes [])) := by
  obtain ⟨b, o, blk, bytes, hp, hb, hhi, hlim, hlen, hslice⟩ := readable_to_bytes hr
  have hlb := pointsToRaw_liveBounded (b := b) (o := o) (bytes := bytes) hb (by omega) (by simpa [hlen] using hslice)
  exact ⟨b, o, blk, bytes, hp, hb, hhi, hlim, hlen,
    liveBounded_to_frameHalf (P := PointsToRaw b o q8 (bytes.map MemByte.byte))
      (h := Heaplet.bytesSlice b o q8 (bytes.map MemByte.byte)) (n := 1) (d := 8)
      (by decide) (by decide) rfl hlb⟩

theorem of_frameHalf_writable_and_readable_sep {m : Mem} {dst src : Val} {len : Nat}
    (hw : Writable m dst len) (hr : Readable m src len)
    (hsep : ∀ b o1 o2, dst = .ptr b o1 → src = .ptr b o2 →
      o1.toInt + (len : Int) ≤ o2.toInt ∨ o2.toInt + (len : Int) ≤ o1.toInt) :
    ∃ (bd : BlockId) (od : Nat) (blkd : Block) (bs : BlockId) (os_ : Nat) (blks : Block) (bytes : List UInt8),
      dst = .ptr bd (Int64.ofInt (od : Int)) ∧
      src = .ptr bs (Int64.ofInt (os_ : Int)) ∧
      m.blocks bd = some blkd ∧ blkd.perm = .rw ∧ od + len ≤ blkd.size ∧ od + len < ptrDiffLimit ∧
      m.blocks bs = some blks ∧ os_ + len ≤ blks.size ∧ os_ + len < ptrDiffLimit ∧
      bytes.length = len ∧
      (bd ≠ bs ∨ od + len ≤ os_ ∨ os_ + len ≤ od) ∧
      PCMSt m (BlockInfo bd (BlockMeta.ofBlock blkd) ∗ Uninit bd od len ∗
        PointsToRaw bs os_ q8 (bytes.map MemByte.byte)) (frameHalfPCM m (writes [dst])) := by
  obtain ⟨bd, od, blkd, hdstEq, hbd, hrw, hhid, hlimd, _⟩ := of_frameHalf_writable hw
  obtain ⟨bs, os_, blks, bytes, hsrcEq, hbs, hhis, hlims, hlen, hslice⟩ := readable_to_bytes hr
  have hdisj : bd ≠ bs ∨ od + len ≤ os_ ∨ os_ + len ≤ od := by
    by_cases hbe : bd = bs
    · subst hbe
      have hs := hsep bd (Int64.ofInt (od : Int)) (Int64.ofInt (os_ : Int)) hdstEq hsrcEq
      rw [int64_ofNat_toInt (by omega), int64_ofNat_toInt (by omega)] at hs
      omega
    · exact Or.inl hbe
  refine ⟨bd, od, blkd, bs, os_, blks, bytes, hdstEq, hsrcEq, hbd, hrw, hhid, hlimd, hbs, hhis, hlims, hlen, hdisj, ?_⟩
  let hD := Heaplet.bytesSlice bd od Frac.full (sliceBytes blkd od len)
  let hS := Heaplet.bytesSlice bs os_ q8 (bytes.map MemByte.byte)
  have hcDS : Heaplet.Compat hD hS := by
    refine ⟨?_, (fun _ _ _ e _ => by cases e), fun _ => Or.inl rfl⟩
    intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
    simp only [hD, hS, Heaplet.bytesSlice, sliceBytes_length, List.length_map, hlen] at e1 e2
    split at e1
    · next h1 =>
      split at e2
      · next h2 =>
        obtain ⟨rfl, hlo1, hlt1⟩ := h1
        obtain ⟨hxb, hlo2, hlt2⟩ := h2
        subst hxb
        rcases hdisj with hne | h12 | h21
        · exact absurd rfl hne
        · omega
        · omega
      · cases e2
    · cases e1
  have hall : writes [dst] bd := ⟨dst, List.Mem.head _, by rw [hdstEq]; rfl⟩
  have hcDSF : Heaplet.Compat (Heaplet.op hD hS) (frameHalfPCM m (writes [dst])) := by
    refine ⟨?_, (fun _ _ _ e _ => by simp [hD, hS, Heaplet.op, Heaplet.bytesSlice] at e),
            fun _ => Or.inl (by simp [hD, hS, Heaplet.op, Heaplet.bytesSlice])⟩
    intro ⟨x, i⟩ q1 v1 q2 v2 e1 e2
    simp only [Heaplet.op, hD, hS, Heaplet.bytesSlice, sliceBytes_length, List.length_map, hlen] at e1
    by_cases hp1 : x = bd ∧ od ≤ i ∧ i < od + len
    · obtain ⟨rfl, _, _⟩ := hp1
      simp [frameHalfPCM, C99.Logic.frameOutside_of_allowed hall] at e2
    · simp only [hp1, ↓reduceDIte] at e1
      by_cases hp2 : x = bs ∧ os_ ≤ i ∧ i < os_ + len
      · obtain ⟨hxbs, hlo, hlt⟩ := hp2
        rw [hxbs] at e1 e2
        simp only [hlo, hlt, and_self, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at e1
        obtain ⟨rfl, rfl⟩ := e1
        simp only [frameHalfPCM] at e2
        cases hf : C99.Logic.frameOutside m (writes [dst]) bs with
        | none => rw [hf] at e2; cases e2
        | some blkF =>
          rw [hf] at e2
          have hmb : m.blocks bs = some blkF := by
            unfold C99.Logic.frameOutside at hf; split at hf <;> first | cases hf | exact hf
          rw [hbs, Option.some.injEq] at hmb; subst hmb
          have hlti : i < blks.size := by omega
          simp only [hlti, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at e2
          obtain ⟨rfl, rfl⟩ := e2
          refine ⟨by decide, ?_⟩
          have hge := congrArg (fun l => l[i - os_]?) hslice
          rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp [hlen]; omega)] at hge
          simp only [sliceBytes, List.getElem_map, List.getElem_range, Option.some.injEq] at hge
          rw [show os_ + (i - os_) = i by omega] at hge
          simpa [List.getElem_map] using hge.symm
      · simp only [hp2, ↓reduceDIte] at e1; cases e1
  have hvD : Heaplet.ValidIn m hD := by
    refine ⟨?_, (fun _ _ e => by cases e), (fun _ _ _ e => by cases e)⟩
    intro x i q w e
    simp only [hD, Heaplet.bytesSlice, sliceBytes_length] at e
    split at e
    · next hcond =>
      obtain ⟨rfl, hlo, hlt⟩ := hcond
      injection e with hqv; obtain ⟨_, rfl⟩ := Prod.mk.inj hqv
      refine ⟨blkd, hbd, by omega, ?_⟩
      simp [sliceBytes, Nat.add_sub_cancel' hlo]
    · cases e
  have hvS : Heaplet.ValidIn m hS :=
    (pointsToRaw_liveBounded (b := bs) (o := os_) (bytes := bytes) hbs (by omega) (by simpa [hlen] using hslice)).valid
  refine add_blockInfo_frameHalf hbd ?_
  refine ⟨Heaplet.op hD hS, ?_, hcDSF,
    (Heaplet.ValidIn.op_iff hcDSF).mpr ⟨(Heaplet.ValidIn.op_iff hcDS).mpr ⟨hvD, hvS⟩, validIn_frameHalfPCM m (writes [dst])⟩⟩
  exact ⟨hD, hS, hcDS, rfl, ⟨sliceBytes blkd od len, ⟨Heaplet.empty, hD, Heaplet.compat_empty_left _, (Heaplet.op_empty_left _).symm, ⟨by simp, rfl⟩, rfl⟩⟩, rfl⟩

/-! ## 1. `nghttp2_should_send_window_update` -/

private def shouldSendWUSpec : PCMFnSpec where
  paramTys := helperTU_fn_nghttp2_should_send_window_update.params.map (·.ty)
  retTy := helperTU_fn_nghttp2_should_send_window_update.retTy
  pre := fun _ _ => pemp
  post := fun _ _ rv => ⌜rv = .int .i32 0#32 ∨ rv = .int .i32 1#32⌝

private theorem evalIntBinary_div2_i32 (bv : BitVec IntKind.i32.bits) :
    evalIntBinary .div (.int .i32 bv) (.int .i32 (BitVec.ofInt IntKind.i32.bits 2)) =
      some (.int .i32 (BitVec.ofInt IntKind.i32.bits (Int.tdiv bv.toInt 2)), .int .i32) := by
  have hlo : (-2147483648 : Int) ≤ bv.toInt := bv.le_toInt
  have hhi : bv.toInt ≤ 2147483647 := by have h := bv.toInt_lt; change bv.toInt < 2147483648 at h; omega
  have htd : (-2147483648 : Int) ≤ Int.tdiv bv.toInt 2 ∧ Int.tdiv bv.toInt 2 ≤ 2147483647 := by
    have h1 : Int.tdiv bv.toInt 2 = if 0 ≤ bv.toInt then bv.toInt / 2 else -((-bv.toInt) / 2) := by
      cases bv.toInt with
      | ofNat n => simp [Int.tdiv]
      | negSucc n => simp [Int.tdiv]
    split at h1 <;> omega
  have hua : IntKind.i32.usualArith .i32 = .i32 := rfl
  have h2 : (BitVec.ofInt IntKind.i32.bits 2).toInt = 2 := by decide
  have hcond : IntKind.i32.inRange (Int.tdiv bv.toInt 2) = true := by
    simp only [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits,
      ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    exact htd
  simp only [evalIntBinary, valAsInt?, bind, Option.bind, pure, Pure.pure]
  rw [hua]
  simp only [IntKind.signed, ↓reduceIte, BitVec.ofInt_toInt, h2]
  simp [ofIntExact, hcond]

private theorem shouldSendWU_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp2_should_send_window_update"
      helperTU_fn_nghttp2_should_send_window_update shouldSendWUSpec := by
  pcm_enter
  pcm_steps
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | (refine WP.of_exprPure (by
          unfold stepExprPure applyBinary
          simp only [CTy.decay, CTy.unqual, CTy.isPtr, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
          rw [evalIntBinary_div2_i32]; rfl) ?_
       pcm_steps
       all_goals first | exact Or.inl rfl | exact Or.inr rfl)

private theorem linked_fns_shouldSendWU :
    linked.fns "nghttp2_should_send_window_update" = some helperTU_fn_nghttp2_should_send_window_update :=
  linked_fns_helper (by decide) (by decide) rfl

private theorem linked_proto_shouldSendWU :
    linked.fnProtos "nghttp2_should_send_window_update" = some (.int .i32, [i32Td, i32Td], false) :=
  linked_protos_session (by decide) rfl

theorem should_send_window_update_call {m0 m : Mem} {os : OSState} {args : List Val}
    (kept : GlobalsKept 0 m0 m)
    (hlen : args.length = 2)
    (hty : ∀ ty a, (ty, a) ∈ [i32Td, i32Td].zip args → ValHasCTy ty a) :
    ∃ s, callState linked versionEnv m os "nghttp2_should_send_window_update" args = some s ∧
      Safe linked strict Libc.ExtStep s ∧
      TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy (.int .i32) rv ∧
        (rv = .int .i32 0#32 ∨ rv = .int .i32 1#32) ∧
        FramePreserved m m' (fun _ => False) ∧
        GlobalsKept 0 m0 m' := by
  have hco := coerceCallArgs_of_typed (m := m) (tys := [i32Td, i32Td]) (by decide) hlen hty
  obtain ⟨s, hs, hsafe, hterm, hres⟩ :=
    bridge_call_nonvoid (prog := linked) (cfg := strict) (extSyms := [])
      (fn := helperTU_fn_nghttp2_should_send_window_update) (S := shouldSendWUSpec)
      (args := args) (g := ()) (allowed := writes []) (fun _ => false)
      linked_fns_shouldSendWU linked_proto_shouldSendWU hco rfl emptyExt_oob (emptyExt_newBlocksOk _) (by decide)
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun n => PCMBodyValid.to_fnValid linked_fns_shouldSendWU ⟨rfl, rfl, rfl⟩ (fun i => shouldSendWU_body (n := i)) n)
      (of_frameHalf_emp m (writes [])) trivial
      (Post := fun rv _ _ => ValHasCTy (.int .i32) rv ∧ (rv = .int .i32 0#32 ∨ rv = .int .i32 1#32))
      (fun rv _ _ hSt' _ => by
        obtain ⟨h01, _⟩ := hSt'.elim_pure_only
        rcases h01 with rfl | rfl
        · exact ⟨rfl, ⟨0#32, rfl⟩, Or.inl rfl⟩
        · exact ⟨rfl, ⟨1#32, rfl⟩, Or.inr rfl⟩)
  exact ⟨s, hs, hsafe, hterm, fun rv m' os' hstar =>
    let ⟨_, ⟨hvt, h01⟩, hfr⟩ := hres rv m' os' hstar
    ⟨hvt, h01, framePreserved_false_of_writes_nil hfr, globalsKept_of_writes_nil kept hfr⟩⟩

/-! ## 2. `nghttp2_strerror` & `nghttp2_http2_strerror` -/

private def isStrLitArm : CStmt → Bool
  | .block (.nop :: .returnStmt (some (.strLit s)) :: _) =>
      decide (s.utf8ByteSize + 1 < ptrDiffLimit) && s.toUTF8.data.toList.all (· != 0)
  | _ => false

private theorem switchCasesSafe_of_all {P : Int → CStmt → Prop} {xs : List (Int × CStmt)}
    (hall : ∀ p ∈ xs, P p.1 p.2) : SwitchCasesSafe P xs := by
  induction xs with
  | nil => trivial
  | cons hd tl ih => exact ⟨hall hd (.head _), ih fun p hp => hall p (.tail _ hp)⟩

private theorem wp_strLit_arm {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {env : Env} {b : BlockId} {ty : CTy} {v : Val} {body : CStmt}
    {m : Mem} {os : OSState}
    {envOut : Env} {blksOut : List BlockId} {fs : List ExprFrame} {ctx : ExprCtx} {kOut : Cont}
    {F : Heaplet} {Φ : Val → Mem → OSState → Prop} {tgt : CStmt}
    (harm : isStrLitArm tgt = true)
    (hs : PCMSt m ((StackSlot prog.tags b ty v ∗ pemp) ∗ pemp) F)
    (hk : ∀ rv m' os', PCMSt m' (pexists fun bs => CStrVal rv Frac.full bs) F → os' = os →
      WP prog cfg ext n (.running (.expr (.ret (.rval rv (.ptr (.const_ (.int .i8)))) fs) ctx []) envOut blksOut m' os' kOut) Φ) :
    WP prog cfg ext n
      (.running (.stmt tgt) env [] m os
        (.switchCont (.blockEnd env [b]
          (.callFrame envOut blksOut (.ptr (.const_ (.int .i8))) body fs ctx kOut)))) Φ := by
  cases tgt with
  | block ss =>
    cases ss with
    | nil => cases harm
    | cons s1 rest =>
      cases s1 <;> try cases harm
      cases rest with
      | nil => cases harm
      | cons s2 tl =>
        cases s2 <;> try cases harm
        rename_i e?
        cases e? with
        | none => cases harm
        | some e =>
          cases e <;> try cases harm
          rename_i str
          simp only [isStrLitArm, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at harm
          have hst : PCMSt m (StackSlot prog.tags b ty v) F :=
            hs.conseq ((psep_emp_right _).mp.trans (psep_emp_right _).mp)
          refine WP.of_det rfl ?_
          refine WP.of_det rfl ?_
          refine WP.of_det rfl ?_
          refine WP.strLit_cstr (str := str) harm.1 harm.2 hst (fun bStr m' hst' => ?_)
          refine WP.return_val_pcm rfl rfl rfl rfl
            (PCMSt.free_stackSlot (hst'.conseq (psep_comm _ _).mp))
            (fun hPost => hk _ _ _ (hPost.conseq (pexists_intro _ (Entails.refl _))) rfl)
  | _ => cases harm

private def strerrorSpec : PCMFnSpec where
  paramTys := helperTU_fn_nghttp2_strerror.params.map (·.ty)
  retTy := helperTU_fn_nghttp2_strerror.retTy
  pre := fun _ _ => pemp
  post := fun _ _ rv => pexists fun bs => CStrVal rv Frac.full bs
  postOS := fun _ _ os _ os' => os' = os

private abbrev strerrorSwitchBody : CStmt :=
  match helperTU_fn_nghttp2_strerror.body with
  | .block [.switchStmt _ sb] => sb
  | _ => .nop

private theorem strerror_cases_all :
    (collectSwitchStmt strerrorSwitchBody).all (fun q => isStrLitArm q.2) = true := by decide

private theorem strerror_default_eq :
    findSwitchStmt 0 true strerrorSwitchBody =
      some (.block [.nop, .returnStmt (some (.strLit "Unknown error code"))]) := rfl

private theorem strerror_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp2_strerror" helperTU_fn_nghttp2_strerror strerrorSpec := by
  pcm_enter
  pcm_steps
  refine WP.switch_auto ?_ ?_
  · apply switchCasesSafe_of_all
    intro p hp _
    exact wp_strLit_arm (List.all_eq_true.mp strerror_cases_all p hp) _hSt hk
  · intro _
    change SwitchDefaultSafe _ _ (findSwitchStmt 0 true strerrorSwitchBody)
    rw [strerror_default_eq]
    dsimp only [SwitchDefaultSafe]
    exact wp_strLit_arm (by decide) _hSt hk

private theorem linked_fns_strerror :
    linked.fns "nghttp2_strerror" = some helperTU_fn_nghttp2_strerror :=
  linked_fns_helper (by decide) (by decide) rfl

private theorem linked_proto_strerror :
    linked.fnProtos "nghttp2_strerror" = some (.ptr (.const_ (.int .i8)), [.int .i32], false) :=
  linked_protos_helper (by decide) rfl

theorem strerror_call {m0 m : Mem} {os : OSState} {args : List Val}
    (kept : GlobalsKept 0 m0 m)
    (hlen : args.length = 1)
    (hty : ∀ ty a, (ty, a) ∈ [.int .i32].zip args → ValHasCTy ty a) :
    ∃ s, callState linked versionEnv m os "nghttp2_strerror" args = some s ∧
      Safe linked strict Libc.ExtStep s ∧
      TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy (.ptr (.const_ (.int .i8))) rv ∧
        CString m' rv ∧
        FramePreserved m m' (fun _ => False) ∧
        GlobalsKept 0 m0 m' := by
  obtain ⟨s, hs, hsafe, hterm, hres⟩ :=
    bridge_leaf_cstr (prog := linked) (cfg := strict) (env := versionEnv) (m := m) (os := os)
      (fn := helperTU_fn_nghttp2_strerror) (S := strerrorSpec) (args := args) (g := ())
      (el := .const_ (.int .i8)) linked_fns_strerror linked_proto_strerror rfl rfl (by decide) hlen hty (by decide)
      rfl (fun _ => rfl) rfl
      (fun n => PCMBodyValid.to_fnValid linked_fns_strerror ⟨rfl, rfl, rfl⟩ (fun i => strerror_body (n := i)) n)
      trivial
  exact ⟨s, hs, hsafe, hterm, fun rv m' os' hstar =>
    let ⟨hvt, hcs, _, hfr⟩ := hres rv m' os' hstar
    ⟨hvt, hcs, framePreserved_false_of_writes_nil hfr, globalsKept_of_writes_nil kept hfr⟩⟩

private def http2StrerrorSpec : PCMFnSpec where
  paramTys := helperTU_fn_nghttp2_http2_strerror.params.map (·.ty)
  retTy := helperTU_fn_nghttp2_http2_strerror.retTy
  pre := fun _ _ => pemp
  post := fun _ _ rv => pexists fun bs => CStrVal rv Frac.full bs
  postOS := fun _ _ os _ os' => os' = os

private abbrev http2StrerrorSwitchBody : CStmt :=
  match helperTU_fn_nghttp2_http2_strerror.body with
  | .block [.switchStmt _ sb] => sb
  | _ => .nop

private theorem http2Strerror_cases_all :
    (collectSwitchStmt http2StrerrorSwitchBody).all (fun q => isStrLitArm q.2) = true := by decide

private theorem http2Strerror_default_eq :
    findSwitchStmt 0 true http2StrerrorSwitchBody =
      some (.block [.nop, .returnStmt (some (.strLit "unknown"))]) := rfl

private theorem http2Strerror_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "nghttp2_http2_strerror" helperTU_fn_nghttp2_http2_strerror http2StrerrorSpec := by
  pcm_enter
  pcm_steps

private theorem linked_fns_http2Strerror :
    linked.fns "nghttp2_http2_strerror" = some helperTU_fn_nghttp2_http2_strerror :=
  linked_fns_helper (by decide) (by decide) rfl

private theorem linked_proto_http2Strerror :
    linked.fnProtos "nghttp2_http2_strerror" = some (.ptr (.const_ (.int .i8)), [u32Td], false) :=
  linked_protos_helper (by decide) rfl

theorem http2_strerror_call {m0 m : Mem} {os : OSState} {args : List Val}
    (kept : GlobalsKept 0 m0 m)
    (hlen : args.length = 1)
    (hty : ∀ ty a, (ty, a) ∈ [u32Td].zip args → ValHasCTy ty a) :
    ∃ s, callState linked versionEnv m os "nghttp2_http2_strerror" args = some s ∧
      Safe linked strict Libc.ExtStep s ∧
      TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy (.ptr (.const_ (.int .i8))) rv ∧
        CString m' rv ∧
        FramePreserved m m' (fun _ => False) ∧
        GlobalsKept 0 m0 m' := by
  obtain ⟨s, hs, hsafe, hterm, hres⟩ :=
    bridge_leaf_cstr (prog := linked) (cfg := strict) (env := versionEnv) (m := m) (os := os)
      (fn := helperTU_fn_nghttp2_http2_strerror) (S := http2StrerrorSpec) (args := args) (g := ())
      (el := .const_ (.int .i8)) linked_fns_http2Strerror linked_proto_http2Strerror rfl rfl (by decide) hlen hty (by decide)
      rfl (fun _ => rfl) rfl
      (fun n => PCMBodyValid.to_fnValid linked_fns_http2Strerror ⟨rfl, rfl, rfl⟩ (fun i => http2Strerror_body (n := i)) n)
      trivial
  exact ⟨s, hs, hsafe, hterm, fun rv m' os' hstar =>
    let ⟨hvt, hcs, _, hfr⟩ := hres rv m' os' hstar
    ⟨hvt, hcs, framePreserved_false_of_writes_nil hfr, globalsKept_of_writes_nil kept hfr⟩⟩

/-! ## 3. `__bswap_16`, `__bswap_32`, `put_uint16be`, `put_uint32be`, `get_uint16`, `get_uint32`, `cpymem` -/

private theorem evalIntBinary_shl8_lt256 (m : BitVec 32) (hmNat : m.toNat < 256) :
    evalIntBinary .shl (.int .i32 m) (.int .i32 (BitVec.ofInt 32 8)) =
      some (.int .i32 (BitVec.ofInt 32 (m.toInt * 256)), .int .i32) := by
  have hmInt : m.toInt = (m.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [show 2 * m.toNat < 2 ^ 32 by omega]
  have hp : IntKind.i32.promote = .i32 := rfl
  have h8 : (BitVec.ofInt 32 8).toInt = 8 := by decide
  have hnn : (0 : Int) ≤ m.toInt := by omega
  have hcond : IntKind.i32.inRange (m.toInt * 256) = true := by
    simp [IntKind.inRange, IntKind.minVal, IntKind.maxVal, IntKind.signed, IntKind.bits]; omega
  simp only [evalIntBinary, valAsInt?, bind, Option.bind, pure, Pure.pure, guard]
  rw [hp]
  simp only [IntKind.signed, IntKind.bits, ↓reduceIte, h8, hnn]
  simp [ofIntExact, hcond]; rfl

private theorem evalIntBinary_shl8_u16_mask (v : BitVec IntKind.u16.bits) :
    evalIntBinary .shl
      (.int (IntKind.u16.usualArith .i32)
        (BitVec.ofInt (IntKind.u16.usualArith .i32).bits (v.toNat : Int) &&&
         BitVec.ofInt (IntKind.u16.usualArith .i32).bits (BitVec.ofInt IntKind.i32.bits 255).toInt))
      (.int .i32 (BitVec.ofInt IntKind.i32.bits 8)) =
    some (.int .i32 (BitVec.ofInt 32 ((BitVec.ofInt 32 (v.toNat : Int) &&& BitVec.ofInt 32 255).toInt * 256)), .int .i32) := by
  have h255 : (BitVec.ofInt IntKind.i32.bits 255).toInt = 255 := by decide
  have hm : (BitVec.ofInt 32 (v.toNat : Int) &&& BitVec.ofInt 32 255).toNat < 256 := by
    have : (BitVec.ofInt 32 (v.toNat : Int) &&& BitVec.ofInt 32 255).toNat =
        (BitVec.ofInt 32 (v.toNat : Int)).toNat &&& 255 := by simp [BitVec.toNat_and]
    rw [this]; exact Nat.and_lt_two_pow _ (by decide : 255 < 2 ^ 8)
  change evalIntBinary .shl
    (.int .i32 (BitVec.ofInt 32 (v.toNat : Int) &&& BitVec.ofInt 32 (BitVec.ofInt IntKind.i32.bits 255).toInt))
    (.int .i32 (BitVec.ofInt 32 8)) = _
  rw [h255]
  exact evalIntBinary_shl8_lt256 _ hm

private def bswap16Spec : PCMFnSpec where
  paramTys := helperTU_fn___bswap_16.params.map (·.ty)
  retTy := helperTU_fn___bswap_16.retTy
  pre := fun _ _ => pemp
  post := fun _ _ rv => ⌜∃ v : BitVec 16, rv = .int .u16 v⌝

private theorem bswap16_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n "__bswap_16" helperTU_fn___bswap_16 bswap16Spec := by
  pcm_enter
  pcm_steps
  refine WP.of_exprPure (by
    unfold stepExprPure applyBinary
    simp only [CTy.unqual, CTy.isPtr, Bool.false_or, Bool.false_eq_true, ↓reduceIte, IntKind.signed]
    rw [evalIntBinary_shl8_u16_mask]; rfl) ?_
  pcm_steps
  all_goals first | exact ⟨_, rfl⟩ | exact ⟨rfl, _, HEq.rfl⟩

private def bswap32Spec : PCMFnSpec where
  paramTys := hdHuffmanTU_fn___bswap_32.params.map (·.ty)
  retTy := hdHuffmanTU_fn___bswap_32.retTy
  pre := fun _ _ => pemp
  post := fun _ _ rv => ⌜∃ v : BitVec 32, rv = .int .u32 v⌝

private theorem linked_scope (name : String) : linked.fnStatics name =
    bindTUScope versionEnv [] ((LinkageLookup.owner name (Linkage.functionKeys.zip ((List.range 23).map Linkage.aliases))).getD []) :=
  congrArg (bindTUScope versionEnv []) (Linkage.fnScope name)

private abbrev helperBswap32Name := "#21#__bswap_32"

private abbrev helperBswap32 := { helperTU_fn___bswap_32 with name := helperBswap32Name }

private theorem helper_bswap32_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat} :
    PCMBodyValid prog cfg ext n helperBswap32Name helperBswap32 bswap32Spec := by
  pcm_enter
  pcm_steps
  exact ⟨rfl, _, HEq.rfl⟩

private theorem linked_fns_helper_bswap32 : linked.fns helperBswap32Name = some helperBswap32 :=
  linked_fns_helper (by decide) (by decide) rfl

private theorem linked_proto_helper_bswap32 :
    linked.fnProtos helperBswap32Name = some (helperBswap32.retTy, helperBswap32.params.map (·.ty), false) :=
  linked_protos_helper (by decide) rfl

private theorem linked_fns_bswap16 : linked.fns "__bswap_16" = some helperTU_fn___bswap_16 :=
  linked_fns_helper (by decide) (by decide) rfl
private theorem linked_fns_bswap32 : linked.fns "__bswap_32" = some hdHuffmanTU_fn___bswap_32 :=
  linked_fns_of_split (xs := prefixBeforeHdHuff) (x := Linkage.unit 13 hdHuffmanTU)
    (rest := Linkage.files.drop 14)
    rfl (Linkage.checkSlice Linkage.functionKeys_eq 0 13 (fun keys => keys.all (· != "__bswap_32")) (by decide)) rfl
theorem linked_fns_memcpy_none : linked.fns "memcpy" = none :=
  linked_fns_none_libc (by decide) (by decide)
theorem linked_fns_memcmp_none : linked.fns "memcmp" = none :=
  linked_fns_none_libc (by decide) (by decide)
private theorem linked_enum_bswap16 : enumConst? linked.tags "__bswap_16" = none :=
  linked_enum_none_of_batch (by decide)
theorem linked_enum_memcpy : enumConst? linked.tags "memcpy" = none :=
  linked_enum_none_of_batch (by decide)
theorem linked_enum_memcmp : enumConst? linked.tags "memcmp" = none :=
  linked_enum_none_of_batch (by decide)

private abbrev bswap32Callee (s : String) :=
  s == "__bswap_32" || s == helperBswap32Name || s == "memcpy"

private theorem bswap32Callee_terminates (s : String) (h : bswap32Callee s = true) :
    CalleeTerminates linked strict Libc.ExtStep s := by
  simp only [bswap32Callee, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl
  · exact calleeTerminates_internal (fun _ => false) linked_fns_bswap32 (by decide)
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  · exact calleeTerminates_internal (fun _ => false) linked_fns_helper_bswap32 (by decide)
      (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  · exact calleeTerminates_libc_ext linked_fns_memcpy_none

private theorem bswap32Callee_enum (s : String) (h : bswap32Callee s = true) :
    enumConst? linked.tags s = none := by
  simp only [bswap32Callee, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl <;> exact linked_enum_none_of_batch (by decide)

private theorem bswap32_bindings {env : Env}
    (src : env.lookup "__bswap_32" = some (21, .typedef helperBswap32Name .void))
    (target : env.lookup helperBswap32Name = none) (copy : env.lookup "memcpy" = none) :
    callBindingsOK bswap32Callee env := by
  intro s hs
  simp only [bswap32Callee, Bool.or_eq_true, beq_iff_eq] at hs
  rcases hs with (rfl | rfl) | rfl
  · exact .inr ⟨21, helperBswap32Name, src, by simp [helperBswap32Name], rfl⟩
  · exact .inl target
  · exact .inl copy

private theorem stackSlot_int_to_raw {tags : TypeEnv} {b : BlockId} {ty : CTy} {k : IntKind}
    {v : BitVec k.bits} (hsk : scalarKind? ty.stripConst = some (.int k)) (hszTy : sizeofTy tags ty = k.bytes) :
    StackSlot tags b ty (.int k v) ⊢
      pexists fun bm => pexists fun bs : List UInt8 =>
        ⌜bm.size = k.bytes ∧ bs.length = k.bytes⌝ ∗
        Dealloc b k.bytes .stack ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full (bs.map MemByte.byte) := by
  refine pexists_elim fun bm => ppure_sep_left fun ⟨_, _, hsz, _⟩ => ?_
  unfold PointsTo
  refine (psep_mono_right (psep_exists_right _ _).mp).trans ?_
  refine (psep_exists_right _ _).mp.trans (pexists_elim fun bm' => ?_)
  refine (psep_mono_right (psep_exists_right _ _).mp).trans ?_
  refine (psep_exists_right _ _).mp.trans (pexists_elim fun raw => ?_)
  refine (psep_mono_right (psep_left_comm _ _ _).mp).trans ?_
  refine (psep_left_comm _ _ _).mp.trans (ppure_sep_left fun hp => ?_)
  have hbmSz : bm.size = k.bytes := hsz.trans hszTy
  have henc : encodeTyped? ty.stripConst (.int k v) = some (Mem.encodeInt k v) := by
    unfold encodeTyped?; rw [hsk]; simp [encodeScalar?]
  rw [henc, Option.some.injEq] at hp
  obtain ⟨bs, hbsLen, hbsEnc⟩ := encodeInt_all_bytes k v
  have hraw : raw = bs.map MemByte.byte := hp.1.symm.trans hbsEnc
  rw [hbmSz, hraw]
  refine pexists_intro bm (pexists_intro bs (psep_pure_intro_left ⟨hbmSz, hbsLen⟩ ?_))
  calc Dealloc b k.bytes .stack ∗ BlockInfo b bm ∗ (BlockInfo b bm' ∗ PointsToRaw b 0 Frac.full (bs.map MemByte.byte))
      ⊢ Dealloc b k.bytes .stack ∗ (BlockInfo b bm ∗ BlockInfo b bm') ∗ PointsToRaw b 0 Frac.full (bs.map MemByte.byte) := by pcm_cancel
    _ ⊢ Dealloc b k.bytes .stack ∗ (⌜bm = bm'⌝ ∗ BlockInfo b bm) ∗ PointsToRaw b 0 Frac.full (bs.map MemByte.byte) :=
        psep_mono_right (psep_mono_left (BlockInfo_agree b bm bm'))
    _ ⊢ Dealloc b k.bytes .stack ∗ BlockInfo b bm ∗ PointsToRaw b 0 Frac.full (bs.map MemByte.byte) := by
        refine (psep_mono_right (psep_assoc _ _ _).mp).trans ?_
        refine (psep_left_comm _ _ _).mp.trans (ppure_sep_left fun _ => Entails.refl _)

/-- Reusable `PCMFnSpec` for `nghttp2_put_uint16be(uint8_t *buf, uint16_t n)`. -/
private theorem memExt_memcpy :
    ∀ args m os out, memExt "memcpy" args m os out ↔ Libc.ExtStep "memcpy" args m os out := by
  intro args m os out
  rw [memExt, restrictExt_mem Libc.ExtStep memExtSyms (by decide : "memcpy" ∈ memExtSyms)]

private theorem extOk_memcpy_inv_local {bd bs : BlockId} {od os_ : Int64} {n : BitVec 64}
    {m : Mem} {os : OSState} {rv : Val} {m' : Mem} {os' : OSState}
    (h : Libc.ExtOk "memcpy" [.ptr bd od, .ptr bs os_, .int .u64 n] m os rv m' os') :
    rv = .ptr bd od ∧ os' = os ∧
    ∃ k bytes, BitVec.ofNat 64 k = n ∧
      m.readBytes bs os_ k = some bytes ∧ m.writeBytes bd od bytes = some m' := by
  have aux : ∀ {fn a m1 os1 r m2 os2}, Libc.ExtOk fn a m1 os1 r m2 os2 →
      fn = "memcpy" → a = [.ptr bd od, .ptr bs os_, .int .u64 n] →
      r = .ptr bd od ∧ os2 = os1 ∧
      ∃ k bytes, BitVec.ofNat 64 k = n ∧
        m1.readBytes bs os_ k = some bytes ∧ m1.writeBytes bd od bytes = some m2 := by
    intro fn a m1 os1 r m2 os2 hok
    cases hok with
    | memcpy_ok bd' bs' od' os' k bytes _ m2 _ _ hrd hwr =>
      intro _ ha
      injection ha with h1 ht1; injection ht1 with h2 ht2; injection ht2 with h3 _
      injection h1 with hbd hod; injection h2 with hbs hos; injection h3 with _ hn
      subst hbd hod hbs hos
      exact ⟨rfl, rfl, k, bytes, hn, hrd, hwr⟩
    | lseek_ok fn' hfn => intro heq _; subst heq; exact absurd hfn (by decide)
    | printf_zero fn' hfn => intro heq _; subst heq; exact absurd hfn (by decide)
    | printf_ok fn' hfn => intro heq _; subst heq; exact absurd hfn (by decide)
    | _ => intro heq _; exact absurd heq (by decide)
  exact aux h rfl rfl

private theorem writeBytes_len_eq_local {m m' : Mem} {b : BlockId} {o : Int64} {bs : List MemByte}
    (hwr : m.writeBytes b o bs = some m') :
    ∃ blk, m.blocks b = some blk ∧ 0 ≤ o.toInt ∧ o.toInt.toNat + bs.length ≤ blk.size := by
  unfold Mem.writeBytes at hwr
  split at hwr
  · cases hwr
  · next blk hb =>
    split at hwr
    · next hcond =>
      simp only [Bool.and_eq_true] at hcond
      have ⟨h0, hhi⟩ := inBounds_iff.mp hcond.2
      exact ⟨blk, hb, h0, hhi⟩
    · cases hwr

private theorem pcmMemcpy_sizeT_valid {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    (hnfn : prog.fns "memcpy" = none)
    (hext : ∀ args m os out, ext "memcpy" args m os out ↔ Libc.ExtStep "memcpy" args m os out)
    {j : Nat} {s : RunState} {fnTy : CTy} {argVals : List (Val × CTy)}
    {fs : List ExprFrame} {ctx : ExprCtx} {env : Env} {blks : List BlockId}
    {m : Mem} {os : OSState} {k : Cont}
    {bd bs : BlockId} {od os_ : Nat} {bmd : BlockMeta} {q : Frac} {bytes : List UInt8}
    {lenBV : BitVec 64} {R : PProp} {F : Heaplet} {Φ : Val → Mem → OSState → Prop}
    (hd : stepDet prog cfg s = some (.callFn "memcpy" fnTy argVals fs ctx env blks m os k))
    (hsig : fnTy.unqual = .fnPtr (.ptr .void) [.ptr .void, .ptr (.const_ .void), sizeTd] false)
    (hco : coerceCallArgs m [.ptr .void, .ptr (.const_ .void), sizeTd] false argVals =
      some [.ptr bd (Int64.ofInt (od : Int)), .ptr bs (Int64.ofInt (os_ : Int)), .int .u64 lenBV])
    (hpos : 0 < lenBV.toNat)
    (hlen : bytes.length = lenBV.toNat)
    (hlimD : od + lenBV.toNat ≤ bmd.size)
    (hlimS : os_ + lenBV.toNat < ptrDiffLimit)
    (hrw : bmd.perm = .rw)
    (hdisj : bd ≠ bs ∨ od + lenBV.toNat ≤ os_ ∨ os_ + lenBV.toNat ≤ od)
    (hSt : PCMSt m (BlockInfo bd bmd ∗ Uninit bd od lenBV.toNat ∗ PointsToRaw bs os_ q (bytes.map MemByte.byte) ∗ R) F)
    (hk : ∀ m', PCMSt m' (BlockInfo bd bmd ∗ PointsToRaw bd od Frac.full (bytes.map MemByte.byte) ∗
        PointsToRaw bs os_ q (bytes.map MemByte.byte) ∗ R) F →
      WP prog cfg ext j
        (.running (.expr (.ret (.rval (.ptr bd (Int64.ofInt (od : Int))) (.ptr .void)) fs) ctx []) env blks m' os k) Φ) :
    WP prog cfg ext j s Φ := by
  have hS_pos : 0 < (bytes.map MemByte.byte).length := by simp [hlen, hpos]
  have hRdSt : PCMSt m (PointsToRaw bs os_ q (bytes.map MemByte.byte) ∗ (BlockInfo bd bmd ∗ Uninit bd od lenBV.toNat ∗ R)) F :=
    hSt.conseq (by pcm_cancel)
  have hRd := PCMSt.readBytes hRdSt hS_pos
  simp only [List.length_map, hlen] at hRd
  have hWrSt : PCMSt m (BlockInfo bd bmd ∗ Uninit bd od lenBV.toNat ∗ (PointsToRaw bs os_ q (bytes.map MemByte.byte) ∗ R)) F :=
    hSt.conseq (by pcm_cancel)
  obtain ⟨m1, hWr, hSt1⟩ := PCMSt.writeBytes_uninit hWrSt hrw (by simp [hlen]) hS_pos
  have hbv : BitVec.ofNat 64 lenBV.toNat = lenBV := BitVec.eq_of_toNat_eq (by simp)
  have hDisjBool : Libc.ptrDisjointOrEq bd (Int64.ofInt (od : Int)) bs (Int64.ofInt (os_ : Int)) lenBV.toNat = true := by
    obtain ⟨blkD, hbD, _, _⟩ := writeBytes_len_eq_local hWr
    have hmt : BlockMeta.ofBlock blkD = bmd := by
      have hB : PCMSt m (BlockInfo bd bmd ∗ (Uninit bd od lenBV.toNat ∗ PointsToRaw bs os_ q (bytes.map MemByte.byte) ∗ R)) F :=
        hSt.conseq (by pcm_cancel)
      obtain ⟨_, ⟨hM, hR', hcMR, rfl, rfl, _⟩, hH'⟩ := hB
      exact (hH'.drop_right hcMR).meta_eq (by simp [Heaplet.metaOnly]) hbD
    have hsz : blkD.size = bmd.size := congrArg BlockMeta.size hmt
    have hlimD' : od < ptrDiffLimit := by have := blkD.sizeLt; omega
    have hod : (Int64.ofInt (od : Int)).toInt = (od : Int) := int64_ofNat_toInt hlimD'
    have hos : (Int64.ofInt (os_ : Int)).toInt = (os_ : Int) := int64_ofNat_toInt (by omega)
    unfold Libc.ptrDisjointOrEq
    rw [hod, hos]
    rcases hdisj with hne | h1 | h2
    · simp [bne_iff_ne, hne]
    · simp [show (od : Int) + (lenBV.toNat : Int) ≤ (os_ : Int) by omega]
    · simp [show (os_ : Int) + (lenBV.toNat : Int) ≤ (od : Int) by omega]
  refine WP.of_call_ext hd hnfn hsig hco (fun hbad => ?_) (fun rv m' os' hok => ?_)
  · rw [hext] at hbad
    exact hbad ⟨.ptr bd (Int64.ofInt (od : Int)), m1, os,
      hbv ▸ Libc.ExtOk.memcpy_ok bd bs (Int64.ofInt (od : Int)) (Int64.ofInt (os_ : Int))
        lenBV.toNat (bytes.map MemByte.byte) m m1 os hDisjBool hRd hWr⟩
  · rw [hext] at hok
    obtain ⟨rfl, rfl, kLen, rawBytes, hkBv, hRd', hWr'⟩ := extOk_memcpy_inv_local hok
    obtain ⟨blkD, hbD, _, hhiD⟩ := writeBytes_len_eq_local hWr'
    have hlt64 : kLen < 2 ^ 64 := by
      have := blkD.sizeLt
      rw [ptrDiffLimit_val] at this
      have hlenRaw : rawBytes.length = kLen := by
        unfold Mem.readBytes at hRd'
        cases hbs : m.blocks bs with
        | none => simp [hbs] at hRd'
        | some blkS =>
          simp only [hbs, bind, Option.bind] at hRd'
          cases hin : Mem.inBounds blkS (Int64.ofInt (os_ : Int)) kLen with
          | false => simp [hin, guard, Alternative.failure] at hRd'
          | true =>
            simp only [hin, guard_true, pure, Pure.pure, Option.some.injEq] at hRd'
            subst hRd'; simp
      omega
    have hkEq : kLen = lenBV.toNat := by
      have h1 := congrArg BitVec.toNat hkBv
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] using h1
    subst hkEq
    rw [hRd, Option.some.injEq] at hRd'; subst hRd'
    rw [hWr, Option.some.injEq] at hWr'; subst hWr'
    exact hk m1 (hSt1.conseq (by pcm_cancel))

def putUint16Spec : PCMFnSpec where
  paramTys := helperTU_fn_nghttp2_put_uint16be.params.map (·.ty)
  retTy := .void
  ghost := BlockId × Nat × BlockMeta × BitVec 16
  pre := fun g args =>
    let (bd, od, bmd, v) := g
    ⌜args = [.ptr bd (Int64.ofInt (od : Int)), .int .u16 v] ∧ od + 2 ≤ bmd.size ∧ bmd.perm = .rw⌝ ∗
    BlockInfo bd bmd ∗ Uninit bd od 2
  post := fun g _ rv =>
    let (bd, od, bmd, _) := g
    ⌜rv = .void⌝ ∗ BlockInfo bd bmd ∗
    pexists fun bs : List UInt8 => ⌜bs.length = 2⌝ ∗ PointsToRaw bd od Frac.full (bs.map MemByte.byte)

theorem linked_fns_put16 :
    linked.fns "nghttp2_put_uint16be" = some helperTU_fn_nghttp2_put_uint16be :=
  linked_fns_helper (by decide) (by decide) rfl
theorem linked_proto_put16 :
    linked.fnProtos "nghttp2_put_uint16be" = some (.void, [.ptr u8Td, u16Td], false) :=
  linked_protos_frame (by decide) rfl
private theorem linked_proto_bswap16 :
    linked.fnProtos "__bswap_16" = some (helperTU_fn___bswap_16.retTy, helperTU_fn___bswap_16.params.map (·.ty), false) :=
  linked_protos_helper (by decide) rfl
theorem linked_proto_memcpy :
    linked.fnProtos "memcpy" = some (.ptr .void, [.ptr .void, .ptr (.const_ .void), sizeTd], false) :=
  linked_protos_hdHuff (by decide) rfl
theorem linked_proto_memcmp :
    linked.fnProtos "memcmp" = some (.int .i32, [.ptr (.const_ .void), .ptr (.const_ .void), sizeTd], false) :=
  linked_protos_frame (by decide) rfl

theorem put_uint16be_body {prog : Prog} {n : Nat}
    (hfnBswap : prog.fns "__bswap_16" = some helperTU_fn___bswap_16)
    (hfnMc : prog.fns "memcpy" = none)
    (hpBswap : prog.fnProtos "__bswap_16" = some (helperTU_fn___bswap_16.retTy, helperTU_fn___bswap_16.params.map (·.ty), false))
    (hpMc : prog.fnProtos "memcpy" = some (.ptr .void, [.ptr .void, .ptr (.const_ .void), sizeTd], false))
    (heBswap : enumConst? prog.tags "__bswap_16" = none)
    (heMc : enumConst? prog.tags "memcpy" = none)
    (hgBswap : (prog.fnStatics "nghttp2_put_uint16be" ++ prog.globalEnv).lookup "__bswap_16" = none)
    (hgMc : (prog.fnStatics "nghttp2_put_uint16be" ++ prog.globalEnv).lookup "memcpy" = none) :
    PCMBodyValid prog strict memExt n "nghttp2_put_uint16be"
      helperTU_fn_nghttp2_put_uint16be putUint16Spec := by
  pcm_enter
  rcases _g with ⟨bd, od, bmd, v⟩
  dsimp only [putUint16Spec] at _hSt hk ⊢
  obtain ⟨⟨hargs, hlim, hrw⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt
  injection hargs with ha0 ht0; injection ht0 with ha1 _
  subst ha0; cases ha1
  have _hSt := hSt0; clear hSt0
  pcm_steps
  have hBswap : PCMFnValid prog strict memExt n "__bswap_16" bswap16Spec :=
    PCMBodyValid.to_fnValid hfnBswap ⟨rfl, rfl, rfl⟩ (fun i => bswap16_body (n := i)) n
  refine WP.call_args_pcm () hBswap rfl (coerceCallArgs_cons (by pcm_cast) coerceCallArgs_nil)
    (_hSt.conseq (psep_emp_left _).mpr) trivial ?_
  intro rv m1 os1 hPost1 _
  obtain ⟨⟨w, rfl⟩, hSt1⟩ := hPost1.elim_pure_left
  clear _hSt
  have _hSt := hSt1; clear hSt1
  pcm_steps
  have hUnp := _hSt.conseq (psep_mono_left (stackSlot_int_to_raw (ty := u16Td) (k := .u16) rfl
    (by simp [sizeofTy, u16Td, IntKind.bytes, IntKind.bits])))
  obtain ⟨bmx, hSt2⟩ := (hUnp.conseq (psep_exists_left _ _).mp).elim_exists
  obtain ⟨bs, hSt3⟩ := (hSt2.conseq (psep_exists_left _ _).mp).elim_exists
  obtain ⟨⟨_, hbsLen⟩, hSt4⟩ := (hSt3.conseq (psep_assoc _ _ _).mp).elim_pure_left
  rw [show IntKind.u16.bytes = 2 from rfl] at hbsLen hSt4
  have hDisj : bd ≠ _bid ∨ od + 2 ≤ 0 ∨ 0 + 2 ≤ od := by
    have hd := disjoint_of_uninit_raw (n1 := 2) (by decide) (by simp [hbsLen])
      ((hSt4.conseq (by pcm_frame : _ ⊢ (Uninit bd od 2 ∗ PointsToRaw _bid 0 Frac.full (bs.map MemByte.byte)) ∗ _)).conseq (psep_assoc _ _ _).mp)
    simpa [hbsLen] using hd
  have hcoMc : coerceCallArgs _mLocal [.ptr .void, .ptr (.const_ .void), sizeTd] false
      [(.ptr bd (Int64.ofInt (od : Int)), .ptr u8Td), (.ptr _bid 0, .ptr u16Td), (.int .u64 2#64, .int .u64)] =
      some [.ptr bd (Int64.ofInt (od : Int)), .ptr _bid 0, .int .u64 2#64] :=
    coerceCallArgs_cons rfl (coerceCallArgs_cons rfl (coerceCallArgs_cons (by pcm_cast) coerceCallArgs_nil))
  refine pcmMemcpy_sizeT_valid (q := Frac.full) hfnMc memExt_memcpy
    rfl rfl hcoMc (by decide) hbsLen hlim (by decide) hrw hDisj
    ((hSt4.conseq (by pcm_frame : _ ⊢ (BlockInfo bd bmd ∗ Uninit bd od 2 ∗ PointsToRaw _bid 0 Frac.full (bs.map MemByte.byte)) ∗ _)).conseq
      ((psep_assoc _ _ _).mp.trans (psep_mono_right (psep_assoc _ _ _).mp))) ?_
  intro m2 hSt5
  have hFree1 := PCMSt.freeStack ((hSt5.conseq (by pcm_frame : _ ⊢
    (Dealloc _bid 2 .stack ∗ PointsToRaw _bid 0 Frac.full (bs.map MemByte.byte)) ∗ _)).conseq (psep_assoc _ _ _).mp) (by simp [hbsLen])
  have hFree2 := PCMSt.free_stackSlot (hFree1.conseq (by pcm_frame : _ ⊢ StackSlot prog.tags _b u16Td _ ∗ _))
  have hFree3 := PCMSt.free_stackSlot (hFree2.conseq (by pcm_frame : _ ⊢ StackSlot prog.tags _ (.ptr u8Td) _ ∗ _))
  repeat (refine WP.of_det rfl ?_)
  refine hk .void _ _ ?_ trivial
  have hfs2 : ∀ (m : Mem) (a b : BlockId), m.freeStack [a, b] = (m.freeStack [a]).freeStack [b] :=
    fun m a b => SepLogic.PCM.freeStack_cons m a [b]
  try rw [hfs2]
  exact (hFree3.conseq (by pcm_cancel : _ ⊢ BlockInfo _bid bmx ∗
    (BlockInfo bd bmd ∗ PointsToRaw bd od Frac.full (bs.map MemByte.byte)))).drop_left.conseq
    (psep_pure_intro_left rfl (psep_mono_right (pexists_intro bs (psep_pure_intro_left hbsLen (Entails.refl _)))))

theorem put_uint16be_fnValid {n : Nat} :
    PCMFnValid linked strict memExt n "nghttp2_put_uint16be" putUint16Spec :=
  PCMBodyValid.to_fnValid linked_fns_put16 ⟨rfl, rfl, rfl⟩
    (fun i => put_uint16be_body (n := i) linked_fns_bswap16 linked_fns_memcpy_none
      linked_proto_bswap16 linked_proto_memcpy linked_enum_bswap16 linked_enum_memcpy (by rw [linked_scope]; rfl) (by rw [linked_scope]; rfl)) n

theorem put_uint16be_call {m0 m : Mem} {os : OSState} {args : List Val}
    (kept : GlobalsKept 0 m0 m)
    (hlen : args.length = 2)
    (hty : ∀ ty a, (ty, a) ∈ [.ptr u8Td, u16Td].zip args → ValHasCTy ty a)
    (hpre : match args with | [buf, _] => Writable m buf 2 ∧ DisjointFrom buf (LibGlobals 0 m0) | _ => False) :
    ∃ s, callState linked versionEnv m os "nghttp2_put_uint16be" args = some s ∧
      Safe linked strict Libc.ExtStep s ∧
      TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy .void rv ∧
        (match args with | [buf, _] => Readable m' buf 2 | _ => False) ∧
        FramePreserved m m' (writes [args.head!]) ∧
        GlobalsKept 0 m0 m' := by
  rcases args with _ | ⟨buf, _ | ⟨nv, _ | _⟩⟩ <;> try cases hlen
  obtain ⟨v, rfl⟩ : ∃ v, nv = .int .u16 v := by
    simpa [ValHasCTy, u16Td, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
  obtain ⟨hw, hdisj⟩ := hpre
  obtain ⟨bd, od, blkd, rfl, hbd, hrw, hhid, hlimd, hsPre⟩ := of_frameHalf_writable hw
  have hco := coerceCallArgs_of_typed (m := m) (tys := [.ptr u8Td, u16Td]) (by decide) rfl hty
  have hcal : ∀ sym, (sym == "__bswap_16" || sym == "memcpy") = true →
      CalleeTerminates linked strict Libc.ExtStep sym := by
    intro sym hs; simp only [Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with rfl | rfl
    · exact calleeTerminates_internal (fun _ => false) linked_fns_bswap16 (by decide)
        (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    · exact calleeTerminates_libc_ext linked_fns_memcpy_none
  have henum : ∀ sym, (sym == "__bswap_16" || sym == "memcpy") = true → enumConst? linked.tags sym = none := by
    intro sym hs; simp only [Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with rfl | rfl
    · exact linked_enum_bswap16
    · exact linked_enum_memcpy
  have hgenv : envOk (fun sym => sym == "__bswap_16" || sym == "memcpy")
      (linked.fnStatics "nghttp2_put_uint16be" ++ linked.globalEnv) := by
    intro sym hs; simp only [Bool.or_eq_true, beq_iff_eq] at hs; rcases hs with rfl | rfl <;> rw [linked_scope] <;> rfl
  obtain ⟨s, hs, hsafe, hterm, hres⟩ :=
    bridge_call_void (prog := linked) (cfg := strict) (extSyms := memExtSyms)
      (fn := helperTU_fn_nghttp2_put_uint16be) (S := putUint16Spec)
      (args := [.ptr bd (Int64.ofInt (od : Int)), .int .u16 v])
      (g := (bd, od, BlockMeta.ofBlock blkd, v)) (allowed := writes [.ptr bd (Int64.ofInt (od : Int))])
      (fun sym => sym == "__bswap_16" || sym == "memcpy")
      linked_fns_put16 linked_proto_put16 hco rfl memExt_oob (memExt_newBlocksOk _) (by decide) (by decide) hgenv henum hcal
      (fun n => put_uint16be_fnValid (n := n))
      (hsPre.intro_pure_left ⟨rfl, hhid, hrw⟩) trivial
      (Post := fun _ m' _ => Readable m' (.ptr bd (Int64.ofInt (od : Int))) 2)
      (fun rv m' _ hSt' _ => by
        obtain ⟨rfl, h1⟩ := hSt'.elim_pure_left
        obtain ⟨bs, h2⟩ := (h1.conseq (psep_exists_right _ _).mp).elim_exists
        obtain ⟨hbsLen, h3⟩ := (h2.conseq (psep_left_comm _ _ _).mp).elim_pure_left
        have hRd : Readable m' (.ptr bd (Int64.ofInt (od : Int))) 2 := by
          have := readable_of_pointsToRaw_pos (by omega : 0 < bs.length) (h3.conseq (psep_comm _ _).mp)
          rwa [hbsLen] at this
        exact ⟨hSt', hRd⟩)
  exact ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => by
    obtain ⟨rfl, _, hRd, hfr⟩ := hres rv m' os' hstar
    have hdisjW : ∀ b, writes [.ptr bd (Int64.ofInt (od : Int))] b → ¬ LibGlobals 0 m0 b := by
      intro b ⟨p, hp, hpb⟩
      simp only [List.mem_singleton] at hp; subst hp
      exact hdisj b hpb
    exact ⟨rfl, hRd, hfr, globalsKept_of_framePreserved kept hdisjW hfr⟩⟩

/-- Reusable `PCMFnSpec` for `nghttp2_put_uint32be(uint8_t *buf, uint32_t n)`. -/
def putUint32Spec : PCMFnSpec where
  paramTys := helperTU_fn_nghttp2_put_uint32be.params.map (·.ty)
  retTy := .void
  ghost := BlockId × Nat × BlockMeta × BitVec 32
  pre := fun g args =>
    let (bd, od, bmd, v) := g
    ⌜args = [.ptr bd (Int64.ofInt (od : Int)), .int .u32 v] ∧ od + 4 ≤ bmd.size ∧ bmd.perm = .rw⌝ ∗
    BlockInfo bd bmd ∗ Uninit bd od 4
  post := fun g _ rv =>
    let (bd, od, bmd, _) := g
    ⌜rv = .void⌝ ∗ BlockInfo bd bmd ∗
    pexists fun bs : List UInt8 => ⌜bs.length = 4⌝ ∗ PointsToRaw bd od Frac.full (bs.map MemByte.byte)

theorem linked_fns_put32 :
    linked.fns "nghttp2_put_uint32be" = some helperTU_fn_nghttp2_put_uint32be :=
  linked_fns_helper (by decide) (by decide) rfl
theorem linked_proto_put32 :
    linked.fnProtos "nghttp2_put_uint32be" = some (.void, [.ptr u8Td, u32Td], false) :=
  linked_protos_frame (by decide) rfl

theorem put_uint32be_body {prog : Prog} {n : Nat}
    (hfnBswap : prog.fns helperBswap32Name = some helperBswap32)
    (hfnMc : prog.fns "memcpy" = none)
    (hpBswap : prog.fnProtos helperBswap32Name = some (helperBswap32.retTy, helperBswap32.params.map (·.ty), false))
    (hpMc : prog.fnProtos "memcpy" = some (.ptr .void, [.ptr .void, .ptr (.const_ .void), sizeTd], false))
    (heMc : enumConst? prog.tags "memcpy" = none)
    (hgBswap : (prog.fnStatics "nghttp2_put_uint32be" ++ prog.globalEnv).lookup "__bswap_32" = some (21, .typedef helperBswap32Name .void))
    (hgMc : (prog.fnStatics "nghttp2_put_uint32be" ++ prog.globalEnv).lookup "memcpy" = none) :
    PCMBodyValid prog strict memExt n "nghttp2_put_uint32be"
      helperTU_fn_nghttp2_put_uint32be putUint32Spec := by
  pcm_enter
  rcases _g with ⟨bd, od, bmd, v⟩
  dsimp only [putUint32Spec] at _hSt hk ⊢
  obtain ⟨⟨hargs, hlim, hrw⟩, hSt0⟩ := _hSt.elim_pure_sep_right
  clear _hSt
  injection hargs with ha0 ht0; injection ht0 with ha1 _
  subst ha0; cases ha1
  have _hSt := hSt0; clear hSt0
  pcm_steps
  refine WP.of_exprPure (stepExpr_var_bindingFn (x := "__bswap_32")
    (ty := .typedef helperBswap32Name .void) (b := 21)
    (v := .fnPtr helperBswap32Name) (ft := .fnPtr helperBswap32.retTy (helperBswap32.params.map (·.ty)) false)
    (by pcm_lookup)
    (by simp only [bindingFn?, show helperBswap32Name.startsWith "#" = true by simp [helperBswap32Name],
                   ↓reduceIte, hpBswap, Option.map_some])) ?_
  pcm_steps
  have hBswap : PCMFnValid prog strict memExt n helperBswap32Name bswap32Spec :=
    PCMBodyValid.to_fnValid hfnBswap ⟨rfl, rfl, rfl⟩ (fun i => helper_bswap32_body (n := i)) n
  refine WP.call_args_pcm () hBswap rfl (coerceCallArgs_cons (by pcm_cast) coerceCallArgs_nil)
    (_hSt.conseq (psep_emp_left _).mpr) trivial ?_
  intro rv m1 os1 hPost1 _
  obtain ⟨⟨w, rfl⟩, hSt1⟩ := hPost1.elim_pure_left
  clear _hSt
  have _hSt := hSt1; clear hSt1
  pcm_steps
  have hUnp := _hSt.conseq (psep_mono_left (stackSlot_int_to_raw (ty := u32Td) (k := .u32) rfl
    (by simp [sizeofTy, u32Td, IntKind.bytes, IntKind.bits])))
  obtain ⟨bmx, hSt2⟩ := (hUnp.conseq (psep_exists_left _ _).mp).elim_exists
  obtain ⟨bs, hSt3⟩ := (hSt2.conseq (psep_exists_left _ _).mp).elim_exists
  obtain ⟨⟨_, hbsLen⟩, hSt4⟩ := (hSt3.conseq (psep_assoc _ _ _).mp).elim_pure_left
  rw [show IntKind.u32.bytes = 4 from rfl] at hbsLen hSt4
  have hDisj : bd ≠ _bid ∨ od + 4 ≤ 0 ∨ 0 + 4 ≤ od := by
    have hd := disjoint_of_uninit_raw (n1 := 4) (by decide) (by simp [hbsLen])
      ((hSt4.conseq (by pcm_frame : _ ⊢ (Uninit bd od 4 ∗ PointsToRaw _bid 0 Frac.full (bs.map MemByte.byte)) ∗ _)).conseq (psep_assoc _ _ _).mp)
    simpa [hbsLen] using hd
  have hcoMc : coerceCallArgs _mLocal [.ptr .void, .ptr (.const_ .void), sizeTd] false
      [(.ptr bd (Int64.ofInt (od : Int)), .ptr u8Td), (.ptr _bid 0, .ptr u32Td), (.int .u64 4#64, .int .u64)] =
      some [.ptr bd (Int64.ofInt (od : Int)), .ptr _bid 0, .int .u64 4#64] :=
    coerceCallArgs_cons rfl (coerceCallArgs_cons rfl (coerceCallArgs_cons (by pcm_cast) coerceCallArgs_nil))
  refine pcmMemcpy_sizeT_valid (q := Frac.full) hfnMc memExt_memcpy
    rfl rfl hcoMc (by decide) hbsLen hlim (by decide) hrw hDisj
    ((hSt4.conseq (by pcm_frame : _ ⊢ (BlockInfo bd bmd ∗ Uninit bd od 4 ∗ PointsToRaw _bid 0 Frac.full (bs.map MemByte.byte)) ∗ _)).conseq
      ((psep_assoc _ _ _).mp.trans (psep_mono_right (psep_assoc _ _ _).mp))) ?_
  intro m2 hSt5
  have hFree1 := PCMSt.freeStack ((hSt5.conseq (by pcm_frame : _ ⊢
    (Dealloc _bid 4 .stack ∗ PointsToRaw _bid 0 Frac.full (bs.map MemByte.byte)) ∗ _)).conseq (psep_assoc _ _ _).mp) (by simp [hbsLen])
  have hFree2 := PCMSt.free_stackSlot (hFree1.conseq (by pcm_frame : _ ⊢ StackSlot prog.tags _b u32Td _ ∗ _))
  have hFree3 := PCMSt.free_stackSlot (hFree2.conseq (by pcm_frame : _ ⊢ StackSlot prog.tags _ (.ptr u8Td) _ ∗ _))
  repeat (refine WP.of_det rfl ?_)
  refine hk .void _ _ ?_ trivial
  have hfs2 : ∀ (m : Mem) (a b : BlockId), m.freeStack [a, b] = (m.freeStack [a]).freeStack [b] :=
    fun m a b => SepLogic.PCM.freeStack_cons m a [b]
  try rw [hfs2]
  exact (hFree3.conseq (by pcm_cancel : _ ⊢ BlockInfo _bid bmx ∗
    (BlockInfo bd bmd ∗ PointsToRaw bd od Frac.full (bs.map MemByte.byte)))).drop_left.conseq
    (psep_pure_intro_left rfl (psep_mono_right (pexists_intro bs (psep_pure_intro_left hbsLen (Entails.refl _)))))

theorem put_uint32be_fnValid {n : Nat} :
    PCMFnValid linked strict memExt n "nghttp2_put_uint32be" putUint32Spec :=
  PCMBodyValid.to_fnValid linked_fns_put32 ⟨rfl, rfl, rfl⟩
    (fun i => put_uint32be_body (n := i) linked_fns_helper_bswap32 linked_fns_memcpy_none
      linked_proto_helper_bswap32 linked_proto_memcpy linked_enum_memcpy (by rw [linked_scope]; rfl) (by rw [linked_scope]; rfl)) n

theorem put_uint32be_call {m0 m : Mem} {os : OSState} {args : List Val}
    (kept : GlobalsKept 0 m0 m)
    (hlen : args.length = 2)
    (hty : ∀ ty a, (ty, a) ∈ [.ptr u8Td, u32Td].zip args → ValHasCTy ty a)
    (hpre : match args with | [buf, _] => Writable m buf 4 ∧ DisjointFrom buf (LibGlobals 0 m0) | _ => False) :
    ∃ s, callState linked versionEnv m os "nghttp2_put_uint32be" args = some s ∧
      Safe linked strict Libc.ExtStep s ∧
      TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy .void rv ∧
        (match args with | [buf, _] => Readable m' buf 4 | _ => False) ∧
        FramePreserved m m' (writes [args.head!]) ∧
        GlobalsKept 0 m0 m' := by
  rcases args with _ | ⟨buf, _ | ⟨nv, _ | _⟩⟩ <;> try cases hlen
  obtain ⟨v, rfl⟩ : ∃ v, nv = .int .u32 v := by
    simpa [ValHasCTy, u32Td, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
  obtain ⟨hw, hdisj⟩ := hpre
  obtain ⟨bd, od, blkd, rfl, hbd, hrw, hhid, hlimd, hsPre⟩ := of_frameHalf_writable hw
  have hco := coerceCallArgs_of_typed (m := m) (tys := [.ptr u8Td, u32Td]) (by decide) rfl hty
  obtain ⟨s, hs, hsafe, hterm, hres⟩ :=
    bridge_call_void_bindings (prog := linked) (cfg := strict) (extSyms := memExtSyms)
      (fn := helperTU_fn_nghttp2_put_uint32be) (S := putUint32Spec)
      (args := [.ptr bd (Int64.ofInt (od : Int)), .int .u32 v])
      (g := (bd, od, BlockMeta.ofBlock blkd, v)) (allowed := writes [.ptr bd (Int64.ofInt (od : Int))])
      bswap32Callee
      linked_fns_put32 linked_proto_put32 hco rfl memExt_oob (memExt_newBlocksOk _) (by decide) (by decide) (bswap32_bindings (by rw [linked_scope]; rfl) (by rw [linked_scope]; rfl) (by rw [linked_scope]; rfl)) bswap32Callee_enum bswap32Callee_terminates
      (fun n => put_uint32be_fnValid (n := n))
      (hsPre.intro_pure_left ⟨rfl, hhid, hrw⟩) trivial
      (Post := fun _ m' _ => Readable m' (.ptr bd (Int64.ofInt (od : Int))) 4)
      (fun rv m' _ hSt' _ => by
        obtain ⟨rfl, h1⟩ := hSt'.elim_pure_left
        obtain ⟨bs, h2⟩ := (h1.conseq (psep_exists_right _ _).mp).elim_exists
        obtain ⟨hbsLen, h3⟩ := (h2.conseq (psep_left_comm _ _ _).mp).elim_pure_left
        have hRd : Readable m' (.ptr bd (Int64.ofInt (od : Int))) 4 := by
          have := readable_of_pointsToRaw_pos (by omega : 0 < bs.length) (h3.conseq (psep_comm _ _).mp)
          rwa [hbsLen] at this
        exact ⟨hSt', hRd⟩)
  exact ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => by
    obtain ⟨rfl, _, hRd, hfr⟩ := hres rv m' os' hstar
    have hdisjW : ∀ b, writes [.ptr bd (Int64.ofInt (od : Int))] b → ¬ LibGlobals 0 m0 b := by
      intro b ⟨p, hp, hpb⟩
      simp only [List.mem_singleton] at hp; subst hp
      exact hdisj b hpb
    exact ⟨rfl, hRd, hfr, globalsKept_of_framePreserved kept hdisjW hfr⟩⟩

/-- Reusable `PCMFnSpec` for `nghttp2_get_uint16(const uint8_t *data)`. -/
def getUint16Spec : PCMFnSpec where
  paramTys := helperTU_fn_nghttp2_get_uint16.params.map (·.ty)
  retTy := u16Td
  ghost := BlockId × Nat × Frac × List UInt8
  pre := fun g args =>
    let (bs, os_, q, bytes) := g
    ⌜args = [.ptr bs (Int64.ofInt (os_ : Int))] ∧ bytes.length = 2 ∧ os_ + 2 < ptrDiffLimit⌝ ∗
    PointsToRaw bs os_ q (bytes.map MemByte.byte)
  post := fun g _ rv =>
    let (bs, os_, q, bytes) := g
    ⌜∃ v : BitVec 16, rv = .int .u16 v⌝ ∗ PointsToRaw bs os_ q (bytes.map MemByte.byte)

theorem linked_fns_get16 :
    linked.fns "nghttp2_get_uint16" = some helperTU_fn_nghttp2_get_uint16 :=
  linked_fns_helper (by decide) (by decide) rfl
theorem linked_proto_get16 :
    linked.fnProtos "nghttp2_get_uint16" = some (u16Td, [.ptr (.const_ u8Td)], false) :=
  linked_protos_frame (by decide) rfl

theorem get_uint16_body {prog : Prog} {n : Nat}
    (hfnBswap : prog.fns "__bswap_16" = some helperTU_fn___bswap_16)
    (hfnMc : prog.fns "memcpy" = none)
    (hpBswap : prog.fnProtos "__bswap_16" = some (helperTU_fn___bswap_16.retTy, helperTU_fn___bswap_16.params.map (·.ty), false))
    (hpMc : prog.fnProtos "memcpy" = some (.ptr .void, [.ptr .void, .ptr (.const_ .void), sizeTd], false))
    (heBswap : enumConst? prog.tags "__bswap_16" = none)
    (heMc : enumConst? prog.tags "memcpy" = none)
    (hgBswap : (prog.fnStatics "nghttp2_get_uint16" ++ prog.globalEnv).lookup "__bswap_16" = none)
    (hgMc : (prog.fnStatics "nghttp2_get_uint16" ++ prog.globalEnv).lookup "memcpy" = none) :
    PCMBodyValid prog strict memExt n "nghttp2_get_uint16"
      helperTU_fn_nghttp2_get_uint16 getUint16Spec := by
  pcm_enter
  rcases _g with ⟨bs, os_, q, bytes⟩
  obtain ⟨⟨hargs, hlen, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha0 _; subst ha0
  pcm_steps
  obtain ⟨bmn, hSt1⟩ := (_hSt.conseq (psep_exists_left _ _).mp).elim_exists
  obtain ⟨⟨hrwn, hkndn, hszn, haln, _⟩, hSt2⟩ := (hSt1.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hsz2 : bmn.size = 2 := by
    rw [hszn]; simp [sizeofTy, IntKind.bytes, IntKind.bits]
  rw [hsz2] at hSt2
  have hDisj : _bid ≠ bs ∨ 0 + 2 ≤ os_ ∨ os_ + 2 ≤ 0 := by
    have hd := disjoint_of_uninit_raw (by omega) (by simp [hlen])
      (hSt2.conseq (by pcm_cancel : _ ⊢ Uninit _bid 0 2 ∗ PointsToRaw bs os_ q (bytes.map MemByte.byte) ∗
        (Dealloc _bid 2 .stack ∗ BlockInfo _bid bmn ∗
          StackSlot prog.tags _b (.ptr (.const_ u8Td)) (.ptr bs (Int64.ofInt (os_ : Int))))))
    simpa [hlen] using hd
  have hcoMc : coerceCallArgs _mLocal [.ptr .void, .ptr (.const_ .void), sizeTd] false
      [(.ptr _bid 0, .ptr u16Td), (.ptr bs (Int64.ofInt (os_ : Int)), .ptr (.const_ u8Td)), (.int .u64 2#64, .int .u64)] =
      some [.ptr _bid 0, .ptr bs (Int64.ofInt (os_ : Int)), .int .u64 2#64] :=
    coerceCallArgs_cons rfl (coerceCallArgs_cons rfl (coerceCallArgs_cons (by pcm_cast) coerceCallArgs_nil))
  refine pcmMemcpy_sizeT_valid hfnMc memExt_memcpy
    rfl rfl hcoMc (by decide) hlen (by rw [hsz2]; decide) hlim hrwn hDisj
    (hSt2.conseq (by pcm_cancel : _ ⊢ BlockInfo _bid bmn ∗ Uninit _bid 0 2 ∗
      PointsToRaw bs os_ q (bytes.map MemByte.byte) ∗
      (Dealloc _bid 2 .stack ∗ StackSlot prog.tags _b (.ptr (.const_ u8Td)) (.ptr bs (Int64.ofInt (os_ : Int)))))) ?_
  intro m1 hSt3
  obtain ⟨v16, hvEnc⟩ := bytes2_to_u16 hlen
  have hSz16 : sizeofTy prog.tags u16Td = 2 := by simp [sizeofTy, u16Td, IntKind.bytes, IntKind.bits]
  have hToSlot : Dealloc _bid 2 .stack ∗ BlockInfo _bid bmn ∗ PointsToRaw _bid 0 Frac.full (bytes.map MemByte.byte) ⊢
      StackSlot prog.tags _bid u16Td (.int .u16 v16) := by
    have hPt : BlockInfo _bid bmn ∗ PointsToRaw _bid 0 Frac.full (bytes.map MemByte.byte) ⊢
        PointsTo prog.tags _bid 0 Frac.full u16Td.stripConst (.int .u16 v16) :=
      PointsTo_of_raw (ty := u16Td.stripConst) hvEnc (by rw [alignofTy_stripConst]; simpa using haln)
        (by simp [hlen, hsz2])
    refine pexists_intro bmn (psep_pure_intro_left ⟨hrwn, hkndn, by omega, by omega⟩ ?_)
    rw [hsz2]
    calc Dealloc _bid 2 .stack ∗ BlockInfo _bid bmn ∗ PointsToRaw _bid 0 Frac.full (bytes.map MemByte.byte)
        ⊢ Dealloc _bid 2 .stack ∗ (BlockInfo _bid bmn ∗ BlockInfo _bid bmn) ∗ PointsToRaw _bid 0 Frac.full (bytes.map MemByte.byte) :=
          psep_mono_right (psep_mono_left (BlockInfo_dup_equiv _bid bmn).mpr)
      _ ⊢ Dealloc _bid 2 .stack ∗ BlockInfo _bid bmn ∗ (BlockInfo _bid bmn ∗ PointsToRaw _bid 0 Frac.full (bytes.map MemByte.byte)) := by pcm_cancel
      _ ⊢ Dealloc _bid 2 .stack ∗ BlockInfo _bid bmn ∗ PointsTo prog.tags _bid 0 Frac.full u16Td.stripConst (.int .u16 v16) :=
          psep_mono_right (psep_mono_right hPt)
  have hSt4 : PCMSt m1 (StackSlot prog.tags _bid u16Td (.int .u16 v16) ∗
      StackSlot prog.tags _b (.ptr (.const_ u8Td)) (.ptr bs (Int64.ofInt (os_ : Int))) ∗
      PointsToRaw bs os_ q (bytes.map MemByte.byte)) _F :=
    (hSt3.conseq (by pcm_cancel : _ ⊢ (Dealloc _bid 2 .stack ∗ BlockInfo _bid bmn ∗ PointsToRaw _bid 0 Frac.full (bytes.map MemByte.byte)) ∗
      StackSlot prog.tags _b (.ptr (.const_ u8Td)) (.ptr bs (Int64.ofInt (os_ : Int))) ∗
      PointsToRaw bs os_ q (bytes.map MemByte.byte))).conseq
      (psep_mono_left hToSlot)
  pcm_steps
  have hBswap : PCMFnValid prog strict memExt n "__bswap_16" bswap16Spec :=
    PCMBodyValid.to_fnValid hfnBswap ⟨rfl, rfl, rfl⟩ (fun i => bswap16_body (n := i)) n
  refine WP.call_args_pcm () hBswap rfl (coerceCallArgs_cons (by pcm_cast) coerceCallArgs_nil)
    (hSt4.conseq (psep_emp_left _).mpr) trivial ?_
  intro rv m2 os2 hPost2 _
  obtain ⟨⟨w, rfl⟩, hSt5⟩ := hPost2.elim_pure_left
  pcm_steps

theorem get_uint16_fnValid {n : Nat} :
    PCMFnValid linked strict memExt n "nghttp2_get_uint16" getUint16Spec :=
  PCMBodyValid.to_fnValid linked_fns_get16 ⟨rfl, rfl, rfl⟩
    (fun i => get_uint16_body (n := i) linked_fns_bswap16 linked_fns_memcpy_none
      linked_proto_bswap16 linked_proto_memcpy linked_enum_bswap16 linked_enum_memcpy (by rw [linked_scope]; rfl) (by rw [linked_scope]; rfl)) n

theorem get_uint16_call {m0 m : Mem} {os : OSState} {args : List Val}
    (kept : GlobalsKept 0 m0 m)
    (hlen : args.length = 1)
    (hty : ∀ ty a, (ty, a) ∈ [.ptr (.const_ u8Td)].zip args → ValHasCTy ty a)
    (hpre : match args with | [data] => Readable m data 2 | _ => False) :
    ∃ s, callState linked versionEnv m os "nghttp2_get_uint16" args = some s ∧
      Safe linked strict Libc.ExtStep s ∧
      TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy u16Td rv ∧
        FramePreserved m m' (fun _ => False) ∧
        GlobalsKept 0 m0 m' := by
  rcases args with _ | ⟨data, _ | _⟩ <;> try cases hlen
  obtain ⟨bs, os_, blks, bytes, rfl, hbs, hhis, hlims, hlenB, hsRaw⟩ := of_frameHalf_readable_bytes hpre
  have hco := coerceCallArgs_of_typed (m := m) (tys := [.ptr (.const_ u8Td)]) (by decide) rfl hty
  have hcal : ∀ sym, (sym == "__bswap_16" || sym == "memcpy") = true →
      CalleeTerminates linked strict Libc.ExtStep sym := by
    intro sym hs; simp only [Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with rfl | rfl
    · exact calleeTerminates_internal (fun _ => false) linked_fns_bswap16 (by decide)
        (fun _ _ => rfl) (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    · exact calleeTerminates_libc_ext linked_fns_memcpy_none
  have henum : ∀ sym, (sym == "__bswap_16" || sym == "memcpy") = true → enumConst? linked.tags sym = none := by
    intro sym hs; simp only [Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with rfl | rfl
    · exact linked_enum_bswap16
    · exact linked_enum_memcpy
  have hgenv : envOk (fun sym => sym == "__bswap_16" || sym == "memcpy")
      (linked.fnStatics "nghttp2_get_uint16" ++ linked.globalEnv) := by
    intro sym hs; simp only [Bool.or_eq_true, beq_iff_eq] at hs; rcases hs with rfl | rfl <;> rw [linked_scope] <;> rfl
  obtain ⟨s, hs, hsafe, hterm, hres⟩ :=
    bridge_call_nonvoid (prog := linked) (cfg := strict) (extSyms := memExtSyms)
      (fn := helperTU_fn_nghttp2_get_uint16) (S := getUint16Spec)
      (args := [.ptr bs (Int64.ofInt (os_ : Int))]) (g := (bs, os_, q8, bytes))
      (allowed := writes []) (fun sym => sym == "__bswap_16" || sym == "memcpy")
      linked_fns_get16 linked_proto_get16 hco rfl memExt_oob (memExt_newBlocksOk _) (by decide) (by decide) hgenv henum hcal
      (fun n => get_uint16_fnValid (n := n))
      (hsRaw.intro_pure_left ⟨rfl, hlenB, hlims⟩) trivial
      (Post := fun rv _ _ => ValHasCTy u16Td rv)
      (fun rv _ _ hSt' _ => by
        obtain ⟨⟨v, rfl⟩, _⟩ := hSt'.elim_pure_left
        exact ⟨by pcm_cast, ⟨v, rfl⟩⟩)
  exact ⟨s, hs, hsafe, hterm, fun rv m' os' hstar =>
    let ⟨_, hvt, hfr⟩ := hres rv m' os' hstar
    ⟨hvt, framePreserved_false_of_writes_nil hfr, globalsKept_of_writes_nil kept hfr⟩⟩

/-- Reusable `PCMFnSpec` for `nghttp2_get_uint32(const uint8_t *data)`. -/
def getUint32Spec : PCMFnSpec where
  paramTys := helperTU_fn_nghttp2_get_uint32.params.map (·.ty)
  retTy := u32Td
  ghost := BlockId × Nat × Frac × List UInt8
  pre := fun g args =>
    let (bs, os_, q, bytes) := g
    ⌜args = [.ptr bs (Int64.ofInt (os_ : Int))] ∧ bytes.length = 4 ∧ os_ + 4 < ptrDiffLimit⌝ ∗
    PointsToRaw bs os_ q (bytes.map MemByte.byte)
  post := fun g _ rv =>
    let (bs, os_, q, bytes) := g
    ⌜∃ v : BitVec 32, rv = .int .u32 v⌝ ∗ PointsToRaw bs os_ q (bytes.map MemByte.byte)

theorem linked_fns_get32 :
    linked.fns "nghttp2_get_uint32" = some helperTU_fn_nghttp2_get_uint32 :=
  linked_fns_helper (by decide) (by decide) rfl
theorem linked_proto_get32 :
    linked.fnProtos "nghttp2_get_uint32" = some (u32Td, [.ptr (.const_ u8Td)], false) :=
  linked_protos_frame (by decide) rfl

theorem get_uint32_body {prog : Prog} {n : Nat}
    (hfnBswap : prog.fns helperBswap32Name = some helperBswap32)
    (hfnMc : prog.fns "memcpy" = none)
    (hpBswap : prog.fnProtos helperBswap32Name = some (helperBswap32.retTy, helperBswap32.params.map (·.ty), false))
    (hpMc : prog.fnProtos "memcpy" = some (.ptr .void, [.ptr .void, .ptr (.const_ .void), sizeTd], false))
    (heMc : enumConst? prog.tags "memcpy" = none)
    (hgBswap : (prog.fnStatics "nghttp2_get_uint32" ++ prog.globalEnv).lookup "__bswap_32" = some (21, .typedef helperBswap32Name .void))
    (hgMc : (prog.fnStatics "nghttp2_get_uint32" ++ prog.globalEnv).lookup "memcpy" = none) :
    PCMBodyValid prog strict memExt n "nghttp2_get_uint32"
      helperTU_fn_nghttp2_get_uint32 getUint32Spec := by
  pcm_enter
  rcases _g with ⟨bs, os_, q, bytes⟩
  obtain ⟨⟨hargs, hlen, hlim⟩, _hSt⟩ := _hSt.elim_pure_sep_right
  injection hargs with ha0 _; subst ha0
  pcm_steps
  obtain ⟨bmn, hSt1⟩ := (_hSt.conseq (psep_exists_left _ _).mp).elim_exists
  obtain ⟨⟨hrwn, hkndn, hszn, haln, _⟩, hSt2⟩ := (hSt1.conseq (psep_assoc _ _ _).mp).elim_pure_left
  have hsz4 : bmn.size = 4 := by
    rw [hszn]; simp [sizeofTy, IntKind.bytes, IntKind.bits]
  rw [hsz4] at hSt2
  have hDisj : _bid ≠ bs ∨ 0 + 4 ≤ os_ ∨ os_ + 4 ≤ 0 := by
    have hd := disjoint_of_uninit_raw (by omega) (by simp [hlen])
      (hSt2.conseq (by pcm_cancel : _ ⊢ Uninit _bid 0 4 ∗ PointsToRaw bs os_ q (bytes.map MemByte.byte) ∗
        (Dealloc _bid 4 .stack ∗ BlockInfo _bid bmn ∗
          StackSlot prog.tags _b (.ptr (.const_ u8Td)) (.ptr bs (Int64.ofInt (os_ : Int))))))
    simpa [hlen] using hd
  have hcoMc : coerceCallArgs _mLocal [.ptr .void, .ptr (.const_ .void), sizeTd] false
      [(.ptr _bid 0, .ptr u32Td), (.ptr bs (Int64.ofInt (os_ : Int)), .ptr (.const_ u8Td)), (.int .u64 4#64, .int .u64)] =
      some [.ptr _bid 0, .ptr bs (Int64.ofInt (os_ : Int)), .int .u64 4#64] :=
    coerceCallArgs_cons rfl (coerceCallArgs_cons rfl (coerceCallArgs_cons (by pcm_cast) coerceCallArgs_nil))
  refine pcmMemcpy_sizeT_valid hfnMc memExt_memcpy
    rfl rfl hcoMc (by decide) hlen (by rw [hsz4]; decide) hlim hrwn hDisj
    (hSt2.conseq (by pcm_cancel : _ ⊢ BlockInfo _bid bmn ∗ Uninit _bid 0 4 ∗
      PointsToRaw bs os_ q (bytes.map MemByte.byte) ∗
      (Dealloc _bid 4 .stack ∗ StackSlot prog.tags _b (.ptr (.const_ u8Td)) (.ptr bs (Int64.ofInt (os_ : Int)))))) ?_
  intro m1 hSt3
  obtain ⟨v32, hvEnc⟩ := bytes4_to_u32 hlen
  have hSz32 : sizeofTy prog.tags u32Td = 4 := by simp [sizeofTy, u32Td, IntKind.bytes, IntKind.bits]
  have hToSlot : Dealloc _bid 4 .stack ∗ BlockInfo _bid bmn ∗ PointsToRaw _bid 0 Frac.full (bytes.map MemByte.byte) ⊢
      StackSlot prog.tags _bid u32Td (.int .u32 v32) := by
    have hPt : BlockInfo _bid bmn ∗ PointsToRaw _bid 0 Frac.full (bytes.map MemByte.byte) ⊢
        PointsTo prog.tags _bid 0 Frac.full u32Td.stripConst (.int .u32 v32) :=
      PointsTo_of_raw (ty := u32Td.stripConst) hvEnc (by rw [alignofTy_stripConst]; simpa using haln)
        (by simp [hlen, hsz4])
    refine pexists_intro bmn (psep_pure_intro_left ⟨hrwn, hkndn, by omega, by omega⟩ ?_)
    rw [hsz4]
    calc Dealloc _bid 4 .stack ∗ BlockInfo _bid bmn ∗ PointsToRaw _bid 0 Frac.full (bytes.map MemByte.byte)
        ⊢ Dealloc _bid 4 .stack ∗ (BlockInfo _bid bmn ∗ BlockInfo _bid bmn) ∗ PointsToRaw _bid 0 Frac.full (bytes.map MemByte.byte) :=
          psep_mono_right (psep_mono_left (BlockInfo_dup_equiv _bid bmn).mpr)
      _ ⊢ Dealloc _bid 4 .stack ∗ BlockInfo _bid bmn ∗ (BlockInfo _bid bmn ∗ PointsToRaw _bid 0 Frac.full (bytes.map MemByte.byte)) := by pcm_cancel
      _ ⊢ Dealloc _bid 4 .stack ∗ BlockInfo _bid bmn ∗ PointsTo prog.tags _bid 0 Frac.full u32Td.stripConst (.int .u32 v32) :=
          psep_mono_right (psep_mono_right hPt)
  have hSt4 : PCMSt m1 (StackSlot prog.tags _bid u32Td (.int .u32 v32) ∗
      StackSlot prog.tags _b (.ptr (.const_ u8Td)) (.ptr bs (Int64.ofInt (os_ : Int))) ∗
      PointsToRaw bs os_ q (bytes.map MemByte.byte)) _F :=
    (hSt3.conseq (by pcm_cancel : _ ⊢ (Dealloc _bid 4 .stack ∗ BlockInfo _bid bmn ∗ PointsToRaw _bid 0 Frac.full (bytes.map MemByte.byte)) ∗
      StackSlot prog.tags _b (.ptr (.const_ u8Td)) (.ptr bs (Int64.ofInt (os_ : Int))) ∗
      PointsToRaw bs os_ q (bytes.map MemByte.byte))).conseq
      (psep_mono_left hToSlot)
  pcm_steps
  refine WP.of_exprPure (stepExpr_var_bindingFn (x := "__bswap_32")
    (ty := .typedef helperBswap32Name .void) (b := 21)
    (v := .fnPtr helperBswap32Name) (ft := .fnPtr helperBswap32.retTy (helperBswap32.params.map (·.ty)) false)
    (by pcm_lookup)
    (by simp only [bindingFn?, show helperBswap32Name.startsWith "#" = true by simp [helperBswap32Name],
                   ↓reduceIte, hpBswap, Option.map_some])) ?_
  pcm_steps
  have hBswap : PCMFnValid prog strict memExt n helperBswap32Name bswap32Spec :=
    PCMBodyValid.to_fnValid hfnBswap ⟨rfl, rfl, rfl⟩ (fun i => helper_bswap32_body (n := i)) n
  refine WP.call_args_pcm () hBswap rfl (coerceCallArgs_cons (by pcm_cast) coerceCallArgs_nil)
    (hSt4.conseq (psep_emp_left _).mpr) trivial ?_
  intro rv m2 os2 hPost2 _
  obtain ⟨⟨w, rfl⟩, hSt5⟩ := hPost2.elim_pure_left
  pcm_steps

theorem get_uint32_fnValid {n : Nat} :
    PCMFnValid linked strict memExt n "nghttp2_get_uint32" getUint32Spec :=
  PCMBodyValid.to_fnValid linked_fns_get32 ⟨rfl, rfl, rfl⟩
    (fun i => get_uint32_body (n := i) linked_fns_helper_bswap32 linked_fns_memcpy_none
      linked_proto_helper_bswap32 linked_proto_memcpy linked_enum_memcpy (by rw [linked_scope]; rfl) (by rw [linked_scope]; rfl)) n

theorem get_uint32_call {m0 m : Mem} {os : OSState} {args : List Val}
    (kept : GlobalsKept 0 m0 m)
    (hlen : args.length = 1)
    (hty : ∀ ty a, (ty, a) ∈ [.ptr (.const_ u8Td)].zip args → ValHasCTy ty a)
    (hpre : match args with | [data] => Readable m data 4 | _ => False) :
    ∃ s, callState linked versionEnv m os "nghttp2_get_uint32" args = some s ∧
      Safe linked strict Libc.ExtStep s ∧
      TerminatesSafely linked strict Libc.ExtStep s ∧
      ∀ rv m' os', Star (Step linked strict Libc.ExtStep) s (.returned rv m' os') →
        ValHasCTy u32Td rv ∧
        FramePreserved m m' (fun _ => False) ∧
        GlobalsKept 0 m0 m' := by
  rcases args with _ | ⟨data, _ | _⟩ <;> try cases hlen
  obtain ⟨bs, os_, blks, bytes, rfl, hbs, hhis, hlims, hlenB, hsRaw⟩ := of_frameHalf_readable_bytes hpre
  have hco := coerceCallArgs_of_typed (m := m) (tys := [.ptr (.const_ u8Td)]) (by decide) rfl hty
  obtain ⟨s, hs, hsafe, hterm, hres⟩ :=
    bridge_call_nonvoid_bindings (prog := linked) (cfg := strict) (extSyms := memExtSyms)
      (fn := helperTU_fn_nghttp2_get_uint32) (S := getUint32Spec)
      (args := [.ptr bs (Int64.ofInt (os_ : Int))]) (g := (bs, os_, q8, bytes))
      (allowed := writes []) bswap32Callee
      linked_fns_get32 linked_proto_get32 hco rfl memExt_oob (memExt_newBlocksOk _) (by decide) (by decide) (bswap32_bindings (by rw [linked_scope]; rfl) (by rw [linked_scope]; rfl) (by rw [linked_scope]; rfl)) bswap32Callee_enum bswap32Callee_terminates
      (fun n => get_uint32_fnValid (n := n))
      (hsRaw.intro_pure_left ⟨rfl, hlenB, hlims⟩) trivial
      (Post := fun rv _ _ => ValHasCTy u32Td rv)
      (fun rv _ _ hSt' _ => by
        obtain ⟨⟨v, rfl⟩, _⟩ := hSt'.elim_pure_left
        exact ⟨by pcm_cast, ⟨v, rfl⟩⟩)
  exact ⟨s, hs, hsafe, hterm, fun rv m' os' hstar =>
    let ⟨_, hvt, hfr⟩ := hres rv m' os' hstar
    ⟨hvt, framePreserved_false_of_writes_nil hfr, globalsKept_of_writes_nil kept hfr⟩⟩

/-- Dispatch theorem for all contracted APIs in `lib/nghttp2_helper.c`. -/
theorem helper_calls {gb sb str eb prog env m0 os0}
    (hi : initProg Nghttp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (c : FnContract Unit) (hc : c ∈ helperTUContracts)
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
  simp only [helperTUContracts, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [nghttp2_put_uint16be_contract, HelperDisj] at hlen hty hpre ⊢
    rcases args with _ | ⟨buf, _ | ⟨nv, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨v, rfl⟩ : ∃ v, nv = .int .u16 v := by
      have h := hty _ _ (List.Mem.tail _ (List.Mem.head _))
      simpa [ValHasCTy, u16Td, CTy.unqual] using h
    obtain ⟨s, hs, hsafe, hterm, hres⟩ := put_uint16be_call kept rfl hty hpre
    refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hvt, hpost, hfr, hkept⟩ := hres rv m' os' hstar
    have hrv : rv = .void := by simpa [ValHasCTy, CTy.unqual] using hvt
    subst hrv
    exact ⟨fun h => absurd h (by decide), hvt, hpost, hfr, hkept⟩
  · dsimp only [nghttp2_put_uint32be_contract, HelperDisj] at hlen hty hpre ⊢
    rcases args with _ | ⟨buf, _ | ⟨nv, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨v, rfl⟩ : ∃ v, nv = .int .u32 v := by
      have h := hty _ _ (List.Mem.tail _ (List.Mem.head _))
      simpa [ValHasCTy, u32Td, CTy.unqual] using h
    obtain ⟨s, hs, hsafe, hterm, hres⟩ := put_uint32be_call kept rfl hty hpre
    refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hvt, hpost, hfr, hkept⟩ := hres rv m' os' hstar
    have hrv : rv = .void := by simpa [ValHasCTy, CTy.unqual] using hvt
    subst hrv
    exact ⟨fun h => absurd h (by decide), hvt, hpost, hfr, hkept⟩
  · dsimp only [nghttp2_get_uint16_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨data, _ | _⟩ <;> try cases hlen
    obtain ⟨s, hs, hsafe, hterm, hres⟩ := get_uint16_call kept rfl hty hpre
    refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hvt, hfr, hkept⟩ := hres rv m' os' hstar
    obtain ⟨v, rfl⟩ : ∃ v, rv = .int .u16 v := by simpa [ValHasCTy, u16Td, CTy.unqual] using hvt
    exact ⟨fun h => absurd h (by decide), hvt, trivial, hfr, hkept⟩
  · dsimp only [nghttp2_get_uint32_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨data, _ | _⟩ <;> try cases hlen
    obtain ⟨s, hs, hsafe, hterm, hres⟩ := get_uint32_call kept rfl hty hpre
    refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hvt, hfr, hkept⟩ := hres rv m' os' hstar
    obtain ⟨v, rfl⟩ : ∃ v, rv = .int .u32 v := by simpa [ValHasCTy, u32Td, CTy.unqual] using hvt
    exact ⟨fun h => absurd h (by decide), hvt, trivial, hfr, hkept⟩
  · dsimp only [nghttp2_should_send_window_update_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩ <;> try cases hlen
    obtain ⟨v0, rfl⟩ : ∃ v, a0 = .int .i32 v := by
      simpa [ValHasCTy, i32Td, CTy.unqual] using hty _ _ (List.Mem.head _)
    obtain ⟨v1, rfl⟩ : ∃ v, a1 = .int .i32 v := by
      simpa [ValHasCTy, i32Td, CTy.unqual] using hty _ _ (List.Mem.tail _ (List.Mem.head _))
    obtain ⟨s, hs, hsafe, hterm, hres⟩ := should_send_window_update_call kept rfl hty
    refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hvt, h01, hfr, hkept⟩ := hres rv m' os' hstar
    refine ⟨fun h => absurd h (by decide), hvt, ?_, hfr, hkept⟩
    rcases h01 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · dsimp only [nghttp2_strerror_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨a0, _ | _⟩ <;> try cases hlen
    obtain ⟨v0, rfl⟩ : ∃ v, a0 = .int .i32 v := by
      simpa [ValHasCTy, CTy.unqual] using hty _ _ (List.Mem.head _)
    obtain ⟨s, hs, hsafe, hterm, hres⟩ := strerror_call kept rfl hty
    refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hvt, hcs, hfr, hkept⟩ := hres rv m' os' hstar
    exact ⟨fun h => absurd h (by decide), hvt, hcs, hfr, hkept⟩
  · dsimp only [nghttp2_http2_strerror_contract] at hlen hty hpre ⊢
    rcases args with _ | ⟨a0, _ | _⟩ <;> try cases hlen
    obtain ⟨v0, rfl⟩ : ∃ v, a0 = .int .u32 v := by
      simpa [ValHasCTy, u32Td, CTy.unqual] using hty _ _ (List.Mem.head _)
    obtain ⟨s, hs, hsafe, hterm, hres⟩ := http2_strerror_call kept rfl hty
    refine ⟨s, hs, hsafe, hterm, fun rv m' os' hstar => ?_⟩
    obtain ⟨hvt, hcs, hfr, hkept⟩ := hres rv m' os' hstar
    exact ⟨fun h => absurd h (by decide), hvt, hcs, hfr, hkept⟩

end Nghttp2.Proof.HelperCore
