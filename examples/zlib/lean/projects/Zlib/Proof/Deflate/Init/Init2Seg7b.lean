import Zlib.Proof.Deflate.Init.Init2Seg7a
import Zlib.Proof.Inffast.Ctx

/-!
# `deflateInit2_` segment 6b (`Zlib.Proof.DeflateInit2Seg7b`): `DeflateAllocInv` of the fresh state

Pure lemma over the final memory description: the written fields (`StructAt` values), the four
fresh buffers, and the `memset`-zeroed remainder of the state block (`DZ`).
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Deflate

set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

set_option hygiene false in
local macro "zrf!" : term =>
  `(d7_rf hok (by deflate_schema_field_tac) (d7_rv_int hb hba hsz hzb (by rfl) (by decide) (by decide) (by decide)))

set_option hygiene false in
local macro "zpf!" : term =>
  `(d7_rf hok (by deflate_schema_field_tac) (d7_rv_ptr hb hba hsz hzb (by rfl) (by decide) (by decide) (by decide)))

set_option hygiene false in
local macro "zrv!" : term =>
  `(d7_rv_nat hb hba hsz hzb ⟨by decide, by decide, by decide⟩ (by decide) (by decide))

set_option hygiene false in
local macro "vrf!" h:term : term =>
  `(structAt_readField?_eq hs2 rfl (by deflate_schema_field_tac) $h)

theorem d7_u16 {tags : TypeEnv} {m : Mem} {st : BlockId} {blk : Block} {o : Nat}
    (hb : m.blocks st = some blk) (hba : blk.baseAddr.toNat % 8 = 0) (hsz : 5968 ≤ blk.size)
    (hzb : ∀ i < 5968, dzIn i = false → blk.bytes i = .byte 0)
    (ho : o % 2 = 0) (hlo : 212 ≤ o) (hhi : o + 2 ≤ 5888) :
    Sem.readVal tags m st (Int64.ofNat o) (.int .u16) = some (.int .u16 0) :=
  d7_rv_nat hb hba hsz hzb ⟨by decide, by decide, ho⟩ (by show o + 2 ≤ 5968; omega)
    (by intro j hj; have : j < 2 := hj; simp only [dzIn, decide_eq_false_iff_not]; omega)

theorem d7_u8 {tags : TypeEnv} {m : Mem} {st : BlockId} {blk : Block} {o : Nat}
    (hb : m.blocks st = some blk) (hba : blk.baseAddr.toNat % 8 = 0) (hsz : 5968 ≤ blk.size)
    (hzb : ∀ i < 5968, dzIn i = false → blk.bytes i = .byte 0)
    (hlo : 212 ≤ o) (hhi : o + 1 ≤ 5888) :
    Sem.readVal tags m st (Int64.ofNat o) (.int .u8) = some (.int .u8 0) :=
  d7_rv_nat hb hba hsz hzb ⟨by decide, by decide, by show o % 1 = 0; omega⟩ (by show o + 1 ≤ 5968; omega)
    (by intro j hj; have : j < 1 := hj; simp only [dzIn, decide_eq_false_iff_not]; omega)

theorem d7_pow32 {n : Nat} (h : n ≤ 16) : 2 ^ n < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)

theorem d7_allocInv {tags : TypeEnv} {q : Mem} {sb : BlockId} {soff : Int64}
    {st wb pv hd pb : BlockId} {V1 V2 : FieldVals} {op : Val}
    {wr lv sg : BitVec 32} {wbn hbn hsh lbe : Nat}
    {sblk wblk pblk hblk bblk : Block}
    (hok : StructLayoutOK tags internalStateSchema)
    (hs1 : StructAt tags q sb soff zStreamSchema true V1)
    (hV1st : V1 "state" = some (.ptr st 0)) (hV1za : V1 "zalloc" = some (.fnPtr "zcalloc"))
    (hV1zf : V1 "zfree" = some (.fnPtr "zcfree")) (hV1op : V1 "opaque" = some op)
    (hop : op = .null ∨ ∃ ob ooff, op = .ptr ob ooff)
    (hs2 : StructAt tags q st 0 internalStateSchema true V2)
    (vStrm : V2 "strm" = some (.ptr sb soff))
    (vStatus : V2 "status" = some (.int .i32 (BitVec.ofInt 32 42)))
    (vWrap : V2 "wrap" = some (.int .i32 wr)) (hwr : -2 ≤ wr.toInt ∧ wr.toInt ≤ 2)
    (vWb : V2 "w_bits" = some (.int .u32 (BitVec.ofNat 32 wbn)))
    (vWs : V2 "w_size" = some (.int .u32 (BitVec.ofNat 32 (2 ^ wbn))))
    (vWm : V2 "w_mask" = some (.int .u32 (BitVec.ofNat 32 (2 ^ wbn - 1))))
    (vWin : V2 "window" = some (.ptr wb 0)) (vPrev : V2 "prev" = some (.ptr pv 0))
    (vHead : V2 "head" = some (.ptr hd 0))
    (vHb : V2 "hash_bits" = some (.int .u32 (BitVec.ofNat 32 hbn)))
    (vHs : V2 "hash_size" = some (.int .u32 (BitVec.ofNat 32 (2 ^ hbn))))
    (vHm : V2 "hash_mask" = some (.int .u32 (BitVec.ofNat 32 (2 ^ hbn - 1))))
    (vHsh : V2 "hash_shift" = some (.int .u32 (BitVec.ofNat 32 hsh)))
    (vHw : V2 "high_water" = some (.int .u64 0))
    (vLb : V2 "lit_bufsize" = some (.int .u32 (BitVec.ofNat 32 (2 ^ lbe))))
    (vPb : V2 "pending_buf" = some (.ptr pb 0))
    (vPbs : V2 "pending_buf_size" = some (.int .u64 (BitVec.ofNat 64 (4 * 2 ^ lbe))))
    (vSb : V2 "sym_buf" = some (.ptr pb (Int64.ofNat (2 ^ lbe))))
    (vSe : V2 "sym_end" = some (.int .u32 (BitVec.ofNat 32 ((2 ^ lbe - 1) * 3))))
    (vLv : V2 "level" = some (.int .i32 lv)) (hlv : 0 ≤ lv.toInt ∧ lv.toInt ≤ 9)
    (vSg : V2 "strategy" = some (.int .i32 sg)) (hsg : 0 ≤ sg.toInt ∧ sg.toInt ≤ 4)
    (vMe : V2 "method" = some (.int .u8 (BitVec.ofNat 8 8)))
    (hwbn : 9 ≤ wbn ∧ wbn ≤ 15) (hhbn : 8 ≤ hbn ∧ hbn ≤ 16) (hhsh : 1 ≤ hsh ∧ hsh ≤ hbn)
    (hlbe : 7 ≤ lbe ∧ lbe ≤ 15)
    (hb : q.blocks st = some sblk) (hsk : sblk.kind = .heap) (hsp : sblk.perm = .rw)
    (hsz : 5968 ≤ sblk.size) (hsal : 8 ≤ sblk.align) (hba : sblk.baseAddr.toNat % 8 = 0)
    (hzb : ∀ i < 5968, dzIn i = false → sblk.bytes i = .byte 0)
    (hwb : q.blocks wb = some wblk) (hwk : wblk.kind = .heap) (hwp : wblk.perm = .rw)
    (hwsz : 2 * 2 ^ wbn ≤ wblk.size) (hwal : 1 ≤ wblk.align)
    (hpb : q.blocks pv = some pblk) (hpk : pblk.kind = .heap) (hpp : pblk.perm = .rw)
    (hpsz : 2 * 2 ^ wbn ≤ pblk.size) (hpal : 2 ≤ pblk.align) (hpba : pblk.baseAddr.toNat % 2 = 0)
    (hpu : ∀ j, pblk.bytes j = .undef)
    (hhb : q.blocks hd = some hblk) (hhk : hblk.kind = .heap) (hhp : hblk.perm = .rw)
    (hhsz : 2 * 2 ^ hbn ≤ hblk.size) (hhal : 2 ≤ hblk.align) (hhba : hblk.baseAddr.toNat % 2 = 0)
    (hbb : q.blocks pb = some bblk) (hbk : bblk.kind = .heap) (hbp : bblk.perm = .rw)
    (hbsz : 4 * 2 ^ lbe ≤ bblk.size) (hbal : 1 ≤ bblk.align)
    (hnd : [st, wb, pv, hd, pb].Nodup) :
    DeflateAllocInv tags q (.ptr sb soff) ⟨st, wb, pv, hd, pb⟩ := by
  have rf1 : ∀ {fld : String} {v : Val}, V1 fld = some v → zStreamSchema.field? fld ≠ none →
      readField? tags q (.ptr sb soff) "z_stream_s" fld = some v := by
    intro fld v hv hf
    obtain ⟨fd, hfd⟩ := Option.ne_none_iff_exists'.mp hf
    exact structAt_readField?_eq hs1 rfl hfd hv
  have h2w : 2 ^ wbn < 2 ^ 32 := d7_pow32 (by omega)
  have h2h : 2 ^ hbn < 2 ^ 32 := d7_pow32 (by omega)
  have h2l : 2 ^ lbe < 2 ^ 32 := d7_pow32 (by omega)
  have h2l' : 4 * 2 ^ lbe < 2 ^ 64 := by
    have : 2 ^ lbe ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hlbe.2
    omega
  have hl7 : 2 ^ 7 ≤ 2 ^ lbe := Nat.pow_le_pow_right (by decide) hlbe.1
  have hl15 : 2 ^ lbe ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hlbe.2
  refine ⟨hnd, ⟨rf1 hV1st (by decide), rf1 hV1za (by decide), rf1 hV1zf (by decide),
      ⟨sblk, hb, hsk, hsp, hsz, hsal⟩, vrf! vStrm, (BitVec.ofInt 32 42).toInt, d7_rif (vrf! vStatus), by decide⟩,
    ⟨op, rf1 hV1op (by decide), hop⟩, ⟨wr.toInt, d7_rif (vrf! vWrap), hwr.1, hwr.2⟩,
    ⟨.null, zpf!, Or.inl rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- gzindex / method / last_flush / level / strategy
    refine ⟨0, 8, 0, lv.toInt, sg.toInt, d7_rnf0 zrf!, d7_rnf8 (vrf! vMe) (by decide), rfl,
      d7_rif0 zrf!, d7_rif (vrf! vLv), hlv.1, hlv.2, d7_rif (vrf! vSg), hsg.1, hsg.2⟩
  · -- window / prev / hash / match state
    refine ⟨wbn, 2 ^ wbn, 2 ^ wbn - 1, 0, d7_rnf32 (vrf! vWb) (by omega), d7_rnf32 (vrf! vWs) h2w,
      d7_rnf32 (vrf! vWm) (by omega), d7_rnf0 zrf!, hwbn.1, hwbn.2, rfl, rfl, Or.inl rfl,
      vrf! vWin, ⟨wblk, hwb, hwk, hwp, hwsz, hwal⟩, vrf! vPrev, ⟨pblk, hpb, hpk, hpp, hpsz, hpal⟩,
      fun pblk' h => by rw [hpb] at h; cases h; exact hpba,
      ⟨pblk, hpb, fun j _ => Or.inl (hpu j)⟩, ?_, ?_⟩
    · refine ⟨0, hbn, 2 ^ hbn, 2 ^ hbn - 1, hsh, hblk, d7_rnf0 zrf!, d7_rnf32 (vrf! vHb) (by omega),
        d7_rnf32 (vrf! vHs) h2h, d7_rnf32 (vrf! vHm) (by omega), d7_rnf32 (vrf! vHsh) (by omega),
        hhbn.1, hhbn.2, rfl, rfl, hhsh.1, hhsh.2, Nat.two_pow_pos _, vrf! vHead,
        hhb, hhk, hhp, hhsz, hhal, hhba⟩
    · refine ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, wblk,
        d7_rif0 zrf!, d7_rnf0 zrf!, d7_rnf0 zrf!, d7_rif0 zrf!, d7_rnf0 zrf!, d7_rnf0 zrf!,
        d7_rnf0 zrf!, d7_rnf0 zrf!, d7_rnf0 zrf!, d7_rnf0 zrf!, d7_rnf0 zrf!, d7_rif0 zrf!,
        d7_rnf0 zrf!, d7_rif0 zrf!, d7_rnf0 (vrf! vHw), Nat.le_refl _, Nat.zero_le _, Nat.zero_le _,
        Nat.le_refl _, Or.inl rfl, hwb, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · -- lit_bufsize / pending_buf / sym_buf
    refine ⟨2 ^ lbe, 4 * 2 ^ lbe, (2 ^ lbe - 1) * 3, 0, bblk, d7_rnf32 (vrf! vLb) h2l,
      d7_rnf64 (vrf! vPbs) h2l', vrf! vPb, vrf! vSb, d7_rnf32 (vrf! vSe) (by omega), d7_rnf0 zrf!,
      by omega, by omega, rfl, rfl, hbb, hbk, hbp, hbsz, hbal⟩
  · -- tree descriptors / heap
    refine ⟨0, 0, 0, 0, 0, zrv!, zrv!, zrv!, d7_rif0 zrf!, d7_rif0 zrf!, by decide, by decide, by decide,
      by decide⟩
  · intro i hi
    exact ⟨0, 0, d7_u16 hb hba hsz hzb (by omega) (by omega) (by omega),
      d7_u16 hb hba hsz hzb (by omega) (by omega) (by omega)⟩
  · intro i hi
    exact ⟨0, 0, d7_u16 hb hba hsz hzb (by omega) (by omega) (by omega),
      d7_u16 hb hba hsz hzb (by omega) (by omega) (by omega)⟩
  · intro i hi
    exact ⟨0, 0, d7_u16 hb hba hsz hzb (by omega) (by omega) (by omega),
      d7_u16 hb hba hsz hzb (by omega) (by omega) (by omega)⟩
  · intro i hi
    exact ⟨0, d7_u16 hb hba hsz hzb (by omega) (by omega) (by omega)⟩
  · intro i hi
    exact ⟨0, d7_u8 hb hba hsz hzb (by omega) (by omega)⟩

end Zlib.Proof
