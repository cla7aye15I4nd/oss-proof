import Zlib.Proof.DeflateResetFlush
import Zlib.Proof.DeflateReset
import Zlib.Proof.TreesCore
import Zlib.Proof.DeflateStateInit

/-!
# `deflate()` — locally corrected post (`Zlib.Proof.DeflateMainPostC`)

Correction 12: the frozen `DeflatePost` "no output progress ⇒ all input consumed" clause is guarded by
`flush ≠ Z_FINISH ∨ status ≠ FINISH_STATE`; it is false for `status == FINISH_STATE`, `avail_in != 0`,
`flush != Z_FINISH` (the `FINISH_STATE` check returns `Z_BUF_ERROR` without consuming input).
`DeflatePostC` / `FrozenDeflatePostC` are verbatim copies with the guard `status ≠ FINISH_STATE` alone;
`FrozenDeflatePost.toC` shows the corrected post is implied by the frozen one.

Correction 15: the frozen "`r = Z_OK` ⇒ progress" clause is false for `Z_NO_FLUSH` with `avail_in = 0`
(e.g. `last_flush = -1`, `lookahead > 0`: `deflate_slow` returns `need_more` without output, `deflate`
returns `Z_OK`); `DeflatePostC` guards it with `0 < availIn ∨ flush ≠ Z_NO_FLUSH`.
-/

namespace Zlib.Proof

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec

def DeflatePostC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr flush r,
    args = [strmPtr, .int .i32 flush] ∧ ret = .int .i32 r ∧
    ((strmPtr = .null ∧ r.toInt = -2 ∧ MemBlocksUnchanged m m') ∨
     (∃ sb soff dw nextIn nextIn' nextOut nextOut' availIn availIn' availOut availOut'
        wrap0 hd0,
        strmPtr = .ptr sb soff ∧
        DeflateStateInv prog.tags gEnv m strmPtr dw ∧
        DeflateStateInv prog.tags gEnv m' strmPtr dw ∧
        (StreamAccumulatorsInit prog.tags m strmPtr → StreamAccumulatorsInit prog.tags m' strmPtr) ∧
        readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "wrap" = some wrap0 ∧
        readField? prog.tags m (.ptr dw.stBid 0) "internal_state" "gzhead" = some hd0 ∧
        readField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "gzhead" = some hd0 ∧
        (wrap0 ≠ 0 → ∃ wrap',
          readIntField? prog.tags m' (.ptr dw.stBid 0) "internal_state" "wrap" = some wrap' ∧
          wrap' ≠ 0) ∧
        readField? prog.tags m strmPtr "z_stream_s" "next_in" = some nextIn ∧
        readNatField? prog.tags m strmPtr "z_stream_s" "avail_in" = some availIn ∧
        readField? prog.tags m strmPtr "z_stream_s" "next_out" = some nextOut ∧
        readNatField? prog.tags m strmPtr "z_stream_s" "avail_out" = some availOut ∧
        readField? prog.tags m' strmPtr "z_stream_s" "next_in" = some nextIn' ∧
        readNatField? prog.tags m' strmPtr "z_stream_s" "avail_in" = some availIn' ∧
        readField? prog.tags m' strmPtr "z_stream_s" "next_out" = some nextOut' ∧
        readNatField? prog.tags m' strmPtr "z_stream_s" "avail_out" = some availOut' ∧
        availIn' ≤ availIn ∧ availOut' ≤ availOut ∧
        (availIn' = availIn → nextIn' = nextIn) ∧
        (availIn' < availIn → ∃ ib ioff, nextIn = .ptr ib ioff ∧
          nextIn' = .ptr ib (Int64.ofInt (ioff.toInt + (availIn - availIn'))) ∧
          (availIn' = 0 ∨ Readable m' nextIn' availIn')) ∧
        (availOut' = availOut → nextOut' = nextOut) ∧
        (availOut' < availOut → ∃ ob ooff, nextOut = .ptr ob ooff ∧
          nextOut' = .ptr ob (Int64.ofInt (ooff.toInt + (availOut - availOut'))) ∧
          Readable m' nextOut (availOut - availOut') ∧
          PreservesOutsideRange m m' ob ooff availOut ∧
          (availOut' = 0 ∨ Writable m' nextOut' availOut')) ∧
        (availOut = 0 → r.toInt ≠ 0 ∧ r.toInt ≠ 1) ∧
        (wrap0 ≠ 0 → hd0 = .null → 0 ≤ flush.toInt → flush.toInt ≤ 4 →
          (0 < availIn ∨ flush.toInt = 4 ∨
            (flush.toInt ≠ 0 ∧ readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666)) →
          r.toInt = 0 → availIn' < availIn ∨ availOut' < availOut) ∧
        (hd0 = .null → 0 ≤ flush.toInt → flush.toInt ≤ 5 →
          availOut' < availOut →
          (availOut' > 0 →
            Tuple5Le (deflateEmitTuple prog.tags m' dw availIn' flush.toInt)
              (deflateEmitTuple prog.tags m dw availIn flush.toInt)) ∧
          (availOut' = 0 → availOut ≥ 8 →
            Tuple5Lt (deflateEmitTuple prog.tags m' dw availIn' flush.toInt)
              (deflateEmitTuple prog.tags m dw availIn flush.toInt))) ∧
        (hd0 = .null → 0 ≤ flush.toInt → flush.toInt ≤ 5 →
          availOut > 0 → r.toInt ≠ -2 → availOut' = availOut →
          readIntField? prog.tags m (.ptr dw.stBid 0) "internal_state" "status" ≠ some 666 →
          availIn' = 0) ∧
        (∀ msg0, readField? prog.tags m strmPtr "z_stream_s" "msg" = some msg0 →
          (msg0 = .null ∨ ∃ mb0 mblk0, msg0 = .ptr mb0 0 ∧ m.blocks mb0 = some mblk0 ∧
            mblk0.kind = .global ∧ mblk0.perm = .ro ∧ CString m msg0) →
          ∃ msg', readField? prog.tags m' strmPtr "z_stream_s" "msg" = some msg' ∧
            (msg' = .null ∨ ∃ mb' mblk', msg' = .ptr mb' 0 ∧ m'.blocks mb' = some mblk' ∧
              mblk'.kind = .global ∧ mblk'.perm = .ro ∧ CString m' msg')) ∧
        PreservesOutsideRange m m' sb soff 112 ∧
        FramePreserved m m' (fun b =>
          b = sb ∨ b ∈ dw.ownedList ∨ (availOut' < availOut ∧ PtrBlock nextOut = some b)) ∧
        StackPostPreserved m m' (fun b => b = sb ∨ (availOut' < availOut ∧ PtrBlock nextOut = some b)) ∧
        NoHeapLeak m m' (fun b => b ∈ dw.ownedList) ∧
        DeflateRestSlack prog.tags m' dw))

def FrozenDeflatePostC (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  DeflatePostC prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ strmPtr mr mb, args.head? = some strmPtr ∧
    LocalEffect m m' os os' mr mb (fun _ => False) (fun _ => False) ∧
    (strmPtr = .null → mr = [] ∧ ∀ b, ¬ mb b) ∧
    (∀ sb soff dw nextOut availOut availOut',
      strmPtr = .ptr sb soff → DeflateStateInv prog.tags gEnv m strmPtr dw →
      readField? prog.tags m strmPtr "z_stream_s" "next_out" = some nextOut →
      readNatField? prog.tags m strmPtr "z_stream_s" "avail_out" = some availOut →
      readNatField? prog.tags m' strmPtr "z_stream_s" "avail_out" = some availOut' →
      ∀ b, (TouchesBlock mr b ∨ mb b) →
        b = sb ∨ b ∈ dw.ownedList ∨ (availOut' < availOut ∧ PtrBlock nextOut = some b))

theorem FrozenDeflatePost.toC {prog : Prog} {gEnv : Env} {m0 : Mem} {os0 : OSState}
    {m : Mem} {os : OSState} {args : List Val} {ret : Val} {m' : Mem} {os' : OSState}
    (hpo : FrozenDeflatePost prog gEnv m0 os0 m os args ret m' os') :
    FrozenDeflatePostC prog gEnv m0 os0 m os args ret m' os' := by
  rcases hpo with ⟨⟨hos, hlib, strm, flush, r, hargs, hret, hor⟩, rest⟩
  refine ⟨⟨hos, hlib, strm, flush, r, hargs, hret, ?_⟩, rest⟩
  rcases hor with h0 | ⟨sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', wrap0, hd0, e, hinv, hinv',
    hacc, hwrap, hgz, hgz', hwr', hni, hai, hno, hao, hni', hai', hno', hao', hle1, hle2, h19, h20, h21, h22, h23,
    h24, h25, h26, h27, hpor, hfp, hspp, hnhl⟩
  · exact Or.inl h0
  · exact Or.inr ⟨sb, soff, dw, nI, nI', nO, nO', aI, aI', aO, aO', wrap0, hd0, e, hinv, hinv',
      hacc, hwrap, hgz, hgz', hwr', hni, hai, hno, hao, hni', hai', hno', hao', hle1, hle2, h19, h20, h21, h22, h23,
      fun a b c d _ e => h24 a b c d e, h25, fun a b c d e f g => h26 a b c d e f (Or.inr g), h27, hpor, hfp, hspp, hnhl⟩

end Zlib.Proof
