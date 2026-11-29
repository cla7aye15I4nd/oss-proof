import Zlib.Proof.InflateMainLeave

/-!
# `Zlib.Proof.InflateMainPost` — the G5-corrected post of `inflate()`

`InflatePostG` / `FrozenInflatePostG` are `InflatePost` / `FrozenInflatePost` (FrozenSpecs) with
the two changes the public contract needs when `state->head` is a caller `gz_header`:
* `state->head` reads at exit as at entry (instead of `NULL`);
* the blocks of that header (`IfHeadBlk`: the cell and its `extra` / `name` / `comment` buffers,
  read at entry) belong to the allowed write footprint (`FramePreserved`, `StackPostPreserved`,
  and the `LocalEffect` touched-block clause).
`FrozenInflatePostLG` adds the msg-freshness clause (G7); `IfCallPostG` fixes the arguments.
-/

namespace Zlib.Proof.InflateMain

open C99 C99.Sem C99.Proof C99.Proof.VCGen Zlib.Spec Zlib.Inflate Zlib.Proof Zlib.Proof.InfbackInit

def InflatePostG (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os ∧ LibGlobalsOk prog gEnv m0 os0 m' os' ∧
  ∃ strmPtr flush r,
    args = [strmPtr, .int .i32 flush] ∧ ret = .int .i32 r ∧
    ((strmPtr = .null ∧ r.toInt = -2 ∧ MemBlocksUnchanged m m') ∨
     (∃ sb soff iw iw' nextIn nextIn' nextOut nextOut' availIn availIn' availOut availOut',
        strmPtr = .ptr sb soff ∧
        InflateStateInv prog.tags gEnv m strmPtr iw ∧
        InflateStateInv prog.tags gEnv m' strmPtr iw' ∧
        (∃ ti', readNatField? prog.tags m' strmPtr "z_stream_s" "total_in" = some ti') ∧
        (∃ to_', readNatField? prog.tags m' strmPtr "z_stream_s" "total_out" = some to_') ∧
        (StreamAccumulatorsInit prog.tags m strmPtr → StreamAccumulatorsInit prog.tags m' strmPtr) ∧
        readField? prog.tags m' (.ptr iw'.stBid 0) "inflate_state" "head" =
          readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "head" ∧
        iw'.stBid = iw.stBid ∧
        (iw'.win? = iw.win? ∨
          (availOut' < availOut ∧ iw.win? = none ∧ ∃ wb, iw'.win? = some wb ∧
            (m.blocks wb).isNone = true ∧ wb ≠ sb ∧
            (m0.blocks wb).isNone = true ∧ wb ≠ os0.errnoBlk ∧ wb ∉ iw.ownedList)) ∧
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
        (r.toInt = 0 → availIn' < availIn ∨ availOut' < availOut) ∧
        (flush.toInt = 0 → availIn > 0 → availOut > 0 →
          r.toInt = 0 ∨ r.toInt = 1 ∨ r.toInt = 2 ∨ r.toInt = -2 ∨ r.toInt = -3 ∨ r.toInt = -4) ∧
        (readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "mode" = some 16180 →
          readNatField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "bits" = some 0 →
          r.toInt = 1 → availIn' < availIn) ∧
        (∀ msg0, readField? prog.tags m strmPtr "z_stream_s" "msg" = some msg0 →
          (msg0 = .null ∨ ∃ mb0 mblk0, msg0 = .ptr mb0 0 ∧ m.blocks mb0 = some mblk0 ∧
            mblk0.kind = .global ∧ mblk0.perm = .ro ∧ CString m msg0) →
          ∃ msg', readField? prog.tags m' strmPtr "z_stream_s" "msg" = some msg' ∧
            (msg' = .null ∨ ∃ mb' mblk', msg' = .ptr mb' 0 ∧ m'.blocks mb' = some mblk' ∧
              mblk'.kind = .global ∧ mblk'.perm = .ro ∧ CString m' msg')) ∧
        PreservesOutsideRange m m' sb soff 112 ∧
        FramePreserved m m' (fun b =>
          b = sb ∨ b ∈ iw'.ownedList ∨ (availOut' < availOut ∧ PtrBlock nextOut = some b) ∨
          (∃ h, readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "head" = some h ∧
            IfHeadBlk prog.tags m h b)) ∧
        StackPostPreserved m m' (fun b =>
          b = sb ∨ (availOut' < availOut ∧ PtrBlock nextOut = some b) ∨
          (∃ h, readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "head" = some h ∧
            IfHeadBlk prog.tags m h b)) ∧
        NoHeapLeak m m' (fun b => b ∈ iw'.ownedList)))

def FrozenInflatePostG (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  InflatePostG prog gEnv m0 os0 m os args ret m' os' ∧
  ∃ strmPtr mr mb alloced, args.head? = some strmPtr ∧
    LocalEffect m m' os os' mr mb alloced (fun _ => False) ∧
    (strmPtr = .null → mr = [] ∧ (∀ b, ¬ mb b) ∧ (∀ b, ¬ alloced b)) ∧
    (∀ sb soff iw nextOut availOut availOut',
      strmPtr = .ptr sb soff → InflateStateInv prog.tags gEnv m strmPtr iw →
      readField? prog.tags m strmPtr "z_stream_s" "next_out" = some nextOut →
      readNatField? prog.tags m strmPtr "z_stream_s" "avail_out" = some availOut →
      readNatField? prog.tags m' strmPtr "z_stream_s" "avail_out" = some availOut' →
      (∀ b, (TouchesBlock mr b ∨ mb b) →
        b = sb ∨ b ∈ iw.ownedList ∨ (availOut' < availOut ∧ PtrBlock nextOut = some b) ∨
        (∃ h, readField? prog.tags m (.ptr iw.stBid 0) "inflate_state" "head" = some h ∧
            IfHeadBlk prog.tags m h b)) ∧
      (∀ b, alloced b →
        (m.blocks b).isNone = true ∧ (m0.blocks b).isNone = true ∧ b ≠ os0.errnoBlk ∧
        b ≠ sb ∧ b ∉ iw.ownedList ∧
        ∃ iw', InflateStateInv prog.tags gEnv m' strmPtr iw' ∧ iw'.win? = some b))


def FrozenInflatePostLG (prog : Prog) (gEnv : Env) (m0 : Mem) (os0 : OSState)
    (m : Mem) (os : OSState) (args : List Val) (ret : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenInflatePostG prog gEnv m0 os0 m os args ret m' os' ∧ InflateMsgFresh prog m args m'

/-- The corrected call post with the context's arguments. -/
def IfCallPostG (ctx : IfCtx) (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  FrozenInflatePostLG ctx.prog ctx.gEnv ctx.m0 ctx.os0 ctx.mIn ctx.osIn
    [ctx.strm, .int .i32 ctx.flush] rv m' os'

end Zlib.Proof.InflateMain
