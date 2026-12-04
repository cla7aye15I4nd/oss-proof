import Nghttp3.Proof.PCMHelpers
import SepLogic.PCM.LoopFreeTerm

namespace Nghttp3.Proof.LoopFreeTerm

export SepLogic.PCM.LoopFreeTerm
  (exprOk exprsOk declOk declsOk stmtOk stmtsOk frameOk framesOk esOk ctxOk ctrlOk
   envOk callBindingsOK FrameCont IsFrameBottom exprWt exprsWt frameWt framesWt esWt declWt declsWt stmtWt stmtsWt
   ctxWt contWt ctrlWt FrameExit CalleeTerminates calleeTerminates_ext frame_reaches_exit
   calleeTerminates_internal calleeTerminates_internal_bindings
   terminatesSafely_of_safe_call terminatesSafely_of_safe_call_bindings)

end Nghttp3.Proof.LoopFreeTerm
