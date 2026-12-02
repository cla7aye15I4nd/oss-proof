import Rtmpdump.Proof.ParsePlaypath

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-!
# Verification of `RTMP_ParseURL` (`librtmp/parseurl.c`)

Proves `ParseURLSafety` on standalone `[parseurlTU]` under `parseurlModExt`
(`parseurlExt` + external `RTMP_Log` contract), calling `RTMP_ParsePlaypath` internally
via `parsePlaypath_callSpec`.
-/
namespace Rtmpdump.Proof

open C99 Machine C99.Sem C99.Spec C99.Proof VCGen VCGen.Call Rtmpdump.Spec
  Rtmpdump.External.Strings Rtmpdump.Parseurl

/-! ## 1. Standalone `[parseurlTU]` Initialization & `SpecEnv` -/

private abbrev urlModProg : Prog := progOfTUs [Rtmpdump.Parseurl.parseurlTU]
private abbrev urlModTags : TypeEnv := urlModProg.tags
private abbrev ptrdiffTTy : CTy := .typedef "ptrdiff_t" (.int .i64)
private abbrev intPtrTy : CTy := .ptr (.int .i32)
private abbrev uintPtrTy : CTy := .ptr (.int .u32)

private theorem urlMod_globals_nil : urlModProg.globals = [] := by cbv

private theorem urlMod_fn_statics_nil :
    ∀ f ∈ (([Rtmpdump.Parseurl.parseurlTU].flatMap (·.items)).filterMap fun
        | .fnDef f => some f | _ => none),
      collectFnStatics f.body = [] := by
  intro f hf
  have hlist : (([Rtmpdump.Parseurl.parseurlTU].flatMap (·.items)).filterMap fun
      | .fnDef f => some f | _ => none) =
      [parseurlTU_fn_RTMP_ParseURL, parseurlTU_fn_RTMP_ParsePlaypath] := rfl
  rw [hlist] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> cbv

private theorem urlInitStatics_some_of_nil {prog : Prog} {base strBase : Nat → UInt64}
    {gEnv : Env} {idx ns : Nat} {m : Mem} {acc : List (String × Env)} {fns : List FnDef}
    (hstat : ∀ f ∈ fns, collectFnStatics f.body = []) :
    ∃ acc' m', initProg.initStatics base strBase prog gEnv idx ns m acc fns = some (acc', m') := by
  induction fns generalizing idx ns m acc with
  | nil => exact ⟨acc, m, rfl⟩
  | cons f rest ih =>
    unfold initProg.initStatics
    rw [hstat f (.head _)]
    simp only [List.foldlM_nil, bind, Option.bind, pure, Pure.pure]
    exact ih (fun g hg => hstat g (.tail _ hg))

private theorem urlInitStatics_lookup_getD_nil {prog : Prog} {base strBase : Nat → UInt64}
    {gEnv : Env} {idx ns : Nat} {m m' : Mem} {acc acc' : List (String × Env)} {fns : List FnDef}
    (hstat : ∀ f ∈ fns, collectFnStatics f.body = [])
    (hacc : ∀ fn, (acc.lookup fn).getD [] = [])
    (hinit : initProg.initStatics base strBase prog gEnv idx ns m acc fns = some (acc', m')) :
    ∀ fn, (acc'.lookup fn).getD [] = [] := by
  induction fns generalizing idx ns m acc acc' m' with
  | nil =>
    simp only [initProg.initStatics, Option.some.injEq, Prod.mk.injEq] at hinit
    obtain ⟨rfl, _⟩ := hinit
    exact hacc
  | cons f rest ih =>
    unfold initProg.initStatics at hinit
    rw [hstat f (.head _)] at hinit
    simp only [List.foldlM_nil, bind, Option.bind, pure, Pure.pure] at hinit
    refine ih (fun g hg => hstat g (.tail _ hg)) ?_ hinit
    intro fn
    unfold List.lookup
    split
    · rfl
    · exact hacc fn

private theorem urlAllocChecked_zero_some {m : Mem} {sz al : Nat} {perm : Perm} {kind : AllocKind}
    {init : Nat → MemByte} (hsz : sz < ptrDiffLimit) (hal : 0 < al) :
    ∃ bid m', allocChecked m sz al perm kind 0 init = some (bid, m') := by
  have hba : (0 : UInt64).toNat % al = 0 := Nat.zero_mod al
  refine ⟨(m.alloc sz al perm kind 0 init hsz hal hba).1,
    (m.alloc sz al perm kind 0 init hsz hal hba).2, ?_⟩
  unfold allocChecked
  simp only [hsz, hal, hba, ↓reduceDIte]

theorem parseurl_init_exists :
    ∃ gb sb str eb, (initProg [Rtmpdump.Parseurl.parseurlTU] gb sb str eb).isSome := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, 0, ?_⟩
  unfold initProg
  obtain ⟨eBid, mE, herr⟩ := urlAllocChecked_zero_some (m := Mem.empty) (sz := 4) (al := 4)
    (perm := .rw) (kind := .global) (init := fun _ => .byte 0) (by decide) (by decide)
  have hgl : initProg.initGlobs (fun _ => 0) (fun _ => 0) (progOfTUs [Rtmpdump.Parseurl.parseurlTU]) 0 0
      [("errno", eBid, .int .i32)] mE (progOfTUs [Rtmpdump.Parseurl.parseurlTU]).globals =
      some ([("errno", eBid, .int .i32)], mE, 0) := by
    rw [show (progOfTUs [Rtmpdump.Parseurl.parseurlTU]).globals = [] from urlMod_globals_nil]; rfl
  simp only [bind, Option.bind, herr]
  rw [hgl]
  dsimp only
  have hst : initProg.initStatics (fun _ => 0) (fun _ => 0) (progOfTUs [Rtmpdump.Parseurl.parseurlTU])
      [("errno", eBid, .int .i32)] 0 0 mE []
      (([Rtmpdump.Parseurl.parseurlTU].flatMap (·.items)).filterMap fun | .fnDef f => some f | _ => none) =
      some ([("RTMP_ParsePlaypath", []), ("RTMP_ParseURL", [])], mE) := by
    have hfl : (([Rtmpdump.Parseurl.parseurlTU].flatMap (·.items)).filterMap fun | .fnDef f => some f | _ => none) =
        [parseurlTU_fn_RTMP_ParseURL, parseurlTU_fn_RTMP_ParsePlaypath] := rfl
    have hc1 : collectFnStatics parseurlTU_fn_RTMP_ParseURL.body = [] := by cbv
    have hc2 : collectFnStatics parseurlTU_fn_RTMP_ParsePlaypath.body = [] := by cbv
    rw [hfl]
    unfold initProg.initStatics; rw [hc1]
    simp only [List.foldlM_nil, bind, Option.bind, pure, Pure.pure]
    unfold initProg.initStatics; rw [hc2]
    simp only [List.foldlM_nil, bind, Option.bind, pure, Pure.pure]
    rfl
  erw [hst]
  rfl

private structure ParseurlModInit (prog : Prog) (env : Env) : Prop where
  tags : prog.tags = urlModTags
  genv : prog.globalEnv = env
  env_eq : env = [("errno", 0, .int .i32)]
  fns : prog.fns = urlModProg.fns
  protos : prog.fnProtos = urlModProg.fnProtos
  statics : ∀ fn, prog.fnStatics fn = []

private theorem unpack_parseurl_init {gb sb str eb prog env m0 os0}
    (hinit : initProg [Rtmpdump.Parseurl.parseurlTU] gb sb str eb = some (prog, env, m0, os0)) :
    ParseurlModInit prog env := by
  unfold initProg at hinit
  cases herr : allocChecked Mem.empty 4 4 .rw .global eb (fun _ => .byte 0) with
  | none => simp [bind, Option.bind, herr] at hinit
  | some ep =>
    rcases ep with ⟨eBid, mE⟩
    have heBid : eBid = 0 := by
      unfold allocChecked at herr
      split at herr
      · split at herr
        · split at herr
          · simp only [Option.some.injEq] at herr
            obtain ⟨rfl, _⟩ := herr; rfl
          · cases herr
        · cases herr
      · cases herr
    subst eBid
    have hgl : initProg.initGlobs gb str (progOfTUs [Rtmpdump.Parseurl.parseurlTU]) 0 0
        [("errno", 0, .int .i32)] mE (progOfTUs [Rtmpdump.Parseurl.parseurlTU]).globals =
        some ([("errno", 0, .int .i32)], mE, 0) := by
      rw [show (progOfTUs [Rtmpdump.Parseurl.parseurlTU]).globals = [] from urlMod_globals_nil]; rfl
    have hst : initProg.initStatics sb str (progOfTUs [Rtmpdump.Parseurl.parseurlTU])
        [("errno", 0, .int .i32)] 0 0 mE []
        (([Rtmpdump.Parseurl.parseurlTU].flatMap (·.items)).filterMap fun | .fnDef f => some f | _ => none) =
        some ([("RTMP_ParsePlaypath", []), ("RTMP_ParseURL", [])], mE) := by
      have hfl : (([Rtmpdump.Parseurl.parseurlTU].flatMap (·.items)).filterMap fun | .fnDef f => some f | _ => none) =
          [parseurlTU_fn_RTMP_ParseURL, parseurlTU_fn_RTMP_ParsePlaypath] := rfl
      have hc1 : collectFnStatics parseurlTU_fn_RTMP_ParseURL.body = [] := by cbv
      have hc2 : collectFnStatics parseurlTU_fn_RTMP_ParsePlaypath.body = [] := by cbv
      rw [hfl]
      unfold initProg.initStatics; rw [hc1]
      simp only [List.foldlM_nil, bind, Option.bind, pure, Pure.pure]
      unfold initProg.initStatics; rw [hc2]
      simp only [List.foldlM_nil, bind, Option.bind, pure, Pure.pure]
      rfl
    simp only [bind, Option.bind, herr] at hinit
    rw [hgl] at hinit
    dsimp only at hinit
    erw [hst] at hinit
    simp only [pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at hinit
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hinit
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun fn => ?_⟩
    dsimp only
    unfold List.lookup
    split
    · rfl
    · unfold List.lookup; split <;> rfl

private theorem urlModProgFacts {prog : Prog} {env : Env} (hi : ParseurlModInit prog env) :
    ParseurlProgFacts prog env := by
  obtain ⟨htags, _, henv, hfns, hprotos, hstat⟩ := hi
  refine
    { aval :=
        { size := by rw [htags]; cbv
          align := by rw [htags]; cbv
          valField := by rw [htags]; cbv
          lenField := by rw [htags]; cbv }
      noGlobal := by
        intro sym hsym; rw [henv]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsym
        rcases hsym with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      noEnum := by
        intro sym hsym; rw [htags]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsym
        rcases hsym with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cbv
      enumLogError := by rw [htags]; cbv
      enumLogWarning := by rw [htags]; cbv
      enumLogDebug := by rw [htags]; cbv
      noFn_ext := by
        intro sym hsym; rw [hfns]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsym
        rcases hsym with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cbv
      proto_strlen := by rw [hprotos]; cbv
      proto_strstr := by rw [hprotos]; cbv
      proto_strchr := by rw [hprotos]; cbv
      proto_strncmp := by rw [hprotos]; cbv
      proto_strncasecmp := by rw [hprotos]; cbv
      proto_malloc := by rw [hprotos]; cbv
      proto_strcpy := by rw [hprotos]; cbv
      proto_atoi := by rw [hprotos]; cbv
      proto_sscanf := by rw [hprotos]; cbv
      proto_RTMP_Log := by rw [hprotos]; cbv
      proto_RTMP_ParsePlaypath := by rw [hprotos]; cbv
      fnStatics_pp := hstat "RTMP_ParsePlaypath" }

def parseurlModSpecs {prog : Prog} {baseEnv : Env}
    (hP : ParseurlProgFacts prog baseEnv)
    (hgenv : prog.globalEnv = baseEnv)
    (hfn_log : prog.fns "RTMP_Log" = none)
    (hfn_pp : prog.fns "RTMP_ParsePlaypath" = some parseurlTU_fn_RTMP_ParsePlaypath) :
    SpecEnv prog strict parseurlModExt := fun sym =>
  match sym with
  | "RTMP_Log" => some (rtmpLogSpec hfn_log (fun _ _ _ _ => by simp [parseurlModExt]))
  | "RTMP_ParsePlaypath" => some (parsePlaypath_callSpec hP parseurlModExt_facts hgenv hfn_pp)
  | _ => parseurlExtSpecs hP parseurlModExt_facts sym

/-! ## 2. Address Disjointness, Register Frame, and `URLInv` -/

private structure URLAddrs where
  ub : BlockId
  uo : Int64
  ulen : Nat
  bp : BlockId
  op : Int64
  bh : BlockId
  oh : Int64
  bport : BlockId
  oport : Int64
  bpp : BlockId
  opp : Int64
  ba : BlockId
  oa : Int64

private structure URLDisj (A : URLAddrs) (errnoBlk : BlockId) : Prop where
  u_ne_err : A.ub ≠ errnoBlk
  p_ne_err : A.bp ≠ errnoBlk
  h_ne_err : A.bh ≠ errnoBlk
  port_ne_err : A.bport ≠ errnoBlk
  pp_ne_err : A.bpp ≠ errnoBlk
  a_ne_err : A.ba ≠ errnoBlk
  p_u : DisjointRange (.ptr A.bp A.op) 4 (.ptr A.ub A.uo) (A.ulen + 1)
  h_u : DisjointRange (.ptr A.bh A.oh) 16 (.ptr A.ub A.uo) (A.ulen + 1)
  port_u : DisjointRange (.ptr A.bport A.oport) 4 (.ptr A.ub A.uo) (A.ulen + 1)
  pp_u : DisjointRange (.ptr A.bpp A.opp) 16 (.ptr A.ub A.uo) (A.ulen + 1)
  a_u : DisjointRange (.ptr A.ba A.oa) 16 (.ptr A.ub A.uo) (A.ulen + 1)
  p_h : DisjointRange (.ptr A.bp A.op) 4 (.ptr A.bh A.oh) 16
  p_port : DisjointRange (.ptr A.bp A.op) 4 (.ptr A.bport A.oport) 4
  p_pp : DisjointRange (.ptr A.bp A.op) 4 (.ptr A.bpp A.opp) 16
  p_a : DisjointRange (.ptr A.bp A.op) 4 (.ptr A.ba A.oa) 16
  h_port : DisjointRange (.ptr A.bh A.oh) 16 (.ptr A.bport A.oport) 4
  h_pp : DisjointRange (.ptr A.bh A.oh) 16 (.ptr A.bpp A.opp) 16
  h_a : DisjointRange (.ptr A.bh A.oh) 16 (.ptr A.ba A.oa) 16
  port_pp : DisjointRange (.ptr A.bport A.oport) 4 (.ptr A.bpp A.opp) 16
  port_a : DisjointRange (.ptr A.bport A.oport) 4 (.ptr A.ba A.oa) 16
  pp_a : DisjointRange (.ptr A.bpp A.opp) 16 (.ptr A.ba A.oa) 16

private structure URLRegs where
  url : Val
  protocol : Val
  host : Val
  port : Val
  playpath : Val
  app : Val
  p : Val
  end_ : Val
  col : Val
  ques : Val
  slash : Val

private def URLRegs.toEnv (R : URLRegs) : RegEnv :=
  [ ("slash", R.slash, strTy),
    ("ques", R.ques, strTy),
    ("col", R.col, strTy),
    ("end", R.end_, strTy),
    ("p", R.p, strTy),
    ("app", R.app, avalPtrTy),
    ("playpath", R.playpath, avalPtrTy),
    ("port", R.port, uintPtrTy),
    ("host", R.host, avalPtrTy),
    ("protocol", R.protocol, intPtrTy),
    ("url", R.url, cstrTy) ]

/-- Writable global `int errno` block invariant matching `ParseURLSafety`. -/
def GlobalErrno (m : Mem) (os : OSState) : Prop :=
  ∃ eblk, m.blocks os.errnoBlk = some eblk ∧ eblk.perm = .rw ∧ eblk.kind = .global ∧ 4 ≤ eblk.size

theorem GlobalErrno.toValidErrno {m : Mem} {os : OSState} (h : GlobalErrno m os) :
    ValidErrno m os :=
  let ⟨eb, hb, hp, hk, hs⟩ := h
  ⟨eb, hb, hp, by rw [hk]; decide, hs⟩

/-- Full specification postcondition for `RTMP_ParseURL`. -/
def ParseURLSpecPost (tags : TypeEnv) (m0 : Mem) (os0 : OSState) (args : List Val)
    (rv : Val) (m' : Mem) (os' : OSState) : Prop :=
  os' = os0 ∧
  ValHasCTy (.int .i32) rv ∧
  ∃ url proto host port pp app, ∃ ret : BitVec IntKind.i32.bits,
    args = [url, proto, host, port, pp, app] ∧
    rv = .int .i32 ret ∧
    ParseURLPost tags m0 m' pp (Int32.ofBitVec ret) ∧
    FramePreserved m0 m' (ParseURLMod (fun b => b = os0.errnoBlk) m0 proto host port pp app) ∧
    GlobalErrno m' os0

/-- Memory invariant maintained across `RTMP_ParseURL` after initializing outputs (`*protocol = 0`,
`*port = 0`, `playpath = {NULL, 0}`, `app = {NULL, 0}`) up to the `RTMP_ParsePlaypath` call. -/
private structure URLInv (tags : TypeEnv) (A : URLAddrs) (m0 : Mem) (os0 : OSState) (m : Mem) : Prop where
  next_le : m0.nextBlock ≤ m.nextBlock
  validErrno : GlobalErrno m os0
  old_eq : ∀ x, x ∉ [A.bp, A.bh, A.bport, A.bpp, A.ba, os0.errnoBlk] →
    m0.blocks x ≠ none → m.blocks x = m0.blocks x
  new_global : ∀ x blk, m0.blocks x = none → m.blocks x = some blk → blk.kind = .global
  url_str : m.strlenAt A.ub A.uo = some A.ulen
  protoCell : TypedCell tags m (.ptr A.bp A.op) (.int .i32)
  protoInit : ∃ v : BitVec 32, Sem.readVal tags m A.bp A.op (.int .i32) = some (.int .i32 v)
  hostCell : TypedCell tags m (.ptr A.bh A.oh) (.structTy "AVal")
  portCell : TypedCell tags m (.ptr A.bport A.oport) (.int .u32)
  ppCell : TypedCell tags m (.ptr A.bpp A.opp) (.structTy "AVal")
  appCell : TypedCell tags m (.ptr A.ba A.oa) (.structTy "AVal")
  pp_val : readField? tags m (.ptr A.bpp A.opp) "AVal" "av_val" = some .null
  pp_len : readField? tags m (.ptr A.bpp A.opp) "AVal" "av_len" = some (.int .i32 0)

private theorem readField_aval_preserve_writeBytes {tags : TypeEnv} (hl : AValLayout tags)
    {m m' : Mem} {b bw : BlockId} {o ow : Int64} {bs : List MemByte}
    (hc : TypedCell tags m (.ptr b o) (.structTy "AVal"))
    (hw : m.writeBytes bw ow bs = some m')
    (hdis : DisjointRange (.ptr bw ow) bs.length (.ptr b o) 16) :
    readField? tags m' (.ptr b o) "AVal" "av_val" = readField? tags m (.ptr b o) "AVal" "av_val" ∧
    readField? tags m' (.ptr b o) "AVal" "av_len" = readField? tags m (.ptr b o) "AVal" "av_len" := by
  obtain ⟨b', o', blk, hptr, _, _, hin, _⟩ := hc
  injection hptr with h1 h2; subst b' o'
  rw [hl.size] at hin
  have h0 : 0 ≤ o.toInt := (inBounds_iff.mp hin).1
  have hbd : o.toInt.toNat + 16 ≤ blk.size := (inBounds_iff.mp hin).2
  have hlim0 : o.toInt.toNat + 0 < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blk.sizeLt
  have hlim8 : o.toInt.toNat + 8 < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blk.sizeLt
  have ho0 : Int64.ofInt (o.toInt + (0 : Nat)) = o := by
    rw [Int.ofNat_zero, Int.add_zero, int64_ofInt_toInt_self]
  have hdis_v : DisjointRange (.ptr bw ow) bs.length (.ptr b o) 8 := by
    rw [← ho0]; exact disjointRange_sub_right hdis h0 (k := 0) (m_len := 8) (by omega) hlim0
  have hdis_l : DisjointRange (.ptr bw ow) bs.length (.ptr b (Int64.ofInt (o.toInt + (8 : Nat)))) 4 :=
    disjointRange_sub_right hdis h0 (k := 8) (m_len := 4) (by omega) hlim8
  constructor
  · unfold readField?; simp only [hl.valField, bind, Option.bind, ho0]
    exact readVal_preserve_writeBytes_disjoint_ptr hw hdis_v
  · unfold readField?; simp only [hl.lenField, bind, Option.bind]
    exact readVal_preserve_writeBytes_disjoint_int hw hdis_l

private theorem url_readField_of_blocks_eq {tags : TypeEnv} {m1 m2 : Mem} {p : Val}
    {sname fname : String} (heq : ∀ b o, p = .ptr b o → m2.blocks b = m1.blocks b) :
    readField? tags m2 p sname fname = readField? tags m1 p sname fname := by
  cases p with
  | ptr b o =>
    unfold readField?
    cases hfl : fieldLayout? tags (.structTy sname) fname with
    | none => rfl
    | some p =>
      simp only [bind, Option.bind]
      unfold Sem.readVal Mem.readBytes
      simp [heq b o rfl]
  | _ => rfl

private theorem URLInv.of_blocks_eq {tags A m0 os0 m m'}
    (h : URLInv tags A m0 os0 m)
    (hle : m.nextBlock ≤ m'.nextBlock)
    (heq : ∀ x, m'.blocks x = m.blocks x) :
    URLInv tags A m0 os0 m' :=
  { next_le := Nat.le_trans h.next_le hle
    validErrno := let ⟨eb, he, hp, hk, hs⟩ := h.validErrno; ⟨eb, (heq _).trans he, hp, hk, hs⟩
    old_eq := fun x hx h0 => (heq x).trans (h.old_eq x hx h0)
    new_global := fun x blk h0 hx => h.new_global x blk h0 ((heq x).symm.trans hx)
    url_str := by rw [strlenAt_of_blocks_eq (heq A.ub)]; exact h.url_str
    protoCell := typedCell_of_blocks_eq h.protoCell (fun b _ => heq b)
    protoInit := let ⟨v, hv⟩ := h.protoInit; ⟨v, by unfold Sem.readVal Mem.readBytes at hv ⊢; simpa [heq] using hv⟩
    hostCell := typedCell_of_blocks_eq h.hostCell (fun b _ => heq b)
    portCell := typedCell_of_blocks_eq h.portCell (fun b _ => heq b)
    ppCell := typedCell_of_blocks_eq h.ppCell (fun b _ => heq b)
    appCell := typedCell_of_blocks_eq h.appCell (fun b _ => heq b)
    pp_val := (url_readField_of_blocks_eq (fun b _ _ => heq b)).trans h.pp_val
    pp_len := (url_readField_of_blocks_eq (fun b _ _ => heq b)).trans h.pp_len }

private theorem URLInv.of_memUnchanged {tags A m0 os0 m m'}
    (h : URLInv tags A m0 os0 m) (hu : MemUnchanged m m') :
    URLInv tags A m0 os0 m' :=
  h.of_blocks_eq hu.1 hu.2

private theorem URLInv.of_errnoOnly {tags A m0 os0 m m'}
    (h : URLInv tags A m0 os0 m) (hD : URLDisj A os0.errnoBlk)
    (he : ErrnoOnlyPost m os0 m' os0) :
    URLInv tags A m0 os0 m' := by
  obtain ⟨_, hle, hne, herr⟩ := he
  obtain ⟨eb, hme, hp, hk, hs⟩ := h.validErrno
  obtain ⟨eb', e, hme', hwa⟩ := herr eb hme
  refine
    { next_le := Nat.le_trans h.next_le hle
      validErrno := ⟨eb', hme', hwa.1.2.2.1 ▸ hp, hwa.1.2.2.2.1 ▸ hk, hwa.1.1 ▸ hs⟩
      old_eq := fun x hx h0 => by
        have hxe : x ≠ os0.errnoBlk := by intro heq; apply hx; simp [heq]
        exact (hne x hxe).trans (h.old_eq x hx h0)
      new_global := fun x blk h0 hx => by
        by_cases hxe : x = os0.errnoBlk
        · subst x; rw [hme'] at hx; cases hx; exact hwa.1.2.2.2.1 ▸ hk
        · exact h.new_global x blk h0 ((hne x hxe).symm.trans hx)
      url_str := by rw [strlenAt_of_blocks_eq (hne A.ub hD.u_ne_err)]; exact h.url_str
      protoCell := by
        obtain ⟨b, o, blk, hp1, hb, hpm, hin, hal⟩ := h.protoCell
        injection hp1 with hb_eq ho_eq; subst b o
        exact ⟨A.bp, A.op, blk, rfl, (hne A.bp hD.p_ne_err).trans hb, hpm, hin, hal⟩
      protoInit := let ⟨v, hv⟩ := h.protoInit; ⟨v, by
        unfold Sem.readVal Mem.readBytes at hv ⊢
        simpa [hne A.bp hD.p_ne_err] using hv⟩
      hostCell := by
        obtain ⟨b, o, blk, hp1, hb, hpm, hin, hal⟩ := h.hostCell
        injection hp1 with hb_eq ho_eq; subst b o
        exact ⟨A.bh, A.oh, blk, rfl, (hne A.bh hD.h_ne_err).trans hb, hpm, hin, hal⟩
      portCell := by
        obtain ⟨b, o, blk, hp1, hb, hpm, hin, hal⟩ := h.portCell
        injection hp1 with hb_eq ho_eq; subst b o
        exact ⟨A.bport, A.oport, blk, rfl, (hne A.bport hD.port_ne_err).trans hb, hpm, hin, hal⟩
      ppCell := by
        obtain ⟨b, o, blk, hp1, hb, hpm, hin, hal⟩ := h.ppCell
        injection hp1 with hb_eq ho_eq; subst b o
        exact ⟨A.bpp, A.opp, blk, rfl, (hne A.bpp hD.pp_ne_err).trans hb, hpm, hin, hal⟩
      appCell := by
        obtain ⟨b, o, blk, hp1, hb, hpm, hin, hal⟩ := h.appCell
        injection hp1 with hb_eq ho_eq; subst b o
        exact ⟨A.ba, A.oa, blk, rfl, (hne A.ba hD.a_ne_err).trans hb, hpm, hin, hal⟩
      pp_val := (url_readField_of_blocks_eq (fun b _ hptr => by
        injection hptr with hb _; subst b; exact hne A.bpp hD.pp_ne_err)).trans h.pp_val
      pp_len := (url_readField_of_blocks_eq (fun b _ hptr => by
        injection hptr with hb _; subst b; exact hne A.bpp hD.pp_ne_err)).trans h.pp_len }

private theorem URLInv.of_rtmpLogPost {tags A m0 os0 m m' os' args rv}
    (h : URLInv tags A m0 os0 m) (hD : URLDisj A os0.errnoBlk)
    (hp : RtmpLogPost m os0 args rv m' os') :
    os' = os0 ∧ URLInv tags A m0 os0 m' := by
  obtain ⟨_, rfl, _, hmem⟩ := hp
  refine ⟨rfl, ?_⟩
  rcases hmem with hu | herr
  · exact h.of_memUnchanged hu
  · exact h.of_errnoOnly hD herr

private theorem URLInv.of_atoiPost {tags A m0 os0 m m' os' args rv}
    (h : URLInv tags A m0 os0 m) (hD : URLDisj A os0.errnoBlk)
    (hp : AtoiPost m os0 args rv m' os') :
    os' = os0 ∧ (∃ r : BitVec 32, rv = .int .i32 r) ∧ URLInv tags A m0 os0 m' := by
  obtain ⟨rfl, _, hr, hmem⟩ := hp
  refine ⟨rfl, hr, ?_⟩
  rcases hmem with hu | herr
  · exact h.of_memUnchanged hu
  · exact h.of_errnoOnly hD herr

private theorem URLInv.of_allocAt_global {tags A m0 os0 m}
    (h : URLInv tags A m0 os0 m) {bid : BlockId} {hle : m.nextBlock ≤ bid}
    {sz al : Nat} {perm : Perm} {base : UInt64} {init : Nat → MemByte}
    {hsz : sz < ptrDiffLimit} {hal : 0 < al} {hba : base.toNat % al = 0} :
    URLInv tags A m0 os0 (allocAt m bid hle sz al perm .global base init hsz hal hba) := by
  have hne : ∀ x, m.blocks x ≠ none →
      (allocAt m bid hle sz al perm .global base init hsz hal hba).blocks x = m.blocks x := by
    intro x hx
    cases hmx : m.blocks x with
    | none => exact absurd hmx hx
    | some blk =>
      have hlt : x < m.nextBlock := C99.Proof.lt_nextBlock_of_some hmx
      exact (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hle))).trans hmx
  have hne_of_some : ∀ {x blk}, m.blocks x = some blk →
      (allocAt m bid hle sz al perm .global base init hsz hal hba).blocks x = m.blocks x :=
    fun hb => hne _ (by rw [hb]; simp)
  obtain ⟨_, hbu, _, _, _⟩ := strlenAt_spec h.url_str
  obtain ⟨eb, hbe, hpe, hke, hse⟩ := h.validErrno
  obtain ⟨_, _, _, hp_p, hbp, _, _, _⟩ := h.protoCell; injection hp_p with hb _; subst hb
  obtain ⟨_, _, _, hp_pp, hbpp, _, _, _⟩ := h.ppCell; injection hp_pp with hb _; subst hb
  refine
    { next_le := Nat.le_trans h.next_le (by rw [allocAt_nextBlock]; exact Nat.le_trans hle (Nat.le_succ _))
      validErrno := ⟨eb, (hne_of_some hbe).trans hbe, hpe, hke, hse⟩
      old_eq := fun x hx h0 => by
        have hm0 : m.blocks x ≠ none := by rw [h.old_eq x hx h0]; exact h0
        exact (hne x hm0).trans (h.old_eq x hx h0)
      new_global := fun x blk h0 hx => by
        by_cases hxb : x = bid
        · subst x; rw [allocAt_blocks_eq] at hx; cases hx; rfl
        · rw [allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hxb] at hx
          exact h.new_global x blk h0 hx
      url_str := by rw [strlenAt_of_blocks_eq (hne_of_some hbu)]; exact h.url_str
      protoCell := typedCell_of_blocks_eq h.protoCell hne
      protoInit := let ⟨v, hv⟩ := h.protoInit; ⟨v, by
        unfold Sem.readVal Mem.readBytes at hv ⊢
        simpa [hne_of_some hbp] using hv⟩
      hostCell := typedCell_of_blocks_eq h.hostCell hne
      portCell := typedCell_of_blocks_eq h.portCell hne
      ppCell := typedCell_of_blocks_eq h.ppCell hne
      appCell := typedCell_of_blocks_eq h.appCell hne
      pp_val := (url_readField_of_blocks_eq (fun b _ hp => by
        injection hp with hb _; subst b; exact hne_of_some hbpp)).trans h.pp_val
      pp_len := (url_readField_of_blocks_eq (fun b _ hp => by
        injection hp with hb _; subst b; exact hne_of_some hbpp)).trans h.pp_len }

private theorem URLInv.write_proto {tags A m0 os0 m} (hl : AValLayout tags)
    (h : URLInv tags A m0 os0 m) (hD : URLDisj A os0.errnoBlk)
    (hm0_p : m0.blocks A.bp ≠ none) (v : BitVec 32) :
    ∃ m', Sem.writeVal m A.bp A.op (.int .i32) (.int .i32 v) = some m' ∧
      URLInv tags A m0 os0 m' := by
  obtain ⟨bs, m', hbs_len, hwb, hwv, hrv, hcell'⟩ := writeCell_int32 (.inl rfl) h.protoCell v
  obtain ⟨hnext, hne, _, _, _, _, _, _, _, _⟩ := writeBytes_spec hwb
  obtain ⟨eb, hbe, hpe, hke, hse⟩ := h.validErrno
  obtain ⟨hpp_v, hpp_l⟩ := readField_aval_preserve_writeBytes hl h.ppCell hwb (by rw [hbs_len]; exact hD.p_pp)
  refine ⟨m', hwv,
    { next_le := by rw [hnext]; exact h.next_le
      validErrno := ⟨eb, (hne _ hD.p_ne_err.symm).trans hbe, hpe, hke, hse⟩
      old_eq := fun x hx h0 => by
        have hxp : x ≠ A.bp := fun heq => hx (by simp [heq])
        exact (hne x hxp).trans (h.old_eq x hx h0)
      new_global := fun x blk h0 hx => by
        have hxp : x ≠ A.bp := fun heq => hm0_p (heq ▸ h0)
        rw [hne x hxp] at hx; exact h.new_global x blk h0 hx
      url_str := strlenAt_preserve_writeBytes_disjoint h.url_str hwb (by rw [hbs_len]; exact hD.p_u)
      protoCell := hcell'
      protoInit := ⟨v, hrv⟩
      hostCell := typedCell_of_writeBytes h.hostCell hwb
      portCell := typedCell_of_writeBytes h.portCell hwb
      ppCell := typedCell_of_writeBytes h.ppCell hwb
      appCell := typedCell_of_writeBytes h.appCell hwb
      pp_val := hpp_v.trans h.pp_val
      pp_len := hpp_l.trans h.pp_len }⟩

private theorem URLInv.write_port {tags A m0 os0 m} (hl : AValLayout tags)
    (h : URLInv tags A m0 os0 m) (hD : URLDisj A os0.errnoBlk)
    (hm0_port : m0.blocks A.bport ≠ none) (v : BitVec 32) :
    ∃ m', Sem.writeVal m A.bport A.oport (.int .u32) (.int .u32 v) = some m' ∧
      URLInv tags A m0 os0 m' := by
  obtain ⟨bs, m', hbs_len, hwb, hwv, _, hcell'⟩ := writeCell_int32 (.inr rfl) h.portCell v
  obtain ⟨hnext, hne, _, _, _, _, _, _, _, _⟩ := writeBytes_spec hwb
  obtain ⟨eb, hbe, hpe, hke, hse⟩ := h.validErrno
  obtain ⟨hpp_v, hpp_l⟩ := readField_aval_preserve_writeBytes hl h.ppCell hwb (by rw [hbs_len]; exact hD.port_pp)
  obtain ⟨vp, hvp⟩ := h.protoInit
  have hvp' : Sem.readVal tags m' A.bp A.op (.int .i32) = some (.int .i32 vp) := by
    rw [readVal_preserve_writeBytes_disjoint_int hwb (by rw [hbs_len]; exact disjointRange_symm hD.p_port)]
    exact hvp
  refine ⟨m', hwv,
    { next_le := by rw [hnext]; exact h.next_le
      validErrno := ⟨eb, (hne _ hD.port_ne_err.symm).trans hbe, hpe, hke, hse⟩
      old_eq := fun x hx h0 => by
        have hxp : x ≠ A.bport := fun heq => hx (by simp [heq])
        exact (hne x hxp).trans (h.old_eq x hx h0)
      new_global := fun x blk h0 hx => by
        have hxp : x ≠ A.bport := fun heq => hm0_port (heq ▸ h0)
        rw [hne x hxp] at hx; exact h.new_global x blk h0 hx
      url_str := strlenAt_preserve_writeBytes_disjoint h.url_str hwb (by rw [hbs_len]; exact hD.port_u)
      protoCell := typedCell_of_writeBytes h.protoCell hwb
      protoInit := ⟨vp, hvp'⟩
      hostCell := typedCell_of_writeBytes h.hostCell hwb
      portCell := hcell'
      ppCell := typedCell_of_writeBytes h.ppCell hwb
      appCell := typedCell_of_writeBytes h.appCell hwb
      pp_val := hpp_v.trans h.pp_val
      pp_len := hpp_l.trans h.pp_len }⟩

private theorem URLInv.write_host {tags A m0 os0 m} (hl : AValLayout tags)
    (h : URLInv tags A m0 os0 m) (hD : URLDisj A os0.errnoBlk)
    (hm0_h : m0.blocks A.bh ≠ none)
    {v : Val} (hv : v = .null ∨ ∃ b o, v = .ptr b o) (len : BitVec 32) :
    ∃ m1 m2,
      Sem.writeVal m A.bh A.oh strTy v = some m1 ∧
      Sem.writeVal m1 A.bh (Int64.ofInt (A.oh.toInt + (8 : Nat))) (.int .i32) (.int .i32 len) = some m2 ∧
      Sem.readVal tags m2 A.bh A.oh strTy = some v ∧
      URLInv tags A m0 os0 m2 := by
  obtain ⟨_, _, blkH, hpH, _, _, hinH, _⟩ := h.hostCell; injection hpH with h1 h2; subst h1 h2
  rw [hl.size] at hinH
  have h0h : 0 ≤ A.oh.toInt := (inBounds_iff.mp hinH).1
  have hbdh : A.oh.toInt.toNat + 16 ≤ blkH.size := (inBounds_iff.mp hinH).2
  have hlim0 : A.oh.toInt.toNat + 0 < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blkH.sizeLt
  have hlim8 : A.oh.toInt.toNat + 8 < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blkH.sizeLt
  have ho0 : Int64.ofInt (A.oh.toInt + (0 : Nat)) = A.oh := by
    rw [Int.ofNat_zero, Int.add_zero, int64_ofInt_toInt_self]
  obtain ⟨bs1, m1, hbs1, hwb1, hwv1, hrv1, _, hcell1⟩ := writeAVal_val hl h.hostCell hv
  obtain ⟨bs2, m2, hbs2, hwb2, hwv2, _, hrv2, hcell2⟩ := writeAVal_len hl hcell1 len
  have hrv2_val : Sem.readVal tags m2 A.bh A.oh strTy = some v := by
    have hrf := hrv2.trans hrv1
    unfold readField? at hrf
    simp only [hl.valField, bind, Option.bind, ho0] at hrf
    exact hrf
  obtain ⟨hnext1, hne1, _, _, _, _, _, _, _, _⟩ := writeBytes_spec hwb1
  obtain ⟨hnext2, hne2, _, _, _, _, _, _, _, _⟩ := writeBytes_spec hwb2
  obtain ⟨eb, hbe, hpe, hke, hse⟩ := h.validErrno
  have hdis1 : ∀ {p2 n2}, DisjointRange (.ptr A.bh A.oh) 16 p2 n2 →
      DisjointRange (.ptr A.bh A.oh) bs1.length p2 n2 := fun hd => by
    rw [hbs1, ← ho0]; exact disjointRange_sub_left hd h0h (k := 0) (m_len := 8) (by omega) hlim0
  have hdis2 : ∀ {p2 n2}, DisjointRange (.ptr A.bh A.oh) 16 p2 n2 →
      DisjointRange (.ptr A.bh (Int64.ofInt (A.oh.toInt + (8 : Nat)))) bs2.length p2 n2 := fun hd => by
    rw [hbs2]; exact disjointRange_sub_left hd h0h (k := 8) (m_len := 4) (by omega) hlim8
  obtain ⟨hpp_v1, hpp_l1⟩ := readField_aval_preserve_writeBytes hl h.ppCell hwb1 (hdis1 hD.h_pp)
  have hppCell1 := typedCell_of_writeBytes h.ppCell hwb1
  obtain ⟨hpp_v2, hpp_l2⟩ := readField_aval_preserve_writeBytes hl hppCell1 hwb2 (hdis2 hD.h_pp)
  obtain ⟨vp, hvp⟩ := h.protoInit
  have hvp1 : Sem.readVal tags m1 A.bp A.op (.int .i32) = some (.int .i32 vp) := by
    rw [readVal_preserve_writeBytes_disjoint_int hwb1 (hdis1 (disjointRange_symm hD.p_h))]; exact hvp
  have hvp2 : Sem.readVal tags m2 A.bp A.op (.int .i32) = some (.int .i32 vp) := by
    rw [readVal_preserve_writeBytes_disjoint_int hwb2 (hdis2 (disjointRange_symm hD.p_h))]; exact hvp1
  refine ⟨m1, m2, hwv1, hwv2, hrv2_val,
    { next_le := by rw [hnext2, hnext1]; exact h.next_le
      validErrno := ⟨eb, (hne2 _ hD.h_ne_err.symm).trans ((hne1 _ hD.h_ne_err.symm).trans hbe), hpe, hke, hse⟩
      old_eq := fun x hx h0 => by
        have hxh : x ≠ A.bh := fun heq => hx (by simp [heq])
        exact (hne2 x hxh).trans ((hne1 x hxh).trans (h.old_eq x hx h0))
      new_global := fun x blk h0 hx => by
        have hxh : x ≠ A.bh := fun heq => hm0_h (heq ▸ h0)
        rw [hne2 x hxh, hne1 x hxh] at hx; exact h.new_global x blk h0 hx
      url_str := strlenAt_preserve_writeBytes_disjoint
        (strlenAt_preserve_writeBytes_disjoint h.url_str hwb1 (hdis1 hD.h_u)) hwb2 (hdis2 hD.h_u)
      protoCell := typedCell_of_writeBytes (typedCell_of_writeBytes h.protoCell hwb1) hwb2
      protoInit := ⟨vp, hvp2⟩
      hostCell := hcell2
      portCell := typedCell_of_writeBytes (typedCell_of_writeBytes h.portCell hwb1) hwb2
      ppCell := typedCell_of_writeBytes hppCell1 hwb2
      appCell := typedCell_of_writeBytes (typedCell_of_writeBytes h.appCell hwb1) hwb2
      pp_val := hpp_v2.trans (hpp_v1.trans h.pp_val)
      pp_len := hpp_l2.trans (hpp_l1.trans h.pp_len) }⟩

private theorem URLInv.write_app {tags A m0 os0 m} (hl : AValLayout tags)
    (h : URLInv tags A m0 os0 m) (hD : URLDisj A os0.errnoBlk)
    (hm0_a : m0.blocks A.ba ≠ none)
    {v : Val} (hv : v = .null ∨ ∃ b o, v = .ptr b o) (len : BitVec 32) :
    ∃ m1 m2,
      Sem.writeVal m A.ba A.oa strTy v = some m1 ∧
      Sem.writeVal m1 A.ba (Int64.ofInt (A.oa.toInt + (8 : Nat))) (.int .i32) (.int .i32 len) = some m2 ∧
      URLInv tags A m0 os0 m2 := by
  obtain ⟨_, _, blkA, hpA, _, _, hinA, _⟩ := h.appCell; injection hpA with h1 h2; subst h1 h2
  rw [hl.size] at hinA
  have h0a : 0 ≤ A.oa.toInt := (inBounds_iff.mp hinA).1
  have hbda : A.oa.toInt.toNat + 16 ≤ blkA.size := (inBounds_iff.mp hinA).2
  have hlim0 : A.oa.toInt.toNat + 0 < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blkA.sizeLt
  have hlim8 : A.oa.toInt.toNat + 8 < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blkA.sizeLt
  have ho0 : Int64.ofInt (A.oa.toInt + (0 : Nat)) = A.oa := by
    rw [Int.ofNat_zero, Int.add_zero, int64_ofInt_toInt_self]
  obtain ⟨bs1, m1, hbs1, hwb1, hwv1, _, _, hcell1⟩ := writeAVal_val hl h.appCell hv
  obtain ⟨bs2, m2, hbs2, hwb2, hwv2, _, _, hcell2⟩ := writeAVal_len hl hcell1 len
  obtain ⟨hnext1, hne1, _, _, _, _, _, _, _, _⟩ := writeBytes_spec hwb1
  obtain ⟨hnext2, hne2, _, _, _, _, _, _, _, _⟩ := writeBytes_spec hwb2
  obtain ⟨eb, hbe, hpe, hke, hse⟩ := h.validErrno
  have hdis1 : ∀ {p2 n2}, DisjointRange (.ptr A.ba A.oa) 16 p2 n2 →
      DisjointRange (.ptr A.ba A.oa) bs1.length p2 n2 := fun hd => by
    rw [hbs1, ← ho0]; exact disjointRange_sub_left hd h0a (k := 0) (m_len := 8) (by omega) hlim0
  have hdis2 : ∀ {p2 n2}, DisjointRange (.ptr A.ba A.oa) 16 p2 n2 →
      DisjointRange (.ptr A.ba (Int64.ofInt (A.oa.toInt + (8 : Nat)))) bs2.length p2 n2 := fun hd => by
    rw [hbs2]; exact disjointRange_sub_left hd h0a (k := 8) (m_len := 4) (by omega) hlim8
  obtain ⟨hpp_v1, hpp_l1⟩ := readField_aval_preserve_writeBytes hl h.ppCell hwb1 (hdis1 (disjointRange_symm hD.pp_a))
  have hppCell1 := typedCell_of_writeBytes h.ppCell hwb1
  obtain ⟨hpp_v2, hpp_l2⟩ := readField_aval_preserve_writeBytes hl hppCell1 hwb2 (hdis2 (disjointRange_symm hD.pp_a))
  obtain ⟨vp, hvp⟩ := h.protoInit
  have hvp1 : Sem.readVal tags m1 A.bp A.op (.int .i32) = some (.int .i32 vp) := by
    rw [readVal_preserve_writeBytes_disjoint_int hwb1 (hdis1 (disjointRange_symm hD.p_a))]; exact hvp
  have hvp2 : Sem.readVal tags m2 A.bp A.op (.int .i32) = some (.int .i32 vp) := by
    rw [readVal_preserve_writeBytes_disjoint_int hwb2 (hdis2 (disjointRange_symm hD.p_a))]; exact hvp1
  refine ⟨m1, m2, hwv1, hwv2,
    { next_le := by rw [hnext2, hnext1]; exact h.next_le
      validErrno := ⟨eb, (hne2 _ hD.a_ne_err.symm).trans ((hne1 _ hD.a_ne_err.symm).trans hbe), hpe, hke, hse⟩
      old_eq := fun x hx h0 => by
        have hxa : x ≠ A.ba := fun heq => hx (by simp [heq])
        exact (hne2 x hxa).trans ((hne1 x hxa).trans (h.old_eq x hx h0))
      new_global := fun x blk h0 hx => by
        have hxa : x ≠ A.ba := fun heq => hm0_a (heq ▸ h0)
        rw [hne2 x hxa, hne1 x hxa] at hx; exact h.new_global x blk h0 hx
      url_str := strlenAt_preserve_writeBytes_disjoint
        (strlenAt_preserve_writeBytes_disjoint h.url_str hwb1 (hdis1 hD.a_u)) hwb2 (hdis2 hD.a_u)
      protoCell := typedCell_of_writeBytes (typedCell_of_writeBytes h.protoCell hwb1) hwb2
      protoInit := ⟨vp, hvp2⟩
      hostCell := typedCell_of_writeBytes (typedCell_of_writeBytes h.hostCell hwb1) hwb2
      portCell := typedCell_of_writeBytes (typedCell_of_writeBytes h.portCell hwb1) hwb2
      ppCell := typedCell_of_writeBytes hppCell1 hwb2
      appCell := hcell2
      pp_val := hpp_v2.trans (hpp_v1.trans h.pp_val)
      pp_len := hpp_l2.trans (hpp_l1.trans h.pp_len) }⟩

private theorem URLInv.to_early_post {tags A m0 os0 m}
    (h : URLInv tags A m0 os0 m) (ret : BitVec IntKind.i32.bits) (hret : ret = 0 ∨ ret = 1) :
    ParseURLSpecPost tags m0 os0
      [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
       .ptr A.bpp A.opp, .ptr A.ba A.oa] (.int .i32 ret) m os0 := by
  have hret' : Int32.ofBitVec ret = 0 ∨ Int32.ofBitVec ret = 1 := by
    rcases hret with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  refine ⟨rfl, ⟨ret, rfl⟩, _, _, _, _, _, _, ret, rfl, rfl, ⟨hret', ?_⟩, ?_, h.validErrno⟩
  · refine ⟨⟨.null, 0, h.pp_val, h.pp_len, .inl ⟨rfl, rfl⟩⟩, fun b blk hn hs hk => ?_⟩
    have hg := h.new_global b blk hn hs
    rw [hk] at hg; cases hg
  · constructor
    · intro b hb hnot
      have hnot_in : b ∉ [A.bp, A.bh, A.bport, A.bpp, A.ba, os0.errnoBlk] := by
        intro hmem; apply hnot
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
        · exact .inl (by simp [PtrBlock])
        · exact .inl (by simp [PtrBlock])
        · exact .inl (by simp [PtrBlock])
        · exact .inl (by simp [PtrBlock])
        · exact .inl (by simp [PtrBlock])
        · exact .inr (.inl rfl)
      exact h.old_eq b hnot_in (Option.isSome_iff_ne_none.mp hb)
    · intro b blk hn _ hnot
      exact False.elim (hnot (.inr (.inr (by simp [hn]))))

/-! ## 3. Reusable VCGen Helpers (`RTMP_Log`, `strchr`, `ptr` ops) -/

private theorem url_vcCast_ptr {m : Mem} {ty : CTy} {b : BlockId} {o : Int64} {el : CTy}
    (hty : ty.unqual = .ptr el) {K : Val → CTy → Prop} (hk : K (.ptr b o) ty) :
    vcCast m ty (.ptr b o) K := by
  unfold vcCast vcPureCast?
  dsimp only
  rw [hty]
  exact hk

private theorem url_vcCast_str_opt {m : Mem} {v : Val}
    (hv : v = .null ∨ ∃ b o, v = .ptr b o) {K : Val → CTy → Prop} (hk : K v strTy) :
    vcCast m strTy v K := by
  rcases hv with rfl | ⟨b, o, rfl⟩
  · unfold vcCast vcPureCast?; simp [strTy, CTy.isVoid, CTy.unqual, CTy.intKind?, hk]
  · exact url_vcCast_ptr (el := .int .i8) rfl hk

private theorem url_vcCast_i32 {m : Mem} {v : BitVec IntKind.i32.bits}
    {K : Val → CTy → Prop} (hk : K (.int .i32 v) (.int .i32)) :
    vcCast m (.int .i32) (.int .i32 v) K := by
  have hbv : BitVec.ofInt IntKind.i32.bits v.toInt = v := BitVec.ofInt_toInt
  unfold vcCast vcPureCast? valIntNum Sem.ofIntCast
  simp only [CTy.isVoid, CTy.unqual, CTy.intKind?, IntKind.signed,
    Bool.false_eq_true, ↓reduceIte, hbv]
  exact hk

private theorem url_vcBindVal {v : Val} {K : Val → Prop} (hk : K v) :
    vcBindVal v K := by
  cases v <;> simp [vcBindVal, hk]

private theorem url_evalPtrAdd_const {tags : TypeEnv} {m : Mem} {b : BlockId} {uo : Int64}
    {ulen idx k : Nat} {el : CTy}
    (hstr : m.strlenAt b uo = some ulen) (hidx : idx + k ≤ ulen)
    (hel : el.unqual = .int .i8) (hk31 : k < 2 ^ 31) :
    Sem.applyBinary strict tags m .add (.ptr b (Int64.ofInt (uo.toInt + idx))) (.ptr el)
      (.int .i32 (BitVec.ofInt IntKind.i32.bits k)) (.int .i32) =
      some (.ptr b (Int64.ofInt (uo.toInt + ((idx + k : Nat) : Int))), .ptr el) := by
  obtain ⟨blk, hb, h0, hlt, _, _⟩ := strlenAt_full hstr
  have hlim : uo.toInt.toNat + idx < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blk.sizeLt
  have hi := int64_ofInt_add_toInt h0 hlim
  have hki : (BitVec.ofInt IntKind.i32.bits k).toInt = k := by
    change (BitVec.ofInt 32 k).toInt = k
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hadd := evalPtrAdd_i8 (cfg := strict) (tags := tags) (el := el) (idx := k)
    hel hb (by rw [hi]; omega) (by rw [hi]; omega)
  rw [hi, show uo.toInt + ↑idx + ↑k = uo.toInt + ↑(idx + k) by omega] at hadd
  unfold Sem.applyBinary
  simp only [CTy.isPtr, CTy.unqual, Sem.valAsInt?, IntKind.signed, Bool.true_or, ↓reduceIte,
    hki, hadd, Option.map_some]

private theorem url_evalPtrAdd_i64 {tags : TypeEnv} {m : Mem} {b : BlockId} {uo : Int64}
    {ulen idx : Nat} {k : Nat} {el : CTy}
    (hstr : m.strlenAt b uo = some ulen) (hidx : idx + k ≤ ulen)
    (hel : el.unqual = .int .i8) :
    Sem.applyBinary strict tags m .add (.ptr b (Int64.ofInt (uo.toInt + idx))) (.ptr el)
      (.int .i64 (BitVec.ofInt IntKind.i64.bits k)) (.int .i64) =
      some (.ptr b (Int64.ofInt (uo.toInt + ((idx + k : Nat) : Int))), .ptr el) := by
  obtain ⟨blk, hb, h0, hlt, _, _⟩ := strlenAt_full hstr
  have hlim_k : k < 2 ^ 63 := by have := blk.sizeLt; have := ptrDiffLimit_eq; omega
  have hlim : uo.toInt.toNat + idx < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blk.sizeLt
  have hi := int64_ofInt_add_toInt h0 hlim
  have hki : (BitVec.ofInt IntKind.i64.bits k).toInt = k := by
    change (BitVec.ofInt 64 k).toInt = k
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hadd := evalPtrAdd_i8 (cfg := strict) (tags := tags) (el := el) (idx := k)
    hel hb (by rw [hi]; omega) (by rw [hi]; omega)
  rw [hi, show uo.toInt + ↑idx + ↑k = uo.toInt + ↑(idx + k) by omega] at hadd
  unfold Sem.applyBinary
  simp only [CTy.isPtr, CTy.unqual, Sem.valAsInt?, IntKind.signed, Bool.true_or, ↓reduceIte,
    hki, hadd, Option.map_some]

private theorem url_evalPtrDiff {tags : TypeEnv} {m : Mem} {b : BlockId} {uo : Int64}
    {ulen i1 i2 : Nat} {el1 el2 : CTy}
    (hstr : m.strlenAt b uo = some ulen) (hi1 : i1 ≤ ulen) (hi2 : i2 ≤ ulen)
    (hel1 : el1.unqual = .int .i8) :
    Sem.applyBinary strict tags m .sub (.ptr b (Int64.ofInt (uo.toInt + i1))) (.ptr el1)
      (.ptr b (Int64.ofInt (uo.toInt + i2))) (.ptr el2) =
      some (.int .i64 (BitVec.ofInt IntKind.i64.bits ((i1 : Int) - (i2 : Int))), .int .i64) := by
  obtain ⟨blk, hb, h0, hlt, _, _⟩ := strlenAt_full hstr
  have hlim1 : uo.toInt.toNat + i1 < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blk.sizeLt
  have hlim2 : uo.toInt.toNat + i2 < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blk.sizeLt
  have ho1 := int64_ofInt_add_toInt h0 hlim1
  have ho2 := int64_ofInt_add_toInt h0 hlim2
  have hdiff := evalPtrDiff_i8 (cfg := strict) (tags := tags) (el := el1) hel1 hb
    ⟨by rw [ho1]; omega, by rw [ho1]; omega⟩ ⟨by rw [ho2]; omega, by rw [ho2]; omega⟩
  rw [ho1, ho2, show uo.toInt + ↑i1 - (uo.toInt + ↑i2) = (i1 : Int) - (i2 : Int) by omega] at hdiff
  unfold Sem.applyBinary
  simp only [CTy.isPtr, CTy.unqual, Bool.true_or, Bool.and_true, ↓reduceIte, hdiff, Option.map_some]

private theorem url_int64_toInt_nat {ulen k : Nat} {m : Mem} {b : BlockId} {uo : Int64}
    (hstr : m.strlenAt b uo = some ulen) (hk : k ≤ ulen) :
    (BitVec.ofInt IntKind.i64.bits k).toInt = k := by
  obtain ⟨blk, _, _, hlt, _, _⟩ := strlenAt_full hstr
  have := blk.sizeLt; have := ptrDiffLimit_eq
  change (BitVec.ofInt 64 k).toInt = k
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem url_vcIntBinOp_i8_eq_i32 (v1 : BitVec IntKind.i8.bits) (v2 : BitVec IntKind.i32.bits) :
    vcIntBinOp .eq .i8 v1 .i32 v2 =
      (True, .int .i32 (if v1.toInt = v2.toInt then 1 else 0), .int .i32) := by
  have hua : IntKind.i8.usualArith .i32 = .i32 := rfl
  have hb1 : v1.toInt.bmod (2 ^ IntKind.i32.bits) = v1.toInt := by
    have h1ge : -(2 ^ 7 : Int) ≤ v1.toInt := BitVec.le_toInt v1
    have h1lt : v1.toInt < 2 ^ 7 := @BitVec.toInt_lt 8 v1
    exact Int.bmod_eq_of_le (by change -(2 ^ 31 : Int) ≤ _; omega) (by change _ < (2 ^ 31 : Int); omega)
  have hb2 : v2.toInt.bmod (2 ^ IntKind.i32.bits) = v2.toInt := by
    have h2ge : -(2 ^ 31 : Int) ≤ v2.toInt := BitVec.le_toInt v2
    have h2lt : v2.toInt < 2 ^ 31 := @BitVec.toInt_lt 32 v2
    exact Int.bmod_eq_of_le (by change -(2 ^ 31 : Int) ≤ _; omega) (by change _ < (2 ^ 31 : Int); omega)
  unfold vcIntBinOp VCGen.valIntNum
  simp [hua, IntKind.signed, Sem.cmpOrd, hb1, hb2]

private theorem url_vcIntBinOp_i64_cmp_i32 (op : BinOp) (hop : op = .gt ∨ op = .lt)
    (v1 : BitVec IntKind.i64.bits) (v2 : BitVec IntKind.i32.bits) :
    vcIntBinOp op .i64 v1 .i32 v2 =
      (True, .int .i32 (if Sem.cmpOrd op v1.toInt v2.toInt then 1 else 0), .int .i32) := by
  have hua : IntKind.i64.usualArith .i32 = .i64 := rfl
  have hb2 : v2.toInt.bmod (2 ^ IntKind.i64.bits) = v2.toInt := by
    have h2ge : -(2 ^ 31 : Int) ≤ v2.toInt := BitVec.le_toInt v2
    have h2lt : v2.toInt < 2 ^ 31 := @BitVec.toInt_lt 32 v2
    exact Int.bmod_eq_of_le (by change -(2 ^ 63 : Int) ≤ _; omega) (by change _ < (2 ^ 63 : Int); omega)
  unfold vcIntBinOp VCGen.valIntNum
  rcases hop with rfl | rfl <;> simp [hua, IntKind.signed, hb2]

private theorem url_vcIntBinOp_i32_eq_0 (v : BitVec IntKind.i32.bits) :
    vcIntBinOp .eq .i32 v .i32 0 =
      (True, .int .i32 (if v.toInt = 0 then 1 else 0), .int .i32) := by
  have hua : IntKind.i32.usualArith .i32 = .i32 := rfl
  have hb1 : v.toInt.bmod (2 ^ IntKind.i32.bits) = v.toInt :=
    Int.bmod_eq_of_le (BitVec.le_toInt v) (@BitVec.toInt_lt 32 v)
  unfold vcIntBinOp VCGen.valIntNum
  simp [hua, IntKind.signed, Sem.cmpOrd, hb1]

private theorem url_vcIntBinOp_i64_lt_i64 (v1 v2 : BitVec IntKind.i64.bits) :
    vcIntBinOp .lt .i64 v1 .i64 v2 =
      (True, .int .i32 (if decide (v1.toInt < v2.toInt) then 1 else 0), .int .i32) := by
  have hua : IntKind.i64.usualArith .i64 = .i64 := rfl
  have hb1 : v1.toInt.bmod (2 ^ IntKind.i64.bits) = v1.toInt :=
    Int.bmod_eq_of_le (BitVec.le_toInt v1) (@BitVec.toInt_lt 64 v1)
  have hb2 : v2.toInt.bmod (2 ^ IntKind.i64.bits) = v2.toInt :=
    Int.bmod_eq_of_le (BitVec.le_toInt v2) (@BitVec.toInt_lt 64 v2)
  unfold vcIntBinOp VCGen.valIntNum
  simp [hua, IntKind.signed, Sem.cmpOrd, hb1, hb2]

private theorem url_vcIntBinOp_u32_gt_i32 (v1 : BitVec IntKind.u32.bits) (k : Nat) (hk : k < 2 ^ 31) :
    vcIntBinOp .gt .u32 v1 .i32 (BitVec.ofInt IntKind.i32.bits k) =
      (True, .int .i32 (if decide ((k : Int) < (v1.toNat : Int)) then 1 else 0), .int .i32) := by
  have hua : IntKind.u32.usualArith .i32 = .u32 := rfl
  have hki : (BitVec.ofInt IntKind.i32.bits k).toInt = k := by
    change (BitVec.ofInt 32 k).toInt = k
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hlt1 : v1.toNat < 2 ^ 32 := v1.isLt
  have h1 : (BitVec.ofInt IntKind.u32.bits (v1.toNat : Int)).toNat = v1.toNat := by
    change (BitVec.ofInt 32 (v1.toNat : Int)).toNat = v1.toNat
    rw [BitVec.toNat_ofInt]; change ((v1.toNat : Int) % (2 ^ 32 : Int)).toNat = v1.toNat; omega
  have h2 : (BitVec.ofInt IntKind.u32.bits (k : Int)).toNat = k := by
    change (BitVec.ofInt 32 (k : Int)).toNat = k
    rw [BitVec.toNat_ofInt]; change ((k : Int) % (2 ^ 32 : Int)).toNat = k; omega
  unfold vcIntBinOp VCGen.valIntNum
  dsimp only
  rw [hua, hki]
  simp only [IntKind.signed, Sem.cmpOrd, Bool.false_eq_true, ↓reduceIte, h1, h2]

private theorem url_vcIntBinOp_u64_eq_i32 (v1 : BitVec IntKind.u64.bits) (k : Nat) (hk : k < 2 ^ 31) :
    vcIntBinOp .eq .u64 v1 .i32 (BitVec.ofInt IntKind.i32.bits k) =
      (True, .int .i32 (if (v1.toNat : Int) = (k : Int) then 1 else 0), .int .i32) := by
  have hua : IntKind.u64.usualArith .i32 = .u64 := rfl
  have hki : (BitVec.ofInt IntKind.i32.bits k).toInt = k := by
    change (BitVec.ofInt 32 k).toInt = k
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hlt1 : v1.toNat < 2 ^ 64 := v1.isLt
  have h1 : (BitVec.ofInt IntKind.u64.bits (v1.toNat : Int)).toNat = v1.toNat := by
    change (BitVec.ofInt 64 (v1.toNat : Int)).toNat = v1.toNat
    rw [BitVec.toNat_ofInt]; change ((v1.toNat : Int) % (2 ^ 64 : Int)).toNat = v1.toNat; omega
  have h2 : (BitVec.ofInt IntKind.u64.bits (k : Int)).toNat = k := by
    change (BitVec.ofInt 64 (k : Int)).toNat = k
    rw [BitVec.toNat_ofInt]; change ((k : Int) % (2 ^ 64 : Int)).toNat = k; omega
  unfold vcIntBinOp VCGen.valIntNum
  dsimp only
  rw [hua, hki]
  simp only [IntKind.signed, Sem.cmpOrd, Bool.false_eq_true, ↓reduceIte, h1, h2, beq_iff_eq, decide_eq_true_eq]

private theorem url_coerce_rtmpLog (m : Mem) (lvl : BitVec IntKind.i32.bits) (bid : BlockId)
    (rest : List (Val × CTy)) :
    Sem.coerceCallArgs m [.int .i32, .ptr (.const_ (.int .i8))] true
      ((.int .i32 lvl, .int .i32) :: (.ptr bid 0, .ptr (.const_ (.int .i8))) :: rest) =
      some (.int .i32 lvl :: .ptr bid 0 :: rest.map fun (v, _) => Sem.promoteVariadicArg v) := by
  have hci : Sem.castVal m (.int .i32) (.int .i32 lvl) = some (.int .i32 lvl) := by
    unfold Sem.castVal Sem.ofIntCast
    simp only [CTy.unqual, CTy.isVoid, CTy.intKind?, IntKind.signed,
      Bool.false_eq_true, ↓reduceIte, BitVec.ofInt_toInt]
  have hcp : Sem.castVal m (.ptr (.const_ (.int .i8))) (.ptr bid 0) = some (.ptr bid 0) := rfl
  unfold Sem.coerceCallArgs
  have hle : (0 + 1 + 1 ≤ rest.length + 1 + 1) := by omega
  simp only [↓reduceIte, List.length, hle, guard_true, List.take_succ_cons,
    List.take_zero, List.drop_succ_cons, List.drop_zero, List.zip_cons_cons, List.zip_nil_right,
    List.mapM_cons, List.mapM_nil, hci, hcp, bind, Option.bind, pure, Pure.pure,
    List.cons_append, List.nil_append]

/-- Discharge `RTMP_Log(lvl, fmtLit)` (0 variadic args) preserving `URLInv`. -/
private theorem url_rtmpLog_0 {prog : Prog} {baseEnv : Env}
    (hP : ParseurlProgFacts prog baseEnv) (hgenv : prog.globalEnv = baseEnv)
    (hfn_log : prog.fns "RTMP_Log" = none)
    (hfn_pp : prog.fns "RTMP_ParsePlaypath" = some parseurlTU_fn_RTMP_ParsePlaypath)
    {A : URLAddrs} {m0 m : Mem} {os0 : OSState}
    (hinv : URLInv prog.tags A m0 os0 m) (hD : URLDisj A os0.errnoBlk)
    {lvlName fmtStr : String} {lvlVal : Int}
    (hlvl_none : baseEnv.lookup lvlName = none)
    (hlvl_enum : Sem.enumConst? prog.tags lvlName = some lvlVal)
    (hfmt_sz : fmtStr.utf8ByteSize + 1 < ptrDiffLimit)
    (hfmt_nonnul : ∀ i < fmtStr.utf8ByteSize, (fmtStr.toUTF8[i]?).getD 0 ≠ 0)
    (hfmt_nopct : Libc.hasPctN fmtStr.toUTF8.data.toList = false)
    {regs : RegEnv} (hreg_log : regs.lookup "RTMP_Log" = none)
    (hreg_lvl : regs.lookup lvlName = none)
    {k : ContPost}
    (hk : ∀ m', URLInv prog.tags A m0 os0 m' →
      k.normal { regs := regs, stack := [], mem := m', os := os0 }) :
    vcStmtGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
      k { regs := regs, stack := [], mem := m, os := os0 }
      (.expr (.call (.var "RTMP_Log") [.var lvlName, .strLit fmtStr])) := by
  have hlog_ng := hP.noGlobal "RTMP_Log" (by simp)
  have hlog_ne := hP.noEnum "RTMP_Log" (by simp)
  have hproto_log := hP.proto_RTMP_Log
  iterate 8 vc_unfold
  simp only [hreg_log, vcVarCont_none, hlog_ng, hlog_ne, hproto_log,
    parseurlModSpecs, rtmpLogSpec, CallSpec.of_rel,
    Option.map_some, List.map, CTy.unqual, cstrTy]
  refine ⟨trivial, trivial, trivial, trivial, ?_⟩
  iterate 6 vc_unfold
  simp only [hreg_lvl, vcVarCont_none, hlvl_none, hlvl_enum]
  iterate 4 vc_unfold
  refine ⟨hfmt_sz, fun bid hle base => ?_⟩
  let m1 := allocAt m bid hle (fmtStr.utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte ((fmtStr.toUTF8[i]?).getD 0)) hfmt_sz (by decide) (Nat.mod_one _)
  have hinv1 : URLInv prog.tags A m0 os0 m1 := hinv.of_allocAt_global
  have hfmt1 : Libc.printfFmtOk m1 bid 0 := (allocAt_strLit_props hfmt_sz hfmt_nonnul).2.2 hfmt_nopct
  iterate 4 vc_unfold
  rw [url_coerce_rtmpLog m1 _ bid []]; dsimp only [List.map]
  refine ⟨⟨hinv1.validErrno.toValidErrno, _, bid, 0, [], rfl, hfmt1⟩, fun rv m' os' hpost => ?_⟩
  obtain ⟨rfl, hinv'⟩ := hinv1.of_rtmpLogPost hD hpost
  exact hk m' hinv'

/-- Discharge `RTMP_Log(lvl, fmtLit, arg1)` (1 `int` variadic arg) preserving `URLInv`. -/
private theorem url_rtmpLog_1_i32 {prog : Prog} {baseEnv : Env}
    (hP : ParseurlProgFacts prog baseEnv) (hgenv : prog.globalEnv = baseEnv)
    (hfn_log : prog.fns "RTMP_Log" = none)
    (hfn_pp : prog.fns "RTMP_ParsePlaypath" = some parseurlTU_fn_RTMP_ParsePlaypath)
    {A : URLAddrs} {m0 m : Mem} {os0 : OSState}
    (hinv : URLInv prog.tags A m0 os0 m) (hD : URLDisj A os0.errnoBlk)
    {lvlName fmtStr : String} {lvlVal : Int} {argExpr : CExpr} {argVal : BitVec IntKind.i32.bits}
    (hlvl_none : baseEnv.lookup lvlName = none)
    (hlvl_enum : Sem.enumConst? prog.tags lvlName = some lvlVal)
    (hfmt_sz : fmtStr.utf8ByteSize + 1 < ptrDiffLimit)
    (hfmt_nonnul : ∀ i < fmtStr.utf8ByteSize, (fmtStr.toUTF8[i]?).getD 0 ≠ 0)
    (hfmt_nopct : Libc.hasPctN fmtStr.toUTF8.data.toList = false)
    {regs : RegEnv} (hreg_log : regs.lookup "RTMP_Log" = none)
    (hreg_lvl : regs.lookup lvlName = none)
    (harg : ∀ (m1 : Mem) (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop),
      URLInv prog.tags A m0 os0 m1 →
      (∀ x, m.blocks x ≠ none → m1.blocks x = m.blocks x) →
      K (.int .i32 argVal) (.int .i32) { regs := regs, stack := [], mem := m1, os := os0 } [] [] →
      vcExprR prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv
        { regs := regs, stack := [], mem := m1, os := os0 } [] [] argExpr K)
    {k : ContPost}
    (hk : ∀ m', URLInv prog.tags A m0 os0 m' →
      k.normal { regs := regs, stack := [], mem := m', os := os0 }) :
    vcStmtGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
      k { regs := regs, stack := [], mem := m, os := os0 }
      (.expr (.call (.var "RTMP_Log") [.var lvlName, .strLit fmtStr, argExpr])) := by
  have hlog_ng := hP.noGlobal "RTMP_Log" (by simp)
  have hlog_ne := hP.noEnum "RTMP_Log" (by simp)
  have hproto_log := hP.proto_RTMP_Log
  iterate 8 vc_unfold
  simp only [hreg_log, vcVarCont_none, hlog_ng, hlog_ne, hproto_log,
    parseurlModSpecs, rtmpLogSpec, CallSpec.of_rel,
    Option.map_some, List.map, CTy.unqual, cstrTy]
  refine ⟨trivial, trivial, trivial, trivial, ?_⟩
  iterate 6 vc_unfold
  simp only [hreg_lvl, vcVarCont_none, hlvl_none, hlvl_enum]
  iterate 4 vc_unfold
  refine ⟨hfmt_sz, fun bid hle base => ?_⟩
  let m1 := allocAt m bid hle (fmtStr.utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte ((fmtStr.toUTF8[i]?).getD 0)) hfmt_sz (by decide) (Nat.mod_one _)
  have hinv1 : URLInv prog.tags A m0 os0 m1 := hinv.of_allocAt_global
  have hm1_eq : ∀ x, m.blocks x ≠ none → m1.blocks x = m.blocks x := fun x hx => by
    cases hmx : m.blocks x with
    | none => exact absurd hmx hx
    | some blk =>
      have hlt : x < m.nextBlock := C99.Proof.lt_nextBlock_of_some hmx
      exact (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hle))).trans hmx
  have hfmt1 : Libc.printfFmtOk m1 bid 0 := (allocAt_strLit_props hfmt_sz hfmt_nonnul).2.2 hfmt_nopct
  iterate 2 vc_unfold
  apply harg m1 _ hinv1 hm1_eq
  iterate 4 vc_unfold
  rw [url_coerce_rtmpLog m1 _ bid [(.int .i32 argVal, .int .i32)]]
  dsimp only [List.map]
  refine ⟨⟨hinv1.validErrno.toValidErrno, _, bid, 0, _, rfl, hfmt1⟩, fun rv m' os' hpost => ?_⟩
  obtain ⟨rfl, hinv'⟩ := hinv1.of_rtmpLogPost hD hpost
  exact hk m' hinv'

/-- Discharge `RTMP_Log(lvl, fmtLit, arg1, arg2)` (int + ptr variadic args) preserving `URLInv`. -/
private theorem url_rtmpLog_2_i32_ptr {prog : Prog} {baseEnv : Env}
    (hP : ParseurlProgFacts prog baseEnv) (hgenv : prog.globalEnv = baseEnv)
    (hfn_log : prog.fns "RTMP_Log" = none)
    (hfn_pp : prog.fns "RTMP_ParsePlaypath" = some parseurlTU_fn_RTMP_ParsePlaypath)
    {A : URLAddrs} {m0 m : Mem} {os0 : OSState}
    (hinv : URLInv prog.tags A m0 os0 m) (hD : URLDisj A os0.errnoBlk)
    {lvlName fmtStr : String} {lvlVal : Int} {arg1Expr arg2Expr : CExpr}
    {arg1Val : BitVec IntKind.i32.bits} {arg2Val : Val} {arg2Ty : CTy}
    (hlvl_none : baseEnv.lookup lvlName = none)
    (hlvl_enum : Sem.enumConst? prog.tags lvlName = some lvlVal)
    (hfmt_sz : fmtStr.utf8ByteSize + 1 < ptrDiffLimit)
    (hfmt_nonnul : ∀ i < fmtStr.utf8ByteSize, (fmtStr.toUTF8[i]?).getD 0 ≠ 0)
    (hfmt_nopct : Libc.hasPctN fmtStr.toUTF8.data.toList = false)
    {regs : RegEnv} (hreg_log : regs.lookup "RTMP_Log" = none)
    (hreg_lvl : regs.lookup lvlName = none)
    (harg1 : ∀ (m1 : Mem) (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop),
      URLInv prog.tags A m0 os0 m1 →
      K (.int .i32 arg1Val) (.int .i32) { regs := regs, stack := [], mem := m1, os := os0 } [] [] →
      vcExprR prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv
        { regs := regs, stack := [], mem := m1, os := os0 } [] [] arg1Expr K)
    (harg2 : ∀ (m1 : Mem) (K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop),
      URLInv prog.tags A m0 os0 m1 →
      (∀ x, m.blocks x ≠ none → m1.blocks x = m.blocks x) →
      K arg2Val arg2Ty { regs := regs, stack := [], mem := m1, os := os0 } [] [] →
      vcExprR prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv
        { regs := regs, stack := [], mem := m1, os := os0 } [] [] arg2Expr K)
    {k : ContPost}
    (hk : ∀ m', URLInv prog.tags A m0 os0 m' →
      k.normal { regs := regs, stack := [], mem := m', os := os0 }) :
    vcStmtGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
      k { regs := regs, stack := [], mem := m, os := os0 }
      (.expr (.call (.var "RTMP_Log") [.var lvlName, .strLit fmtStr, arg1Expr, arg2Expr])) := by
  have hlog_ng := hP.noGlobal "RTMP_Log" (by simp)
  have hlog_ne := hP.noEnum "RTMP_Log" (by simp)
  have hproto_log := hP.proto_RTMP_Log
  iterate 8 vc_unfold
  simp only [hreg_log, vcVarCont_none, hlog_ng, hlog_ne, hproto_log,
    parseurlModSpecs, rtmpLogSpec, CallSpec.of_rel,
    Option.map_some, List.map, CTy.unqual, cstrTy]
  refine ⟨trivial, trivial, trivial, trivial, ?_⟩
  iterate 6 vc_unfold
  simp only [hreg_lvl, vcVarCont_none, hlvl_none, hlvl_enum]
  iterate 4 vc_unfold
  refine ⟨hfmt_sz, fun bid hle base => ?_⟩
  let m1 := allocAt m bid hle (fmtStr.utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte ((fmtStr.toUTF8[i]?).getD 0)) hfmt_sz (by decide) (Nat.mod_one _)
  have hinv1 : URLInv prog.tags A m0 os0 m1 := hinv.of_allocAt_global
  have hm1_eq : ∀ x, m.blocks x ≠ none → m1.blocks x = m.blocks x := fun x hx => by
    cases hmx : m.blocks x with
    | none => exact absurd hmx hx
    | some blk =>
      have hlt : x < m.nextBlock := C99.Proof.lt_nextBlock_of_some hmx
      exact (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hle))).trans hmx
  have hfmt1 : Libc.printfFmtOk m1 bid 0 := (allocAt_strLit_props hfmt_sz hfmt_nonnul).2.2 hfmt_nopct
  iterate 2 vc_unfold
  apply harg1 m1 _ hinv1
  iterate 2 vc_unfold
  apply harg2 m1 _ hinv1 hm1_eq
  iterate 4 vc_unfold
  rw [url_coerce_rtmpLog m1 _ bid [(.int .i32 arg1Val, .int .i32), (arg2Val, arg2Ty)]]
  dsimp only [List.map]
  refine ⟨⟨hinv1.validErrno.toValidErrno, _, bid, 0, _, rfl, hfmt1⟩,
    fun rv m' os' hpost => ?_⟩
  obtain ⟨rfl, hinv'⟩ := hinv1.of_rtmpLogPost hD hpost
  exact hk m' hinv'

private theorem url_off_add {m : Mem} {b : BlockId} {uo : Int64} {ulen idx i : Nat}
    (hstr : m.strlenAt b uo = some ulen) (h : idx + i ≤ ulen) :
    Int64.ofInt ((Int64.ofInt (uo.toInt + idx)).toInt + i) =
      Int64.ofInt (uo.toInt + ((idx + i : Nat) : Int)) := by
  obtain ⟨blk, _, h0, hlt, _, _⟩ := strlenAt_full hstr
  have hlim : uo.toInt.toNat + idx < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blk.sizeLt
  rw [int64_ofInt_add_toInt h0 hlim, show uo.toInt + ↑idx + ↑i = uo.toInt + ↑(idx + i) by omega]

private theorem url_vcBinary_ptr {cfg : PointerConfig} {tags : TypeEnv} {m : Mem}
    {op : BinOp} (hnotEq : (op == .eq || op == .ne) = false)
    {b : BlockId} {o : Int64} {v2 rv : Val} {t1 t2 rt : CTy}
    (happ : Sem.applyBinary cfg tags m op (.ptr b o) t1 v2 t2 = some (rv, rt))
    {K : Val → CTy → Prop} (hk : K rv rt) :
    vcBinary cfg tags m op (.ptr b o) t1 v2 t2 K := by
  unfold vcBinary
  have hcond : ((t1.isPtr || t2.isPtr || isFnCTy t1 || isFnCTy t2) &&
      (op == .eq || op == .ne)) = false := by rw [hnotEq, Bool.and_false]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, happ, hk]

private theorem url_evalPtrAdd_u64 {tags : TypeEnv} {m : Mem} {b : BlockId} {uo : Int64}
    {ulen idx k : Nat} {el : CTy}
    (hstr : m.strlenAt b uo = some ulen) (hidx : idx + k ≤ ulen)
    (hel : el.unqual = .int .i8) :
    Sem.applyBinary strict tags m .add (.ptr b (Int64.ofInt (uo.toInt + idx))) (.ptr el)
      (.int .u64 (BitVec.ofNat 64 k)) (.int .u64) =
      some (.ptr b (Int64.ofInt (uo.toInt + ((idx + k : Nat) : Int))), .ptr el) := by
  obtain ⟨blk, hb, h0, hlt, _, _⟩ := strlenAt_full hstr
  have hlim : uo.toInt.toNat + idx < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blk.sizeLt
  have hi := int64_ofInt_add_toInt h0 hlim
  have hknat : (BitVec.ofNat 64 k).toNat = k := by
    have := blk.sizeLt; have := ptrDiffLimit_eq
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hadd := evalPtrAdd_i8 (cfg := strict) (tags := tags) (el := el) (idx := k)
    hel hb (by rw [hi]; omega) (by rw [hi]; omega)
  rw [hi, show uo.toInt + ↑idx + ↑k = uo.toInt + ↑(idx + k) by omega] at hadd
  unfold Sem.applyBinary
  simp only [CTy.isPtr, CTy.unqual, Sem.valAsInt?, IntKind.signed, Bool.true_or,
    Bool.false_eq_true, ↓reduceIte]
  erw [hknat, hadd]; rfl

private theorem url_evalPtrCmp {tags : TypeEnv} {m : Mem} {b : BlockId} {uo : Int64}
    {ulen i1 i2 : Nat} {el1 el2 : CTy} {op : BinOp}
    (hop : op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge)
    (hstr : m.strlenAt b uo = some ulen) (hi1 : i1 ≤ ulen) (hi2 : i2 ≤ ulen) :
    Sem.applyBinary strict tags m op (.ptr b (Int64.ofInt (uo.toInt + i1))) (.ptr el1)
      (.ptr b (Int64.ofInt (uo.toInt + i2))) (.ptr el2) =
      some (.int .i32 (if Sem.cmpOrd op (i1 : Int) (i2 : Int) then 1 else 0), .int .i32) := by
  obtain ⟨blk, hb, h0, hlt, _, _⟩ := strlenAt_full hstr
  have hlim1 : uo.toInt.toNat + i1 < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blk.sizeLt
  have hlim2 : uo.toInt.toNat + i2 < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blk.sizeLt
  have ho1 := int64_ofInt_add_toInt h0 hlim1
  have ho2 := int64_ofInt_add_toInt h0 hlim2
  have hcmp := evalPtrCmp_same op hop hb
    ⟨by rw [ho1]; omega, by rw [ho1]; omega⟩ ⟨by rw [ho2]; omega, by rw [ho2]; omega⟩
  have hord : Sem.cmpOrd op (Int64.ofInt (uo.toInt + ↑i1)).toInt (Int64.ofInt (uo.toInt + ↑i2)).toInt =
      Sem.cmpOrd op (i1 : Int) (i2 : Int) := by
    rw [ho1, ho2]; rcases hop with rfl | rfl | rfl | rfl <;>
      simp [Sem.cmpOrd] <;> omega
  rw [hord] at hcmp
  unfold Sem.applyBinary
  rcases hop with rfl | rfl | rfl | rfl <;>
    (simp only [CTy.isPtr, CTy.unqual]; rw [hcmp]; rfl)

/-- Evaluate `strchr(argExpr, ch)` on a pointer inside `url`, preserving `URLInv`. -/
private theorem url_strchr_expr {prog : Prog} {baseEnv : Env}
    (hP : ParseurlProgFacts prog baseEnv) (hgenv : prog.globalEnv = baseEnv)
    (hfn_log : prog.fns "RTMP_Log" = none)
    (hfn_pp : prog.fns "RTMP_ParsePlaypath" = some parseurlTU_fn_RTMP_ParsePlaypath)
    {A : URLAddrs} {m0 m : Mem} {os0 : OSState} {regs : RegEnv}
    (hinv : URLInv prog.tags A m0 os0 m)
    (hreg_sc : regs.lookup "strchr" = none)
    {argExpr : CExpr} {argTy : CTy} {idx : Nat} {ch : Int} {rad : LitRadix}
    (hidx : idx ≤ A.ulen)
    (hch_lo : 0 < ch) (hch_hi : ch < 128)
    (harg : ∀ K,
      K (.ptr A.ub (Int64.ofInt (A.uo.toInt + idx))) argTy
        { regs := regs, stack := [], mem := m, os := os0 } [] [] →
      vcExprR prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv
        { regs := regs, stack := [], mem := m, os := os0 } [] [] argExpr K)
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : ∀ rv m', URLInv prog.tags A m0 os0 m' →
      (rv = .null ∨ ∃ j, idx ≤ j ∧ j < A.ulen ∧ rv = .ptr A.ub (Int64.ofInt (A.uo.toInt + j))) →
      K rv strTy { regs := regs, stack := [], mem := m', os := os0 } [] []) :
    vcExprR prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv
      { regs := regs, stack := [], mem := m, os := os0 } [] []
      (.call (.var "strchr") [argExpr, .lit ch .i32 .none rad]) K := by
  have hng := hP.noGlobal "strchr" (by simp)
  have hne := hP.noEnum "strchr" (by simp)
  have hproto := hP.proto_strchr
  iterate 6 vc_unfold
  simp only [hreg_sc, vcVarCont_none, hng, hne, hproto,
    parseurlModSpecs, parseurlExtSpecs, strchrSpec, CallSpec.of_rel,
    List.map, CTy.unqual, strTy, cstrTy]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  iterate 2 vc_unfold
  apply harg
  iterate 6 vc_unfold
  have hch_i : (BitVec.ofInt IntKind.i32.bits ch).toInt = ch := by
    change (BitVec.ofInt 32 ch).toInt = ch
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hco : Sem.coerceCallArgs m [cstrTy, .int .i32] false
      [(.ptr A.ub (Int64.ofInt (A.uo.toInt + idx)), argTy),
       (.int .i32 (BitVec.ofInt IntKind.i32.bits ch), .int .i32)] =
      some [.ptr A.ub (Int64.ofInt (A.uo.toInt + idx)),
            .int .i32 (BitVec.ofInt IntKind.i32.bits ch)] := by
    unfold Sem.coerceCallArgs Sem.castVal Sem.ofIntCast
    simp only [List.length, beq_self_eq_true, guard_true,
      List.zip_cons_cons, List.zip_nil_right,
      List.mapM_cons, List.mapM_nil,
      cstrTy, CTy.isVoid, CTy.unqual, CTy.intKind?, IntKind.signed,
      Bool.false_eq_true, ↓reduceIte, hch_i, bind, Option.bind, pure, Pure.pure]
  rw [hco]; dsimp only
  have hstr_p := strlenAt_suffix hinv.url_str hidx
  refine ⟨⟨A.ub, Int64.ofInt (A.uo.toInt + idx), BitVec.ofInt IntKind.i32.bits ch,
      A.ulen - idx, rfl, hstr_p⟩, fun rv m' os' hpost => ?_⟩
  obtain ⟨hmu, rfl, b, off, c, len, hargs, hs, hmc⟩ := hpost
  injection hargs with ha ht; injection ha with hb ho
  injection ht with hc _; injection hc with _ hceq; subst b off c
  rw [hstr_p] at hs; cases hs
  have hc_ne0 : UInt8.ofNat ((BitVec.ofInt IntKind.i32.bits ch).toNat % 256) ≠ 0 := by
    intro h0
    have hnat : (BitVec.ofInt IntKind.i32.bits ch).toNat = ch.toNat := by
      change (BitVec.ofInt 32 ch).toNat = ch.toNat
      rw [BitVec.toNat_ofInt]; change (ch % (2 ^ 32 : Int)).toNat = ch.toNat
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
    have hval : (ch.toNat % 256) % 256 = 0 := by
      have h := congrArg UInt8.toNat h0
      rw [UInt8.toNat_ofNat] at h
      erw [hnat] at h
      exact h
    omega
  have hres := memchrStep_strchr_nonnul hstr_p hc_ne0 hmc
  apply hk rv m' (hinv.of_memUnchanged hmu)
  rcases hres with rfl | ⟨i, hilt, rfl, _⟩
  · exact .inl rfl
  · refine .inr ⟨idx + i, by omega, by omega, ?_⟩
    rw [url_off_add hinv.url_str (by omega)]

/-- Evaluate `strstr(argExpr, lit)` on a pointer inside `url`, preserving `URLInv`. -/
private theorem url_strstr_expr {prog : Prog} {baseEnv : Env}
    (hP : ParseurlProgFacts prog baseEnv) (hgenv : prog.globalEnv = baseEnv)
    (hfn_log : prog.fns "RTMP_Log" = none)
    (hfn_pp : prog.fns "RTMP_ParsePlaypath" = some parseurlTU_fn_RTMP_ParsePlaypath)
    {A : URLAddrs} {m0 m : Mem} {os0 : OSState} {regs : RegEnv}
    (hinv : URLInv prog.tags A m0 os0 m)
    (hreg_ss : regs.lookup "strstr" = none)
    {argExpr : CExpr} {argTy : CTy} {idx : Nat} {lit : String}
    (hidx : idx ≤ A.ulen)
    (hlit_sz : lit.utf8ByteSize + 1 < ptrDiffLimit)
    (hlit_nonnul : ∀ i < lit.utf8ByteSize, (lit.toUTF8[i]?).getD 0 ≠ 0)
    (harg : ∀ K,
      K (.ptr A.ub (Int64.ofInt (A.uo.toInt + idx))) argTy
        { regs := regs, stack := [], mem := m, os := os0 } [] [] →
      vcExprR prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv
        { regs := regs, stack := [], mem := m, os := os0 } [] [] argExpr K)
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : ∀ rv m', URLInv prog.tags A m0 os0 m' →
      (rv = .null ∨ ∃ j, idx ≤ j ∧ j + lit.utf8ByteSize ≤ A.ulen ∧
        rv = .ptr A.ub (Int64.ofInt (A.uo.toInt + j))) →
      K rv strTy { regs := regs, stack := [], mem := m', os := os0 } [] []) :
    vcExprR prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv
      { regs := regs, stack := [], mem := m, os := os0 } [] []
      (.call (.var "strstr") [argExpr, .strLit lit]) K := by
  have hng := hP.noGlobal "strstr" (by simp)
  have hne := hP.noEnum "strstr" (by simp)
  have hproto := hP.proto_strstr
  iterate 6 vc_unfold
  simp only [hreg_ss, vcVarCont_none, hng, hne, hproto,
    parseurlModSpecs, parseurlExtSpecs, strstrSpec, CallSpec.of_rel,
    List.map, CTy.unqual, strTy, cstrTy]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  iterate 2 vc_unfold
  apply harg
  iterate 4 vc_unfold
  refine ⟨hlit_sz, fun bid hle base => ?_⟩
  let m1 := allocAt m bid hle (lit.utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte ((lit.toUTF8[i]?).getD 0)) hlit_sz (by decide) (Nat.mod_one _)
  have hinv1 : URLInv prog.tags A m0 os0 m1 := hinv.of_allocAt_global
  have hstr_lit : m1.strlenAt bid 0 = some lit.utf8ByteSize :=
    (allocAt_strLit_props hlit_sz hlit_nonnul).1
  have hstr_p := strlenAt_suffix hinv1.url_str hidx
  iterate 4 vc_unfold
  have hco : Sem.coerceCallArgs m1 [cstrTy, cstrTy] false
      [(.ptr A.ub (Int64.ofInt (A.uo.toInt + idx)), argTy), (.ptr bid 0, cstrTy)] =
      some [.ptr A.ub (Int64.ofInt (A.uo.toInt + idx)), .ptr bid 0] := by
    simp [Sem.coerceCallArgs, Sem.castVal, cstrTy, CTy.isVoid, CTy.unqual, CTy.intKind?]
  rw [hco]; dsimp only
  refine ⟨⟨A.ub, bid, Int64.ofInt (A.uo.toInt + idx), 0, A.ulen - idx, lit.utf8ByteSize,
      rfl, hstr_p, hstr_lit⟩, fun rv m' os' hpost => ?_⟩
  obtain ⟨hmu, rfl, bh, bn, oh, on_, hlen, nlen, hargs, hh, hn, hres⟩ := hpost
  injection hargs with ha ht; injection ha with hbh hoh
  injection ht with hb _; injection hb with hbn hon; subst bh bn oh on_
  rw [hstr_p] at hh; cases hh
  rw [hstr_lit] at hn; cases hn
  apply hk rv m' (hinv1.of_memUnchanged hmu)
  rcases hres with rfl | ⟨i, hle_i, rfl⟩
  · exact .inl rfl
  · refine .inr ⟨idx + i, by omega, by omega, ?_⟩
    rw [url_off_add hinv1.url_str (by omega)]

/-- Evaluate `strlen(argExpr)` on a pointer inside `url`, preserving `URLInv`. -/
private theorem url_strlen_expr {prog : Prog} {baseEnv : Env}
    (hP : ParseurlProgFacts prog baseEnv) (hgenv : prog.globalEnv = baseEnv)
    (hfn_log : prog.fns "RTMP_Log" = none)
    (hfn_pp : prog.fns "RTMP_ParsePlaypath" = some parseurlTU_fn_RTMP_ParsePlaypath)
    {A : URLAddrs} {m0 m : Mem} {os0 : OSState} {regs : RegEnv}
    (hinv : URLInv prog.tags A m0 os0 m)
    (hreg_sl : regs.lookup "strlen" = none)
    {argExpr : CExpr} {argTy : CTy} {idx : Nat}
    (hidx : idx ≤ A.ulen)
    (harg : ∀ K,
      K (.ptr A.ub (Int64.ofInt (A.uo.toInt + idx))) argTy
        { regs := regs, stack := [], mem := m, os := os0 } [] [] →
      vcExprR prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv
        { regs := regs, stack := [], mem := m, os := os0 } [] [] argExpr K)
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : ∀ m', URLInv prog.tags A m0 os0 m' →
      K (.int .u64 (BitVec.ofNat 64 (A.ulen - idx))) (.int .u64)
        { regs := regs, stack := [], mem := m', os := os0 } [] []) :
    vcExprR prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv
      { regs := regs, stack := [], mem := m, os := os0 } [] []
      (.call (.var "strlen") [argExpr]) K := by
  have hng := hP.noGlobal "strlen" (by simp)
  have hne := hP.noEnum "strlen" (by simp)
  have hproto := hP.proto_strlen
  iterate 6 vc_unfold
  simp only [hreg_sl, vcVarCont_none, hng, hne, hproto,
    parseurlModSpecs, parseurlExtSpecs, strlenSpec, CallSpec.of_ext,
    List.map, CTy.unqual, cstrTy]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  iterate 2 vc_unfold
  apply harg
  iterate 4 vc_unfold
  have hco : Sem.coerceCallArgs m [cstrTy] false
      [(.ptr A.ub (Int64.ofInt (A.uo.toInt + idx)), argTy)] =
      some [.ptr A.ub (Int64.ofInt (A.uo.toInt + idx))] := by
    simp [Sem.coerceCallArgs, Sem.castVal, cstrTy, CTy.isVoid, CTy.unqual, CTy.intKind?]
  rw [hco]; dsimp only
  have hstr_p := strlenAt_suffix hinv.url_str hidx
  refine ⟨⟨A.ub, Int64.ofInt (A.uo.toInt + idx), A.ulen - idx, rfl, hstr_p⟩,
    fun rv m' os' hpost => ?_⟩
  obtain ⟨hmu, rfl, b, off, hargs, _, hlen⟩ := hpost
  injection hargs with ha _; injection ha with hb ho; subst b off
  rw [hlen (A.ulen - idx) hstr_p]
  exact hk m' (hinv.of_memUnchanged hmu)

/-- Evaluate `strncmp(argExpr, lit, n)` on a pointer inside `url`, preserving `URLInv`. -/
private theorem url_strncmp_expr {prog : Prog} {baseEnv : Env}
    (hP : ParseurlProgFacts prog baseEnv) (hgenv : prog.globalEnv = baseEnv)
    (hfn_log : prog.fns "RTMP_Log" = none)
    (hfn_pp : prog.fns "RTMP_ParsePlaypath" = some parseurlTU_fn_RTMP_ParsePlaypath)
    {A : URLAddrs} {m0 m : Mem} {os0 : OSState} {regs : RegEnv}
    (hinv : URLInv prog.tags A m0 os0 m)
    (hreg_nc : regs.lookup "strncmp" = none)
    {argExpr : CExpr} {argTy : CTy} {idx n : Nat} {lit : String}
    (hidx : idx ≤ A.ulen)
    (hn_lit : n ≤ lit.utf8ByteSize) (hn_lt : n < 2 ^ 31)
    (hlit_sz : lit.utf8ByteSize + 1 < ptrDiffLimit)
    (hlit_nonnul : ∀ i < lit.utf8ByteSize, (lit.toUTF8[i]?).getD 0 ≠ 0)
    (harg : ∀ K,
      K (.ptr A.ub (Int64.ofInt (A.uo.toInt + idx))) argTy
        { regs := regs, stack := [], mem := m, os := os0 } [] [] →
      vcExprR prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv
        { regs := regs, stack := [], mem := m, os := os0 } [] [] argExpr K)
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : ∀ (r : BitVec IntKind.i32.bits) m', URLInv prog.tags A m0 os0 m' →
      (r = 0 → n ≤ A.ulen - idx) →
      K (.int .i32 r) (.int .i32) { regs := regs, stack := [], mem := m', os := os0 } [] []) :
    vcExprR prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv
      { regs := regs, stack := [], mem := m, os := os0 } [] []
      (.call (.var "strncmp") [argExpr, .strLit lit, .lit n]) K := by
  have hng := hP.noGlobal "strncmp" (by simp)
  have hne := hP.noEnum "strncmp" (by simp)
  have hproto := hP.proto_strncmp
  iterate 6 vc_unfold
  simp only [hreg_nc, vcVarCont_none, hng, hne, hproto,
    parseurlModSpecs, parseurlExtSpecs, strncmpSpec, CallSpec.of_rel,
    List.map, CTy.unqual, cstrTy, sizeTTy]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  iterate 2 vc_unfold
  apply harg
  iterate 4 vc_unfold
  refine ⟨hlit_sz, fun bid hle base => ?_⟩
  let m1 := allocAt m bid hle (lit.utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte ((lit.toUTF8[i]?).getD 0)) hlit_sz (by decide) (Nat.mod_one _)
  have hinv1 : URLInv prog.tags A m0 os0 m1 := hinv.of_allocAt_global
  have hstr_lit : m1.strlenAt bid 0 = some lit.utf8ByteSize :=
    (allocAt_strLit_props hlit_sz hlit_nonnul).1
  have hstr_p := strlenAt_suffix hinv1.url_str hidx
  iterate 6 vc_unfold
  have hn_i32 : (BitVec.ofInt IntKind.i32.bits n).toInt = n := by
    change (BitVec.ofInt 32 n).toInt = n
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hco : Sem.coerceCallArgs m1 [cstrTy, cstrTy, .int .u64] false
      [(.ptr A.ub (Int64.ofInt (A.uo.toInt + idx)), argTy),
       (.ptr bid 0, cstrTy),
       (.int .i32 (BitVec.ofInt IntKind.i32.bits n), .int .i32)] =
      some [.ptr A.ub (Int64.ofInt (A.uo.toInt + idx)), .ptr bid 0,
            .int .u64 (BitVec.ofInt IntKind.u64.bits n)] := by
    unfold Sem.coerceCallArgs Sem.castVal Sem.ofIntCast
    simp only [List.length, beq_self_eq_true, guard_true,
      List.zip_cons_cons, List.zip_nil_right,
      List.mapM_cons, List.mapM_nil,
      cstrTy, CTy.isVoid, CTy.unqual, CTy.intKind?, IntKind.signed,
      Bool.false_eq_true, ↓reduceIte, hn_i32, bind, Option.bind, pure, Pure.pure]
  rw [hco]; dsimp only
  refine ⟨⟨A.ub, bid, Int64.ofInt (A.uo.toInt + idx), 0, BitVec.ofInt IntKind.u64.bits n,
      A.ulen - idx, lit.utf8ByteSize, rfl, hstr_p, hstr_lit⟩, fun rv m' os' hpost => ?_⟩
  obtain ⟨hmu, rfl, b1, b2, o1, o2, nv, l1, l2, r, hargs, h1, h2, rfl, hge⟩ := hpost
  injection hargs with ha ht; injection ha with hb1 ho1
  injection ht with hb ht2; injection hb with hb2 ho2
  injection ht2 with hc _; injection hc with _ hnv; subst b1 b2 o1 o2 nv
  rw [hstr_p] at h1; cases h1
  rw [hstr_lit] at h2; cases h2
  have hnt : (BitVec.ofInt 64 n).toNat = n := by
    rw [BitVec.toNat_ofInt]; change ((n : Int) % (2 ^ 64 : Int)).toNat = n; omega
  exact hk r m' (hinv1.of_memUnchanged hmu) (fun hr0 => by
    have hres := hge hr0 (by erw [hnt]; exact hn_lit)
    erw [hnt] at hres; exact hres)

/-- Evaluate `strncasecmp(argExpr, lit, n)` on a pointer inside `url`, preserving `URLInv`. -/
private theorem url_strncasecmp_expr {prog : Prog} {baseEnv : Env}
    (hP : ParseurlProgFacts prog baseEnv) (hgenv : prog.globalEnv = baseEnv)
    (hfn_log : prog.fns "RTMP_Log" = none)
    (hfn_pp : prog.fns "RTMP_ParsePlaypath" = some parseurlTU_fn_RTMP_ParsePlaypath)
    {A : URLAddrs} {m0 m : Mem} {os0 : OSState} {regs : RegEnv}
    (hinv : URLInv prog.tags A m0 os0 m)
    (hreg_nc : regs.lookup "strncasecmp" = none)
    {argExpr : CExpr} {argTy : CTy} {idx n : Nat} {lit : String}
    (hidx : idx ≤ A.ulen) (hn_lt : n < 2 ^ 31)
    (hlit_sz : lit.utf8ByteSize + 1 < ptrDiffLimit)
    (hlit_nonnul : ∀ i < lit.utf8ByteSize, (lit.toUTF8[i]?).getD 0 ≠ 0)
    (harg : ∀ K,
      K (.ptr A.ub (Int64.ofInt (A.uo.toInt + idx))) argTy
        { regs := regs, stack := [], mem := m, os := os0 } [] [] →
      vcExprR prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv
        { regs := regs, stack := [], mem := m, os := os0 } [] [] argExpr K)
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : ∀ (r : BitVec IntKind.i32.bits) m', URLInv prog.tags A m0 os0 m' →
      K (.int .i32 r) (.int .i32) { regs := regs, stack := [], mem := m', os := os0 } [] []) :
    vcExprR prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv
      { regs := regs, stack := [], mem := m, os := os0 } [] []
      (.call (.var "strncasecmp") [argExpr, .strLit lit, .lit n]) K := by
  have hng := hP.noGlobal "strncasecmp" (by simp)
  have hne := hP.noEnum "strncasecmp" (by simp)
  have hproto := hP.proto_strncasecmp
  iterate 6 vc_unfold
  simp only [hreg_nc, vcVarCont_none, hng, hne, hproto,
    parseurlModSpecs, parseurlExtSpecs, strncasecmpSpec, CallSpec.of_rel,
    List.map, CTy.unqual, cstrTy, sizeTTy]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  iterate 2 vc_unfold
  apply harg
  iterate 4 vc_unfold
  refine ⟨hlit_sz, fun bid hle base => ?_⟩
  let m1 := allocAt m bid hle (lit.utf8ByteSize + 1) 1 .ro .global base
    (fun i => .byte ((lit.toUTF8[i]?).getD 0)) hlit_sz (by decide) (Nat.mod_one _)
  have hinv1 : URLInv prog.tags A m0 os0 m1 := hinv.of_allocAt_global
  have hstr_lit : m1.strlenAt bid 0 = some lit.utf8ByteSize :=
    (allocAt_strLit_props hlit_sz hlit_nonnul).1
  have hstr_p := strlenAt_suffix hinv1.url_str hidx
  iterate 6 vc_unfold
  have hn_i32 : (BitVec.ofInt IntKind.i32.bits n).toInt = n := by
    change (BitVec.ofInt 32 n).toInt = n
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  have hco : Sem.coerceCallArgs m1 [cstrTy, cstrTy, .int .u64] false
      [(.ptr A.ub (Int64.ofInt (A.uo.toInt + idx)), argTy),
       (.ptr bid 0, cstrTy),
       (.int .i32 (BitVec.ofInt IntKind.i32.bits n), .int .i32)] =
      some [.ptr A.ub (Int64.ofInt (A.uo.toInt + idx)), .ptr bid 0,
            .int .u64 (BitVec.ofInt IntKind.u64.bits n)] := by
    unfold Sem.coerceCallArgs Sem.castVal Sem.ofIntCast
    simp only [List.length, beq_self_eq_true, guard_true,
      List.zip_cons_cons, List.zip_nil_right,
      List.mapM_cons, List.mapM_nil,
      cstrTy, CTy.isVoid, CTy.unqual, CTy.intKind?, IntKind.signed,
      Bool.false_eq_true, ↓reduceIte, hn_i32, bind, Option.bind, pure, Pure.pure]
  rw [hco]; dsimp only
  refine ⟨⟨A.ub, bid, Int64.ofInt (A.uo.toInt + idx), 0, BitVec.ofInt IntKind.u64.bits n,
      A.ulen - idx, lit.utf8ByteSize, rfl, hstr_p, hstr_lit⟩, fun rv m' os' hpost => ?_⟩
  obtain ⟨hmu, rfl, r, rfl⟩ := hpost
  exact hk r m' (hinv1.of_memUnchanged hmu)

/-- Evaluate `atoi(argExpr)` on a pointer inside `url`, preserving `URLInv`. -/
private theorem url_atoi_expr {prog : Prog} {baseEnv : Env}
    (hP : ParseurlProgFacts prog baseEnv) (hgenv : prog.globalEnv = baseEnv)
    (hfn_log : prog.fns "RTMP_Log" = none)
    (hfn_pp : prog.fns "RTMP_ParsePlaypath" = some parseurlTU_fn_RTMP_ParsePlaypath)
    {A : URLAddrs} {m0 m : Mem} {os0 : OSState} {regs : RegEnv}
    (hinv : URLInv prog.tags A m0 os0 m) (hD : URLDisj A os0.errnoBlk)
    (hreg_at : regs.lookup "atoi" = none)
    {argExpr : CExpr} {argTy : CTy} {idx : Nat}
    (hidx : idx ≤ A.ulen)
    (harg : ∀ K,
      K (.ptr A.ub (Int64.ofInt (A.uo.toInt + idx))) argTy
        { regs := regs, stack := [], mem := m, os := os0 } [] [] →
      vcExprR prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv
        { regs := regs, stack := [], mem := m, os := os0 } [] [] argExpr K)
    {K : Val → CTy → SymState → List String → List (BlockId × Int64 × Nat) → Prop}
    (hk : ∀ (r : BitVec IntKind.i32.bits) m', URLInv prog.tags A m0 os0 m' →
      K (.int .i32 r) (.int .i32) { regs := regs, stack := [], mem := m', os := os0 } [] []) :
    vcExprR prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv
      { regs := regs, stack := [], mem := m, os := os0 } [] []
      (.call (.var "atoi") [argExpr]) K := by
  have hng := hP.noGlobal "atoi" (by simp)
  have hne := hP.noEnum "atoi" (by simp)
  have hproto := hP.proto_atoi
  iterate 6 vc_unfold
  simp only [hreg_at, vcVarCont_none, hng, hne, hproto,
    parseurlModSpecs, parseurlExtSpecs, atoiSpec, CallSpec.of_rel,
    List.map, CTy.unqual, cstrTy]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  iterate 2 vc_unfold
  apply harg
  iterate 4 vc_unfold
  have hco : Sem.coerceCallArgs m [cstrTy] false
      [(.ptr A.ub (Int64.ofInt (A.uo.toInt + idx)), argTy)] =
      some [.ptr A.ub (Int64.ofInt (A.uo.toInt + idx))] := by
    simp [Sem.coerceCallArgs, Sem.castVal, cstrTy, CTy.isVoid, CTy.unqual, CTy.intKind?]
  rw [hco]; dsimp only
  have hstr_p := strlenAt_suffix hinv.url_str hidx
  refine ⟨⟨hinv.validErrno.toValidErrno, A.ub, Int64.ofInt (A.uo.toInt + idx),
      A.ulen - idx, rfl, hstr_p⟩, fun rv m' os' hpost => ?_⟩
  obtain ⟨rfl, ⟨r, rfl⟩, hinv'⟩ := hinv.of_atoiPost hD hpost
  exact hk r m' hinv'

/-- Annotation config and top-level annotated statement list for `RTMP_ParseURL`. -/
def urlAnnCfg : AnnConfig := { stkVars := ["av"] }

def urlAnnStmts : List AnnStmt :=
  match annotateCStmt urlAnnCfg parseurlTU_fn_RTMP_ParseURL.body with
  | .block ss => ss
  | s => [s]

/-! ## 4. Phase 4: Playpath Tail (`stmts 28..30`) -/

private theorem url_vcStmtListGen_split1 {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {s : SymState} {hd : AnnStmt} {tl : List AnnStmt}
    (hno1 : ∀ lbl, AnnStmt.annHasLabel lbl hd = false)
    (hno2 : ∀ lbl, AnnStmt.annHasLabelList lbl tl = false)
    (h : vcStmtGen strict prog cfg contracts baseEnv retTy
      { k with normal := fun s1 => vcStmtListGen strict prog cfg contracts baseEnv retTy k s1 tl }
      s hd) :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k s (hd :: tl) :=
  vcStmtListGen_append (ss1 := [hd]) (ss2 := tl)
    (fun lbl => by simp only [AnnStmt.annHasLabelList, hno1 lbl, Bool.or_self]) hno2
    (by rw [vcStmtListGen]; exact h) (fun _ h => h)

private theorem url_step1 {strict : Bool} {prog : Prog} {cfg : PointerConfig}
    {contracts : ContractEnv} {baseEnv : Env} {retTy : CTy} {k : ContPost}
    {s : SymState} {hd : AnnStmt} {tl : List AnnStmt}
    (hno1 : ∀ lbl, AnnStmt.annHasLabel lbl hd = false)
    (hno2 : ∀ lbl, AnnStmt.annHasLabelList lbl tl = false)
    (h : ∀ K : SymState → Prop,
      (∀ s1, K s1 ↔ vcStmtListGen strict prog cfg contracts baseEnv retTy k s1 tl) →
      vcStmtGen strict prog cfg contracts baseEnv retTy { k with normal := K } s hd) :
    vcStmtListGen strict prog cfg contracts baseEnv retTy k s (hd :: tl) :=
  url_vcStmtListGen_split1 hno1 hno2 (h _ (fun _ => Iff.rfl))

private theorem parseURL_playpath_tail {prog : Prog} {baseEnv : Env}
    (hP : ParseurlProgFacts prog baseEnv) (hgenv : prog.globalEnv = baseEnv)
    (hfn_log : prog.fns "RTMP_Log" = none)
    (hfn_pp : prog.fns "RTMP_ParsePlaypath" = some parseurlTU_fn_RTMP_ParsePlaypath)
    {A : URLAddrs} {m0 m : Mem} {os0 : OSState} {R : URLRegs} {idx_p : Nat}
    (hD : URLDisj A os0.errnoBlk)
    (hinv : URLInv prog.tags A m0 os0 m)
    (hm0_pp : m0.blocks A.bpp ≠ none)
    (hR_pp : R.playpath = .ptr A.bpp A.opp)
    (hR_end : R.end_ = .ptr A.ub (Int64.ofInt (A.uo.toInt + A.ulen)))
    (hR_p : R.p = .ptr A.ub (Int64.ofInt (A.uo.toInt + idx_p)))
    (hidx_le : idx_p ≤ A.ulen) :
    vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
      { normal := fun s' =>
          ParseURLSpecPost prog.tags m0 os0
            [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
             .ptr A.bpp A.opp, .ptr A.ba A.oa] .undef (s'.exitBlock 6 0).exitFn (s'.exitBlock 6 0).os
        onBreak := fun _ => False
        onContinue := fun _ => False
        onReturn := fun rv m' os' =>
          ParseURLSpecPost prog.tags m0 os0
            [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
             .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
        onGoto := fun _ _ => False }
      { regs := R.toEnv, stack := [], mem := m, os := os0 }
      (urlAnnStmts.drop 28) := by
  let s28 := match urlAnnStmts.drop 28 with | s :: _ => s | [] => .nop
  let tl29 := urlAnnStmts.drop 29
  have hdrop28 : urlAnnStmts.drop 28 = s28 :: tl29 := rfl
  -- Continuation for `tl29`: `if (end - p) { AVal av; ... RTMP_ParsePlaypath(&av, playpath); } return 1;`
  have htl29 : ∀ (R1 : URLRegs) (idx1 : Nat),
      R1.playpath = .ptr A.bpp A.opp →
      R1.end_ = .ptr A.ub (Int64.ofInt (A.uo.toInt + A.ulen)) →
      R1.p = .ptr A.ub (Int64.ofInt (A.uo.toInt + idx1)) →
      idx1 ≤ A.ulen →
      vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
        { normal := fun s' =>
            ParseURLSpecPost prog.tags m0 os0
              [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
               .ptr A.bpp A.opp, .ptr A.ba A.oa] .undef (s'.exitBlock 6 0).exitFn (s'.exitBlock 6 0).os
          onBreak := fun _ => False
          onContinue := fun _ => False
          onReturn := fun rv m' os' =>
            ParseURLSpecPost prog.tags m0 os0
              [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
               .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
          onGoto := fun _ _ => False }
        { regs := R1.toEnv, stack := [], mem := m, os := os0 } tl29 := by
    intro R1 idx1 h1_pp h1_end h1_p h1_le
    have hdiff := url_evalPtrDiff (tags := prog.tags) hinv.url_str (Nat.le_refl A.ulen) h1_le
      (el1 := .int .i8) (el2 := .int .i8) rfl
    have hsub_nat : ((A.ulen : Int) - (idx1 : Int)) = ((A.ulen - idx1 : Nat) : Int) := by omega
    rw [hsub_nat] at hdiff
    let rem : Nat := A.ulen - idx1
    have hrem_i : (BitVec.ofInt IntKind.i64.bits rem).toInt = rem :=
      url_int64_toInt_nat hinv.url_str (by omega)
    dsimp only [tl29, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
      annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop, URLRegs.toEnv]
    rw [vcStmtListGen_cons_mk]
    iterate 10 vc_unfold
    rw [h1_end, h1_p]
    refine ⟨(by intro h; cases h), (by intro h; cases h), ?_⟩
    simp only [vcBinary, hdiff]
    unfold vcBranch
    constructor
    · -- `rem ≠ 0`: enter `{ AVal av; ... RTMP_ParsePlaypath(&av, playpath); }`
      intro _
      have hsz_aval : max 1 (sizeofTy prog.tags avalTy) = 16 := by
        rw [show sizeofTy prog.tags avalTy = sizeofTy prog.tags (.structTy "AVal") from by
          rw [← sizeofTy_unqual]; rfl, hP.aval.size]; rfl
      have hal_aval : max 1 (alignofTy prog.tags avalTy) = 8 := by
        rw [show alignofTy prog.tags avalTy = alignofTy prog.tags (.structTy "AVal") from by
          rw [← alignofTy_unqual]; rfl, hP.aval.align]; rfl
      have hsz_lt : max 1 (sizeofTy prog.tags avalTy) < ptrDiffLimit := by
        rw [hsz_aval]; decide
      have hal_pos : 0 < max 1 (alignofTy prog.tags avalTy) := by
        rw [hal_aval]; decide
      have hcont : (["av"].contains "av") = true := rfl
      iterate 4 vc_unfold
      rw [hcont]
      iterate 4 vc_unfold
      refine ⟨hsz_lt, hal_pos, fun bid_av hle_av base_av hba_av => ?_⟩
      let m_av0 := allocAt m bid_av hle_av (max 1 (sizeofTy prog.tags avalTy))
        (max 1 (alignofTy prog.tags avalTy)) .rw .stack base_av (fun _ => .undef) hsz_lt hal_pos hba_av
      have hbid_gt : ∀ x blk, m.blocks x = some blk → x ≠ bid_av := fun x blk hb =>
        Nat.ne_of_lt (Nat.lt_of_lt_of_le (C99.Proof.lt_nextBlock_of_some hb) hle_av)
      have hm_av0_ne : ∀ x, x ≠ bid_av → m_av0.blocks x = m.blocks x := fun x hx =>
        allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hx
      have hm_av0_eq : m_av0.blocks bid_av =
          some ⟨max 1 (sizeofTy prog.tags avalTy), max 1 (alignofTy prog.tags avalTy), .rw, .stack,
            base_av, fun _ => .undef, hsz_lt, hal_pos, hba_av⟩ :=
        allocAt_blocks_eq _ _ _ _ _ _ _ _ _ _ _ _
      have hm_av0_none : m.blocks bid_av = none := by
        cases h : m.blocks bid_av with
        | none => rfl
        | some blk => exact absurd (C99.Proof.lt_nextBlock_of_some h) (Nat.not_lt_of_ge hle_av)
      -- `if (end - p > 2147483647) return 0;`
      have hstr_av0 : m_av0.strlenAt A.ub A.uo = some A.ulen := by
        obtain ⟨_, hbu, _, _, _⟩ := strlenAt_spec hinv.url_str
        rw [strlenAt_of_blocks_eq (hm_av0_ne A.ub (hbid_gt A.ub _ hbu))]
        exact hinv.url_str
      have hdiff_av0 := url_evalPtrDiff (tags := prog.tags) hstr_av0 (Nat.le_refl A.ulen) h1_le
        (el1 := .int .i8) (el2 := .int .i8) rfl
      rw [hsub_nat] at hdiff_av0
      dsimp only [vcBinary, strTy, CTy.isPtr, CTy.unqual, isFnCTy]
      rw [hdiff_av0]
      dsimp only [vcBinary, CTy.unqual, CTy.intKind?]
      have hcmp := url_vcIntBinOp_i64_cmp_i32 .gt (.inl rfl) (BitVec.ofInt IntKind.i64.bits rem)
        (BitVec.ofInt IntKind.i32.bits 2147483647)
      rw [hcmp]
      dsimp only
      refine ⟨trivial, ?_⟩
      unfold vcBranch
      constructor
      · -- `rem > 2147483647`: `return 0;` (with `freeStack [bid_av]`)
        intro _
        iterate 6 vc_unfold
        have hfr_eq : ∀ x, (m_av0.freeStack [bid_av]).blocks x = m.blocks x := by
          intro x
          by_cases hxb : x = bid_av
          · subst x
            simp only [Mem.freeStack, List.contains_cons, beq_self_eq_true, Bool.true_or, ↓reduceIte,
              hm_av0_eq, hm_av0_none]
          · rw [freeStack_blocks_not_mem _ _ (by simp [hxb]), hm_av0_ne x hxb]
        have hinv_fr : URLInv prog.tags A m0 os0 (m_av0.freeStack [bid_av]) :=
          hinv.of_blocks_eq (by rw [freeStack_nextBlock, allocAt_nextBlock]; exact Nat.le_trans hle_av (Nat.le_succ _)) hfr_eq
        exact hinv_fr.to_early_post 0 (.inl rfl)
      · -- `rem ≤ 2147483647`: write `av.av_val = p; av.av_len = (int)(end - p); RTMP_ParsePlaypath(&av, playpath);`
        intro _
        -- `TypedCell` for stack block `bid_av`
        have hcell_av0 : TypedCell prog.tags m_av0 (.ptr bid_av 0) (.structTy "AVal") := by
          refine ⟨bid_av, 0, _, rfl, hm_av0_eq, rfl, ?_, ?_⟩
          · rw [hP.aval.size, inBounds_iff]
            refine ⟨by decide, ?_⟩; change 0 + 16 ≤ max 1 (sizeofTy prog.tags avalTy); rw [hsz_aval]; omega
          · rw [hP.aval.align]; unfold Mem.isAligned
            have h0 : (0 : Int64).toInt = 0 := rfl
            rw [hal_aval] at hba_av
            simp only [h0, Int.toNat_zero, Nat.add_zero, hba_av]; decide
        obtain ⟨bs1, m_av1, _, hwb1, hwv1, hrv1, _, hcell_av1⟩ :=
          writeAVal_val hP.aval hcell_av0 (.inr ⟨A.ub, Int64.ofInt (A.uo.toInt + idx1), rfl⟩)
        let rem32 : BitVec IntKind.i32.bits := BitVec.ofInt IntKind.i32.bits rem
        obtain ⟨bs2, m_av2, _, hwb2, hwv2, hrl2, hrv2, hcell_av2⟩ :=
          writeAVal_len hP.aval hcell_av1 rem32
        have hrv2' : readField? prog.tags m_av2 (.ptr bid_av 0) "AVal" "av_val" =
            some (.ptr A.ub (Int64.ofInt (A.uo.toInt + idx1))) := hrv2.trans hrv1
        have hne_av1 := (writeBytes_spec hwb1).2.1
        have hne_av2 := (writeBytes_spec hwb2).2.1
        have hne_av2_m : ∀ x, x ≠ bid_av → m_av2.blocks x = m.blocks x := fun x hx =>
          (hne_av2 x hx).trans ((hne_av1 x hx).trans (hm_av0_ne x hx))
        have hfl_val : fieldLayout? prog.tags avalTy "av_val" = some (0, strTy) := hP.aval.valField
        have hfl_len : fieldLayout? prog.tags avalTy "av_len" = some (8, .int .i32) := hP.aval.lenField
        have h0_add0 : Int64.ofInt ((0 : Int64).toInt + (0 : Nat)) = 0 := rfl
        -- Stmt 2: `av.av_val = p;`
        iterate 12 vc_unfold
        simp only [hfl_val, h0_add0, strTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨_, hm_av0_eq⟩, .inr ⟨A.ub, _, rfl⟩, ?_⟩
        rw [hwv1]; dsimp only
        -- Stmt 3: `av.av_len = (int)(end - p);`
        have hstr_av1 : m_av1.strlenAt A.ub A.uo = some A.ulen := by
          obtain ⟨_, hbu, _, _, _⟩ := strlenAt_spec hinv.url_str
          rw [strlenAt_of_blocks_eq ((hne_av1 A.ub (hbid_gt A.ub _ hbu)).trans (hm_av0_ne A.ub (hbid_gt A.ub _ hbu)))]
          exact hinv.url_str
        have hdiff_av1 := url_evalPtrDiff (tags := prog.tags) hstr_av1 (Nat.le_refl A.ulen) h1_le
          (el1 := .int .i8) (el2 := .int .i8) rfl
        rw [hsub_nat] at hdiff_av1
        obtain ⟨_, _, blk_av1, hp1, hb_av1, _, _, _⟩ := hcell_av1; injection hp1 with h1 h2; subst h1 h2
        iterate 12 vc_unfold
        simp only [hfl_len, vcBinary, hdiff_av1]
        iterate 6 vc_unfold
        refine ⟨⟨blk_av1, hb_av1⟩, ⟨_, rfl⟩, ?_⟩
        have hwv2' : Sem.writeVal m_av1 bid_av (Int64.ofInt ((0 : Int64).toInt + (8 : Nat))) (.int .i32)
            (.int .i32 (BitVec.ofInt IntKind.i32.bits (BitVec.ofInt IntKind.i64.bits rem).toInt)) = some m_av2 := by
          rw [hrem_i]; exact hwv2
        rw [hwv2']; dsimp only
        -- Stmt 4: `RTMP_ParsePlaypath(&av, playpath);`
        have hpp_ng := hP.noGlobal "RTMP_ParsePlaypath" (by simp)
        have hpp_ne := hP.noEnum "RTMP_ParsePlaypath" (by simp)
        have hpp_proto := hP.proto_RTMP_ParsePlaypath
        iterate 12 vc_unfold
        simp only [hpp_ng, hpp_ne, hpp_proto, parseurlModSpecs, parsePlaypath_callSpec,
          CallSpec.of_vcFn_frame, Option.map_some, List.map, CTy.unqual, avalPtrTy]
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        iterate 8 vc_unfold
        rw [h1_pp]
        refine ⟨(by intro h; cases h), ?_⟩
        have hco_pp : Sem.coerceCallArgs m_av2 [avalPtrTy, avalPtrTy] false
            [(.ptr bid_av 0, .ptr avalTy), (.ptr A.bpp A.opp, avalPtrTy)] =
            some [.ptr bid_av 0, .ptr A.bpp A.opp] := by
          simp [Sem.coerceCallArgs, Sem.castVal, avalPtrTy, CTy.isVoid, CTy.unqual, CTy.intKind?]
        dsimp only [parseurlTU_fn_RTMP_ParsePlaypath, List.map]
        rw [hco_pp]; dsimp only
        -- Discharge `ParsePlaypathSpecPre prog.tags m_av2 os0 [.ptr bid_av 0, .ptr A.bpp A.opp]`
        obtain ⟨_, _, blkPP, hpPP, hbp0, _, _, _⟩ := hinv.ppCell
        injection hpPP with h1 h2; subst h1 h2
        have hpp_cell2 : TypedCell prog.tags m_av2 (.ptr A.bpp A.opp) (.structTy "AVal") :=
          typedCell_of_blocks_eq hinv.ppCell (fun b hb => hne_av2_m b (fun heq => by
            subst b; exact hb hm_av0_none))
        obtain ⟨blkU, hbu, h0_u, hlt_u, _, _⟩ := strlenAt_full hinv.url_str
        have hstr_av2_u : m_av2.strlenAt A.ub A.uo = some A.ulen := by
          rw [strlenAt_of_blocks_eq (hne_av2_m A.ub (hbid_gt A.ub _ hbu))]; exact hinv.url_str
        have hstr_av2_p : m_av2.strlenAt A.ub (Int64.ofInt (A.uo.toInt + idx1)) = some rem :=
          strlenAt_suffix hstr_av2_u h1_le
        have hlim_idx1 : A.uo.toInt.toNat + idx1 < ptrDiffLimit :=
          Nat.lt_of_lt_of_le (by omega) blkU.sizeLt
        have hdis_pp_p : DisjointRange (.ptr A.bpp A.opp) (sizeofTy prog.tags (.structTy "AVal"))
            (.ptr A.ub (Int64.ofInt (A.uo.toInt + idx1))) (rem + 1) := by
          rw [hP.aval.size]
          exact disjointRange_sub_right hD.pp_u h0_u (k := idx1) (m_len := rem + 1) (by omega) hlim_idx1
        refine ⟨⟨.ptr bid_av 0, .ptr A.bpp A.opp, rfl, hpp_cell2, fun _ _ h => False.elim h,
          .ptr A.ub (Int64.ofInt (A.uo.toInt + idx1)), rem32, hrv2', hrl2,
          .inr (.inr ⟨A.ub, Int64.ofInt (A.uo.toInt + idx1), rem, rfl, hstr_av2_p, hdis_pp_p⟩)⟩, ?_⟩
        intro rv_pp m_after os_after hpost_pp
        obtain ⟨hos_pp, rfl, _, bo1, oo1, hargs_pp, hpp_post, hpp_fr, hpp_nb, _⟩ := hpost_pp
        subst os_after
        injection hargs_pp with _ h2; injection h2 with h3 _
        injection h3 with hbo_eq hoo_eq; subst bo1 oo1
        -- Exit block (`freeStack [bid_av]`) and `return 1;`
        iterate 8 vc_unfold
        let m_final := m_after.freeStack [bid_av]
        have hfr_m_final : m_final.freeStack [] = m_final := by simp [Mem.freeStack]
        change ParseURLSpecPost prog.tags m0 os0
          [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
           .ptr A.bpp A.opp, .ptr A.ba A.oa] (.int .i32 1) (m_final.freeStack []) os0
        rw [hfr_m_final]
        -- Prove `ParseURLSpecPost` for `(1, m_final, os0)`!
        have hpp_ne_av : A.bpp ≠ bid_av := hbid_gt A.bpp _ hbp0
        have herr_ne_av : os0.errnoBlk ≠ bid_av := by
          obtain ⟨eb, hbe, _, _, _⟩ := hinv.validErrno
          exact hbid_gt os0.errnoBlk eb hbe
        have hm_final_ne : ∀ x, x ≠ bid_av → m_final.blocks x = m_after.blocks x := fun x hx =>
          freeStack_blocks_not_mem _ _ (by simp [hx])
        have hpp_not_mod : ∀ x, x ≠ A.bpp → m_av2.blocks x ≠ none →
            m_after.blocks x = m_av2.blocks x := fun x hx hlive =>
          hpp_fr.1 x (Option.isSome_iff_ne_none.mpr hlive) (fun hm => by
            rcases hm with h1 | h2
            · simp [PtrBlock] at h1; exact hx h1.symm
            · exact hlive (Option.isNone_iff_eq_none.mp h2))
        -- 1. `GlobalErrno m_final os0`
        have herr_final : GlobalErrno m_final os0 := by
          obtain ⟨eb, hbe, hpe, hke, hse⟩ := hinv.validErrno
          have hbe2 : m_av2.blocks os0.errnoBlk = some eb := (hne_av2_m _ herr_ne_av).trans hbe
          have hbe_a : m_after.blocks os0.errnoBlk = some eb :=
            (hpp_not_mod _ hD.pp_ne_err.symm (by rw [hbe2]; simp)).trans hbe2
          exact ⟨eb, (hm_final_ne _ herr_ne_av).trans hbe_a, hpe, hke, hse⟩
        -- 2. `FramePreserved m0 m_final (ParseURLMod ...)`
        have hfr_final : FramePreserved m0 m_final
            (ParseURLMod (fun b => b = os0.errnoBlk) m0 (.ptr A.bp A.op) (.ptr A.bh A.oh)
              (.ptr A.bport A.oport) (.ptr A.bpp A.opp) (.ptr A.ba A.oa)) := by
          constructor
          · intro b hb hnot
            have hnot_in : b ∉ [A.bp, A.bh, A.bport, A.bpp, A.ba, os0.errnoBlk] := by
              intro hmem; apply hnot
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
              · exact .inl (by simp [PtrBlock])
              · exact .inl (by simp [PtrBlock])
              · exact .inl (by simp [PtrBlock])
              · exact .inl (by simp [PtrBlock])
              · exact .inl (by simp [PtrBlock])
              · exact .inr (.inl rfl)
            have hb_ne_pp : b ≠ A.bpp := fun heq => hnot_in (by simp [heq])
            have hmb : m.blocks b = m0.blocks b := hinv.old_eq b hnot_in (Option.isSome_iff_ne_none.mp hb)
            have hb_ne_av : b ≠ bid_av := fun heq => by
              subst b; rw [hm_av0_none] at hmb; exact Option.isSome_iff_ne_none.mp hb hmb.symm
            have hmb2 : m_av2.blocks b = m0.blocks b := (hne_av2_m b hb_ne_av).trans hmb
            have hmb_a : m_after.blocks b = m0.blocks b :=
              (hpp_not_mod b hb_ne_pp (by rw [hmb2]; exact Option.isSome_iff_ne_none.mp hb)).trans hmb2
            exact (hm_final_ne b hb_ne_av).trans hmb_a
          · intro b blk hn _ hnot
            exact False.elim (hnot (.inr (.inr (by simp [hn]))))
        -- 3. `ParsePlaypathPost prog.tags m0 m_final (.ptr A.bpp A.opp)`
        have hpp_final : ParsePlaypathPost prog.tags m0 m_final (.ptr A.bpp A.opp) := by
          obtain ⟨⟨v, l, hrv_f, hrl_f, hcases⟩, hunique⟩ := hpp_post
          have hrf_v : readField? prog.tags m_final (.ptr A.bpp A.opp) "AVal" "av_val" = some v :=
            (url_readField_of_blocks_eq (fun b _ hp => by
              injection hp with hb _; subst b; exact hm_final_ne A.bpp hpp_ne_av)).trans hrv_f
          have hrf_l : readField? prog.tags m_final (.ptr A.bpp A.opp) "AVal" "av_len" = some (.int .i32 l) :=
            (url_readField_of_blocks_eq (fun b _ hp => by
              injection hp with hb _; subst b; exact hm_final_ne A.bpp hpp_ne_av)).trans hrl_f
          refine ⟨⟨v, l, hrf_v, hrf_l, ?_⟩, ?_⟩
          · rcases hcases with hnull | ⟨b, blk, hp1, hm2b, hma, hk, hp, h0l, hlt_sz, hstr, hrad⟩
            · exact .inl hnull
            · have hb_ne_av : b ≠ bid_av := fun heq => by
                subst b
                obtain ⟨_, _, _, hp_a, hba2, _, _, _⟩ := hcell_av2
                injection hp_a with hb _; subst hb
                rw [hm2b] at hba2; cases hba2
              have hmb_none : m.blocks b = none := (hne_av2_m b hb_ne_av).symm.trans hm2b
              have hm0b_none : m0.blocks b = none := by
                exact Classical.byContradiction fun hne0 => by
                  by_cases hin6 : b ∈ [A.bp, A.bh, A.bport, A.bpp, A.ba, os0.errnoBlk]
                  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hin6
                    rcases hin6 with rfl | rfl | rfl | rfl | rfl | rfl
                    · obtain ⟨_, _, _, hp_, hb_, _, _, _⟩ := hinv.protoCell
                      injection hp_ with h1 _; subst h1; rw [hmb_none] at hb_; cases hb_
                    · obtain ⟨_, _, _, hp_, hb_, _, _, _⟩ := hinv.hostCell
                      injection hp_ with h1 _; subst h1; rw [hmb_none] at hb_; cases hb_
                    · obtain ⟨_, _, _, hp_, hb_, _, _, _⟩ := hinv.portCell
                      injection hp_ with h1 _; subst h1; rw [hmb_none] at hb_; cases hb_
                    · rw [hmb_none] at hbp0; cases hbp0
                    · obtain ⟨_, _, _, hp_, hb_, _, _, _⟩ := hinv.appCell
                      injection hp_ with h1 _; subst h1; rw [hmb_none] at hb_; cases hb_
                    · obtain ⟨_, hbe, _, _, _⟩ := hinv.validErrno
                      rw [hmb_none] at hbe; cases hbe
                  · have heq := hinv.old_eq b hin6 hne0
                    rw [hmb_none] at heq; exact hne0 heq.symm
              exact .inr ⟨b, blk, hp1, hm0b_none, (hm_final_ne b hb_ne_av).trans hma, hk, hp, h0l, hlt_sz,
                by rw [strlenAt_of_blocks_eq (hm_final_ne b hb_ne_av)]; exact hstr,
                by
                  obtain ⟨b', o', blk', hpeq, hb', hrb⟩ := hrad
                  injection hp1.symm.trans hpeq with hbb _; subst b'
                  exact ⟨b, o', blk', hpeq, (hm_final_ne b hb_ne_av).trans hb', hrb⟩⟩
          · intro b blk hm0b hmf hk
            have hb_ne_av : b ≠ bid_av := by
              intro heq; subst b
              obtain ⟨_, _, blk_a2, hp_a, hba2, _, _, _⟩ := hcell_av2
              injection hp_a with hb _; subst hb
              have hkind_a2 : blk_a2.kind = .stack := by
                obtain ⟨_, _, _, blk0_1, blk1_1, hb0_1, _, _, hb1_1, hwa1⟩ := writeBytes_spec hwb1
                rw [hm_av0_eq] at hb0_1; cases hb0_1
                obtain ⟨_, _, _, blk0_2, blk2_2, hb0_2, _, _, hb2_2, hwa2⟩ := writeBytes_spec hwb2
                rw [hb1_1] at hb0_2; cases hb0_2
                rw [hba2] at hb2_2; cases hb2_2
                exact hwa2.1.2.2.2.1.trans hwa1.1.2.2.2.1
              have hba_after : m_after.blocks bid_av = some blk_a2 :=
                (hpp_not_mod bid_av hpp_ne_av.symm (by rw [hba2]; simp)).trans hba2
              simp only [m_final, Mem.freeStack, List.contains_cons, beq_self_eq_true, Bool.true_or,
                ↓reduceIte, hba_after, hkind_a2] at hmf
              cases hmf
            rw [hm_final_ne b hb_ne_av] at hmf
            have hm2b_none : m_av2.blocks b = none := by
              cases hmb2 : m_av2.blocks b with
              | none => rfl
              | some blk2 =>
                have hmb : m.blocks b = some blk2 := (hne_av2_m b hb_ne_av).symm.trans hmb2
                have hg : blk2.kind = .global := hinv.new_global b blk2 hm0b hmb
                have hb_ne_pp : b ≠ A.bpp := fun heq => hm0_pp (heq ▸ hm0b)
                have heq := (hpp_not_mod b hb_ne_pp (by rw [hmb2]; simp)).trans hmb2
                rw [heq] at hmf; cases hmf; rw [hk] at hg; cases hg
            have hres := hunique b blk hm2b_none hmf hk
            exact (url_readField_of_blocks_eq (fun b _ hp => by
              injection hp with hb _; subst b; exact hm_final_ne A.bpp hpp_ne_av)).trans hres
        exact ⟨rfl, ⟨1, rfl⟩, _, _, _, _, _, _, 1, rfl, rfl, ⟨.inr rfl, hpp_final⟩, hfr_final, herr_final⟩
    · -- `rem == 0`: skip `if` body and `return 1;`
      intro _
      iterate 6 vc_unfold
      exact hinv.to_early_post 1 (.inr rfl)
  -- Now handle stmt 28: `if (*p == '/') p++;`
  rw [hdrop28]
  apply url_vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
  obtain ⟨blkU, vbyte, hbu, _, hiff0, hrd_p⟩ :=
    strlenAt_readVal_i8 (tags := prog.tags) hinv.url_str hidx_le (ty := .int .i8) rfl
  let vb : BitVec IntKind.i8.bits := vbyte.toBitVec
  have hrd_p' : Sem.readVal prog.tags m A.ub (Int64.ofInt (A.uo.toInt + idx_p)) (.int .i8) =
      some (.int .i8 vb) := hrd_p
  dsimp only [s28, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop, URLRegs.toEnv]
  iterate 12 vc_unfold
  rw [hR_p]
  refine ⟨(by intro h; cases h), rfl, ⟨blkU, hbu⟩, ?_⟩
  rw [hrd_p']; dsimp only
  dsimp only [vcBinary, CTy.decay, CTy.unqual, CTy.intKind?]
  rw [url_vcIntBinOp_i8_eq_i32]
  dsimp only
  refine ⟨trivial, ?_⟩
  unfold vcBranch
  by_cases hslash : vb.toInt = (BitVec.ofInt IntKind.i32.bits 47).toInt
  · simp only [hslash, ↓reduceIte]
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    -- `vb = '/' (47 ≠ 0)`, so `idx_p < A.ulen`!
    have hlt_p : idx_p < A.ulen := Classical.byContradiction fun hge => by
      have heq : idx_p = A.ulen := by omega
      have hv0 : vbyte = 0 := hiff0.mpr heq
      have hvb0 : vb.toInt = 0 := by simp [vb, hv0]
      have h47 : (BitVec.ofInt IntKind.i32.bits 47).toInt = 47 := by decide
      rw [hvb0, h47] at hslash; cases hslash
    have hadd1 := url_evalPtrAdd_const (tags := prog.tags) hinv.url_str (idx := idx_p) (k := 1)
      (by omega) (el := .int .i8) rfl (by decide)
    refine ⟨(by intro h; cases h), ?_⟩
    apply url_vcBinary_ptr rfl hadd1
    apply url_vcCast_ptr (el := .int .i8) rfl
    refine ⟨.inr ⟨A.ub, _, rfl⟩, fun nv hnv => ?_⟩
    subst hnv
    let R1 : URLRegs := { R with p := .ptr A.ub (Int64.ofInt (A.uo.toInt + ((idx_p + 1 : Nat) : Int))) }
    have hst : SymState.mk
        [("slash", R.slash, strTy), ("ques", R.ques, strTy), ("col", R.col, strTy),
         ("end", R.end_, strTy),
         ("p", .ptr A.ub (Int64.ofInt (A.uo.toInt + ((idx_p + 1 : Nat) : Int))), strTy),
         ("app", R.app, avalPtrTy), ("playpath", R.playpath, avalPtrTy),
         ("port", R.port, uintPtrTy), ("host", R.host, avalPtrTy),
         ("protocol", R.protocol, intPtrTy), ("url", R.url, cstrTy)]
        [] m os0 = { regs := R1.toEnv, stack := [], mem := m, os := os0 } := rfl
    rw [hst]
    exact htl29 R1 (idx_p + 1) hR_pp hR_end rfl (by omega)
  · simp only [hslash, ↓reduceIte]
    refine ⟨fun h => False.elim (h rfl), fun _ => ?_⟩
    rw [← hR_p]
    exact htl29 R idx_p hR_pp hR_end hR_p hidx_le

/-! ## 5. Phase 3: App Parsing Tail (`stmts 25..30`) -/

private def appBlockRegs (R : URLRegs) (s2 s3 s4 al an : Val) : RegEnv :=
  [ ("appnamelen", an, ptrdiffTTy),
    ("applen", al, ptrdiffTTy),
    ("slash4", s4, strTy),
    ("slash3", s3, strTy),
    ("slash2", s2, strTy) ] ++ R.toEnv

private theorem url_vcCast_ptrdiff_i64 {m : Mem} {v : BitVec IntKind.i64.bits}
    {K : Val → CTy → Prop} (hk : K (.int .i64 v) ptrdiffTTy) :
    vcCast m ptrdiffTTy (.int .i64 v) K := by
  have hbv : BitVec.ofInt IntKind.i64.bits v.toInt = v := BitVec.ofInt_toInt
  unfold vcCast vcPureCast? valIntNum Sem.ofIntCast
  simp only [ptrdiffTTy, CTy.isVoid, CTy.unqual, CTy.intKind?, IntKind.signed,
    Bool.false_eq_true, ↓reduceIte, hbv]
  exact hk

private theorem url_vcCast_ptrdiff_i32 {m : Mem} {k : Nat} (hk31 : k < 2 ^ 31)
    {K : Val → CTy → Prop} (hk : K (.int .i64 (BitVec.ofInt IntKind.i64.bits k)) ptrdiffTTy) :
    vcCast m ptrdiffTTy (.int .i32 (BitVec.ofInt IntKind.i32.bits k)) K := by
  have hki : (BitVec.ofInt IntKind.i32.bits k).toInt = k := by
    change (BitVec.ofInt 32 k).toInt = k
    rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)
  unfold vcCast vcPureCast? valIntNum Sem.ofIntCast
  simp only [ptrdiffTTy, CTy.isVoid, CTy.unqual, CTy.intKind?, IntKind.signed,
    Bool.false_eq_true, ↓reduceIte, hki]
  exact hk

private theorem url_vcCast_i32_of_i64_nat {m m_str : Mem} {k : Nat} {b : BlockId} {uo : Int64} {ulen : Nat}
    (hstr : m_str.strlenAt b uo = some ulen) (hk_le : k ≤ ulen)
    {K : Val → CTy → Prop} (hk : K (.int .i32 (BitVec.ofInt IntKind.i32.bits k)) (.int .i32)) :
    vcCast m (.int .i32) (.int .i64 (BitVec.ofInt IntKind.i64.bits k)) K := by
  have hki : (BitVec.ofInt IntKind.i64.bits k).toInt = k := url_int64_toInt_nat hstr hk_le
  unfold vcCast vcPureCast? valIntNum Sem.ofIntCast
  simp only [CTy.isVoid, CTy.unqual, CTy.intKind?, IntKind.signed,
    Bool.false_eq_true, ↓reduceIte, hki]
  exact hk

private theorem parseURL_app_tail {prog : Prog} {baseEnv : Env}
    (hP : ParseurlProgFacts prog baseEnv) (hgenv : prog.globalEnv = baseEnv)
    (hfn_log : prog.fns "RTMP_Log" = none)
    (hfn_pp : prog.fns "RTMP_ParsePlaypath" = some parseurlTU_fn_RTMP_ParsePlaypath)
    {A : URLAddrs} {m0 m : Mem} {os0 : OSState} {R : URLRegs}
    (hD : URLDisj A os0.errnoBlk)
    (hinv : URLInv prog.tags A m0 os0 m)
    (hm0_pp : m0.blocks A.bpp ≠ none) (hm0_a : m0.blocks A.ba ≠ none)
    (hR_pp : R.playpath = .ptr A.bpp A.opp)
    (hR_app : R.app = .ptr A.ba A.oa)
    (hR_end : R.end_ = .ptr A.ub (Int64.ofInt (A.uo.toInt + A.ulen)))
    (hR_ques : R.ques = .null ∨ ∃ iq < A.ulen, R.ques = .ptr A.ub (Int64.ofInt (A.uo.toInt + iq)))
    (hR_slash : R.slash = .null ∨ ∃ is_ < A.ulen, R.slash = .ptr A.ub (Int64.ofInt (A.uo.toInt + is_))) :
    vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
      { normal := fun s' =>
          ParseURLSpecPost prog.tags m0 os0
            [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
             .ptr A.bpp A.opp, .ptr A.ba A.oa] .undef (s'.exitBlock 6 0).exitFn (s'.exitBlock 6 0).os
        onBreak := fun _ => False
        onContinue := fun _ => False
        onReturn := fun rv m' os' =>
          ParseURLSpecPost prog.tags m0 os0
            [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
             .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
        onGoto := fun _ _ => False }
      { regs := R.toEnv, stack := [], mem := m, os := os0 }
      (urlAnnStmts.drop 25) := by
  let s25 := match urlAnnStmts.drop 25 with | s :: _ => s | [] => .nop
  let s26 := match urlAnnStmts.drop 26 with | s :: _ => s | [] => .nop
  let s27 := match urlAnnStmts.drop 27 with | s :: _ => s | [] => .nop
  let tl28 := urlAnnStmts.drop 28
  have hdrop25 : urlAnnStmts.drop 25 = s25 :: s26 :: s27 :: tl28 := rfl
  rw [hdrop25]
  -- Stmt 25: `if (!slash) { RTMP_Log(RTMP_LOGWARNING, "No application or playpath in URL!"); return 1; }`
  apply url_vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
  dsimp only [s25, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop, URLRegs.toEnv]
  unfold vcStmtGen
  rw [vcExprR_unary_mk, vcExprR_var_mk]
  simp only [RegEnv.lookup, beq_self_eq_true, ↓reduceIte, vcVarCont_some, isScalarPlaceTy,
    strTy, CTy.unqual, List.not_mem_nil, not_false_eq_true, true_and]
  rcases hR_slash with hslash_null | ⟨is_, his_lt, hslash_ptr⟩
  · -- `slash == NULL`: log warning and `return 1;`
    rw [hslash_null]
    refine ⟨(by intro h; cases h), ?_⟩
    simp only [vcUnary, Sem.evalUnary, vcBranch, vcTruthy]
    refine ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩
    unfold vcStmtGen
    apply url_vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
    apply url_rtmpLog_0 hP hgenv hfn_log hfn_pp hinv hD
      (hP.noGlobal "RTMP_LOGWARNING" (by simp)) hP.enumLogWarning
      (by decide) (by decide) (by decide) rfl rfl
    intro m1 hinv1
    iterate 6 vc_unfold
    exact hinv1.to_early_post 1 (.inr rfl)
  · -- `slash == url + is_` (`is_ < A.ulen`)
    rw [hslash_ptr]
    refine ⟨(by intro h; cases h), ?_⟩
    simp only [vcUnary, Sem.evalUnary, vcBranch, vcTruthy]
    refine ⟨fun h => False.elim (h rfl), fun _ => ?_⟩
    -- Stmt 26: `p = slash + 1;`
    apply url_vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
    have hadd_s := url_evalPtrAdd_const (tags := prog.tags) hinv.url_str (idx := is_) (k := 1)
      (by omega) (el := .int .i8) rfl (by decide)
    dsimp only [s26, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
      annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
    iterate 10 vc_unfold
    erw [hadd_s]; dsimp only
    apply url_vcCast_ptr (el := .int .i8) rfl
    refine ⟨.inr ⟨A.ub, _, rfl⟩, fun nv hnv => ?_⟩
    subst hnv
    let i1 : Nat := is_ + 1
    have hi1_le : i1 ≤ A.ulen := by omega
    let R1 : URLRegs := { R with p := .ptr A.ub (Int64.ofInt (A.uo.toInt + i1)), slash := .ptr A.ub (Int64.ofInt (A.uo.toInt + is_)) }
    have hst1 : SymState.mk
        [("slash", .ptr A.ub (Int64.ofInt (A.uo.toInt + is_)), strTy),
         ("ques", R.ques, strTy), ("col", R.col, strTy), ("end", R.end_, strTy),
         ("p", .ptr A.ub (Int64.ofInt (A.uo.toInt + i1)), strTy),
         ("app", R.app, avalPtrTy), ("playpath", R.playpath, avalPtrTy),
         ("port", R.port, uintPtrTy), ("host", R.host, avalPtrTy),
         ("protocol", R.protocol, intPtrTy), ("url", R.url, cstrTy)]
        [] m os0 = { regs := R1.toEnv, stack := [], mem := m, os := os0 } := rfl
    rw [hst1]
    -- Stmt 27: `{ char * slash2; char * slash3 = NULL; char * slash4 = NULL; ptrdiff_t applen; ptrdiff_t appnamelen; ... }`
    apply url_vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
    let b27 := match s27 with | .block ss => ss | s => [s]
    have hs27_eq : s27 = .block b27 := rfl
    let b27_tail_fin := b27.drop 11
    let b27_after_slashes := b27.drop 8
    have hb27_0_7 : b27 = (b27.take 8) ++ b27_after_slashes := (List.take_append_drop 8 b27).symm
    -- Join Point B: `b27.drop 11` = `[if (applen > 2147483647) return 0;, app->av_val = p;, app->av_len = (int)applen;, RTMP_Log(...);, p += appnamelen;]`
    have happ_finish : ∀ (m_f : Mem) (s2 s3 s4 : Val) (al_n an_n : Nat),
        URLInv prog.tags A m0 os0 m_f →
        al_n ≤ A.ulen - i1 → an_n ≤ A.ulen - i1 →
        vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
          { normal := fun s' =>
              vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
                { normal := fun s'' =>
                    ParseURLSpecPost prog.tags m0 os0
                      [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                       .ptr A.bpp A.opp, .ptr A.ba A.oa] .undef (s''.exitBlock 6 0).exitFn (s''.exitBlock 6 0).os
                  onBreak := fun _ => False
                  onContinue := fun _ => False
                  onReturn := fun rv m' os' =>
                    ParseURLSpecPost prog.tags m0 os0
                      [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                       .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
                  onGoto := fun _ _ => False }
                (s'.exitBlock 11 0) tl28
            onBreak := fun _ => False
            onContinue := fun _ => False
            onReturn := fun rv m' os' =>
              ParseURLSpecPost prog.tags m0 os0
                [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                 .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
            onGoto := fun _ _ => False }
          { regs := appBlockRegs R1 s2 s3 s4
              (.int .i64 (BitVec.ofInt IntKind.i64.bits al_n))
              (.int .i64 (BitVec.ofInt IntKind.i64.bits an_n))
            stack := [], mem := m_f, os := os0 } b27_tail_fin := by
      intro m_f s2 s3 s4 al_n an_n hinv_f hal_le han_le
      let bf0 := match b27_tail_fin with | s :: _ => s | [] => .nop
      let bf1 := match b27_tail_fin.drop 1 with | s :: _ => s | [] => .nop
      let bf2 := match b27_tail_fin.drop 2 with | s :: _ => s | [] => .nop
      let bf3 := match b27_tail_fin.drop 3 with | s :: _ => s | [] => .nop
      let bf4 := match b27_tail_fin.drop 4 with | s :: _ => s | [] => .nop
      have hbf_eq : b27_tail_fin = [bf0, bf1, bf2, bf3, bf4] := rfl
      rw [hbf_eq]
      -- bf0: `if (applen > 2147483647) return 0;`
      apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_bf0 hK_bf0
      dsimp only [bf0, b27_tail_fin, b27, s27, urlAnnStmts, urlAnnCfg, annotateCStmt,
        annotateCStmtAux, annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop,
        appBlockRegs, URLRegs.toEnv, List.cons_append, List.nil_append]
      iterate 10 vc_unfold
      constructor
      · intro _; iterate 6 vc_unfold
        exact hinv_f.to_early_post 0 (.inl rfl)
      · intro _
        rw [hK_bf0]
        -- bf1: `app->av_val = p;` & bf2: `app->av_len = (int)applen;`
        let al32 : BitVec IntKind.i32.bits := BitVec.ofInt IntKind.i32.bits al_n
        obtain ⟨m_a1, m_a2, hwa1, hwa2, hinv_a2⟩ :=
          hinv_f.write_app hP.aval hD hm0_a (.inr ⟨A.ub, Int64.ofInt (A.uo.toInt + i1), rfl⟩) al32
        obtain ⟨_, _, blkA0, hpA0, hba0, _, _, _⟩ := hinv_f.appCell
        injection hpA0 with h1 h2; subst h1 h2
        have hba1 : ∃ blk, m_a1.blocks A.ba = some blk := by
          unfold Sem.writeVal at hwa1
          simp only [strTy, CTy.isConst, Bool.not_false, guard_true, hba0, CTy.unqual,
            bind, Option.bind] at hwa1
          split at hwa1
          · cases hwa1
          · exact ⟨_, writeBytes_blocks_eq hba0 hwa1⟩
        have hfl_val : fieldLayout? prog.tags avalTy "av_val" = some (0, strTy) := hP.aval.valField
        have hfl_len : fieldLayout? prog.tags avalTy "av_len" = some (8, .int .i32) := hP.aval.lenField
        have ho0_a : Int64.ofInt (A.oa.toInt + (0 : Nat)) = A.oa := by
          rw [Int.ofNat_zero, Int.add_zero, int64_ofInt_toInt_self]
        apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_bf1 hK_bf1
        dsimp only [bf1, b27_tail_fin, b27, s27, urlAnnStmts, urlAnnCfg, annotateCStmt,
          annotateCStmtAux, annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
        iterate 12 vc_unfold
        rw [hR_app]
        simp only [hfl_val, ho0_a, strTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
        refine ⟨(by intro h; cases h), (by intro h; cases h), ⟨blkA0, hba0⟩,
          .inr ⟨A.ub, _, rfl⟩, ?_⟩
        rw [hwa1]; dsimp only; rw [hK_bf1]
        -- bf2: `app->av_len = (int)applen;`
        apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_bf2 hK_bf2
        dsimp only [bf2, b27_tail_fin, b27, s27, urlAnnStmts, urlAnnCfg, annotateCStmt,
          annotateCStmtAux, annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
        iterate 12 vc_unfold
        simp only [hfl_len, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
        iterate 8 vc_unfold
        rw [url_int64_toInt_nat hinv_f.url_str (by omega)]
        refine ⟨hba1, ⟨al32, rfl⟩, ?_⟩
        rw [hwa2]; dsimp only; rw [hK_bf2]
        -- bf3: `RTMP_Log(RTMP_LOGDEBUG, "Parsed app     : %.*s", (int)applen, p);`
        apply url_vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
        have hregs_f : [ ("appnamelen", Val.int .i64 (BitVec.ofInt IntKind.i64.bits an_n), ptrdiffTTy),
            ("applen", Val.int .i64 (BitVec.ofInt IntKind.i64.bits al_n), ptrdiffTTy),
            ("slash4", s4, strTy), ("slash3", s3, strTy), ("slash2", s2, strTy),
            ("slash", Val.ptr A.ub (Int64.ofInt (A.uo.toInt + is_)), strTy),
            ("ques", R.ques, strTy), ("col", R.col, strTy), ("end", R.end_, strTy),
            ("p", Val.ptr A.ub (Int64.ofInt (A.uo.toInt + i1)), strTy),
            ("app", Val.ptr A.ba A.oa, avalPtrTy), ("playpath", R.playpath, avalPtrTy),
            ("port", R.port, uintPtrTy), ("host", R.host, avalPtrTy),
            ("protocol", R.protocol, intPtrTy), ("url", R.url, cstrTy) ] =
            appBlockRegs { R1 with app := .ptr A.ba A.oa } s2 s3 s4
              (.int .i64 (BitVec.ofInt IntKind.i64.bits al_n))
              (.int .i64 (BitVec.ofInt IntKind.i64.bits an_n)) := rfl
        rw [hregs_f]
        dsimp only [bf3, b27_tail_fin, b27, s27, urlAnnStmts, urlAnnCfg, annotateCStmt,
          annotateCStmtAux, annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
        apply url_rtmpLog_2_i32_ptr hP hgenv hfn_log hfn_pp hinv_a2 hD
          (hP.noGlobal "RTMP_LOGDEBUG" (by simp)) hP.enumLogDebug
          (by decide) (by decide) (by decide) rfl rfl
          (arg1Val := al32) (arg2Val := .ptr A.ub (Int64.ofInt (A.uo.toInt + i1))) (arg2Ty := strTy)
          (fun m1 K hinv1 hk1 => by
            dsimp only [appBlockRegs, R1, URLRegs.toEnv, List.cons_append, List.nil_append]
            iterate 6 vc_unfold
            rw [url_int64_toInt_nat hinv1.url_str (by omega)]
            exact hk1)
          (fun m1 K _ _ hk2 => by
            dsimp only [appBlockRegs, R1, URLRegs.toEnv, List.cons_append, List.nil_append]
            iterate 4 vc_unfold
            exact hk2)
        intro m_a3 hinv_a3
        -- bf4: `p += appnamelen;`
        dsimp only
        rw [vcStmtListGen_singleton_mk]
        have hadd_an := url_evalPtrAdd_i64 (tags := prog.tags) hinv_a3.url_str (idx := i1) (k := an_n)
          (by omega) (el := .int .i8) rfl
        dsimp only [bf4, b27_tail_fin, b27, s27, urlAnnStmts, urlAnnCfg, annotateCStmt,
          annotateCStmtAux, annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop,
          appBlockRegs, R1, URLRegs.toEnv, List.cons_append, List.nil_append]
        iterate 10 vc_unfold
        erw [hadd_an]; dsimp only
        apply url_vcCast_ptr (el := .int .i8) rfl
        refine ⟨.inr ⟨A.ub, _, rfl⟩, fun nv hnv => ?_⟩
        subst hnv
        let R2 : URLRegs := { R1 with app := .ptr A.ba A.oa, p := .ptr A.ub (Int64.ofInt (A.uo.toInt + ((i1 + an_n : Nat) : Int))) }
        exact parseURL_playpath_tail (R := R2) hP hgenv hfn_log hfn_pp hD hinv_a3 hm0_pp hR_pp hR_end rfl (by omega)
    -- Join Point A: `b27_after_slashes` (`applen = end - p; appnamelen = applen; if (ques && ...) ...`)
    have happ_after_slashes : ∀ (m_s : Mem) (s2 s3 s4 : Val),
        URLInv prog.tags A m0 os0 m_s →
        (s2 = .null ∨ ∃ j, i1 ≤ j ∧ j < A.ulen ∧ s2 = .ptr A.ub (Int64.ofInt (A.uo.toInt + j))) →
        (s3 = .null ∨ ∃ j, i1 ≤ j ∧ j < A.ulen ∧ s3 = .ptr A.ub (Int64.ofInt (A.uo.toInt + j))) →
        (s4 = .null ∨ ∃ j, i1 ≤ j ∧ j < A.ulen ∧ s4 = .ptr A.ub (Int64.ofInt (A.uo.toInt + j))) →
        vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
          { normal := fun s' =>
              vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
                { normal := fun s'' =>
                    ParseURLSpecPost prog.tags m0 os0
                      [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                       .ptr A.bpp A.opp, .ptr A.ba A.oa] .undef (s''.exitBlock 6 0).exitFn (s''.exitBlock 6 0).os
                  onBreak := fun _ => False
                  onContinue := fun _ => False
                  onReturn := fun rv m' os' =>
                    ParseURLSpecPost prog.tags m0 os0
                      [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                       .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
                  onGoto := fun _ _ => False }
                (s'.exitBlock 11 0) tl28
            onBreak := fun _ => False
            onContinue := fun _ => False
            onReturn := fun rv m' os' =>
              ParseURLSpecPost prog.tags m0 os0
                [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                 .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
            onGoto := fun _ _ => False }
          { regs := appBlockRegs R1 s2 s3 s4 .undef .undef, stack := [], mem := m_s, os := os0 }
          b27_after_slashes := by
      intro m_s s2 s3 s4 hinv_s hs2 hs3 hs4
      let ba0 := match b27_after_slashes with | s :: _ => s | [] => .nop
      let ba1 := match b27_after_slashes.drop 1 with | s :: _ => s | [] => .nop
      let ba2 := match b27_after_slashes.drop 2 with | s :: _ => s | [] => .nop
      have hba_eq : b27_after_slashes = ba0 :: ba1 :: ba2 :: b27_tail_fin := rfl
      rw [hba_eq]
      -- ba0: `applen = end - p;`
      apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_ba0 hK_ba0
      have hdiff_ep := url_evalPtrDiff (tags := prog.tags) hinv_s.url_str (Nat.le_refl A.ulen) hi1_le
        (el1 := .int .i8) (el2 := .int .i8) rfl
      have hsub_n : ((A.ulen : Int) - (i1 : Int)) = ((A.ulen - i1 : Nat) : Int) := by omega
      rw [hsub_n] at hdiff_ep
      dsimp only [ba0, b27_after_slashes, b27, s27, urlAnnStmts, urlAnnCfg, annotateCStmt,
        annotateCStmtAux, annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop,
        appBlockRegs, URLRegs.toEnv, List.cons_append, List.nil_append]
      iterate 10 vc_unfold
      rw [hR_end]
      refine ⟨(by intro h; cases h), (by intro h; cases h), ?_⟩
      apply url_vcBinary_ptr rfl hdiff_ep
      apply url_vcCast_ptrdiff_i64
      refine ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩; subst hnv
      rw [hK_ba0]
      -- ba1: `appnamelen = applen;`
      apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_ba1 hK_ba1
      dsimp only [ba1, b27_after_slashes, b27, s27, urlAnnStmts, urlAnnCfg, annotateCStmt,
        annotateCStmtAux, annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
      iterate 4 vc_unfold
      refine ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩; subst hnv
      rw [hK_ba1]
      -- ba2: `if (ques && ques >= p && strstr(p, "slist=")) ... else if (strncmp(p, "ondemand/", 9) == 0) ... else ...`
      apply url_vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
      let R1e : URLRegs := { R1 with end_ := .ptr A.ub (Int64.ofInt (A.uo.toInt + A.ulen)) }
      let else_slist := match ba2 with | .ifStmt _ _ (some e) => e | _ => .nop
      have h_else_slist : ∀ m_e, URLInv prog.tags A m0 os0 m_e →
          vcStmtGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
            { normal := fun s1 =>
                vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
                  { normal := fun s' =>
                      vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
                        { normal := fun s'' =>
                            ParseURLSpecPost prog.tags m0 os0
                              [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                               .ptr A.bpp A.opp, .ptr A.ba A.oa] .undef (s''.exitBlock 6 0).exitFn (s''.exitBlock 6 0).os
                          onBreak := fun _ => False
                          onContinue := fun _ => False
                          onReturn := fun rv m' os' =>
                            ParseURLSpecPost prog.tags m0 os0
                              [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                               .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
                          onGoto := fun _ _ => False }
                        (s'.exitBlock 11 0) tl28
                    onBreak := fun _ => False
                    onContinue := fun _ => False
                    onReturn := fun rv m' os' =>
                      ParseURLSpecPost prog.tags m0 os0
                        [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                         .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
                    onGoto := fun _ _ => False }
                  s1 b27_tail_fin
              onBreak := fun _ => False
              onContinue := fun _ => False
              onReturn := fun rv m' os' =>
                ParseURLSpecPost prog.tags m0 os0
                  [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                   .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
              onGoto := fun _ _ => False }
            { regs := appBlockRegs R1e s2 s3 s4
                (.int .i64 (BitVec.ofInt IntKind.i64.bits ((A.ulen - i1 : Nat) : Int)))
                (.int .i64 (BitVec.ofInt IntKind.i64.bits ((A.ulen - i1 : Nat) : Int)))
              stack := [], mem := m_e, os := os0 } else_slist := by
        intro m_e hinv_e
        dsimp only [else_slist, ba2, b27_after_slashes, b27, s27, urlAnnStmts, urlAnnCfg,
          annotateCStmt, annotateCStmtAux, annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
        unfold vcStmtGen
        rw [vcExprR_binary_mk]
        apply url_strncmp_expr hP hgenv hfn_log hfn_pp hinv_e rfl hi1_le (n := 9) (lit := "ondemand/")
          (by decide) (by decide) (by decide) (by decide)
          (fun K hk => by
            dsimp only [appBlockRegs, R1e, R1, URLRegs.toEnv, List.cons_append, List.nil_append]
            iterate 4 vc_unfold
            exact hk)
        intro r m_nc hinv_nc hr0
        rw [vcExprR_lit_mk]
        dsimp only [vcBinary, CTy.isPtr, CTy.unqual, isFnCTy, CTy.intKind?, Sem.ofIntCast]
        erw [url_vcIntBinOp_i32_eq_0 r]
        dsimp only
        refine ⟨trivial, ?_⟩
        unfold vcBranch vcTruthy; dsimp only
        by_cases hreq : r.toInt = 0
        · refine ⟨fun _ => ?_, fun h => absurd (by simp [hreq]; decide) h⟩
          have hr_bv0 : r = 0 := BitVec.eq_of_toInt_eq (by simpa using hreq)
          have h9_le : 9 ≤ A.ulen - i1 := hr0 hr_bv0
          -- `{ applen = 8; appnamelen = 8; }`
          dsimp only [appBlockRegs, R1e, R1, URLRegs.toEnv, List.cons_append, List.nil_append]
          iterate 14 vc_unfold
          refine ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩; subst hnv
          iterate 10 vc_unfold
          refine ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩; subst hnv
          have hst_8 : SymState.exitBlock
              { regs := appBlockRegs R1e s2 s3 s4
                  (.int .i64 (BitVec.ofInt IntKind.i64.bits 8))
                  (.int .i64 (BitVec.ofInt IntKind.i64.bits 8)),
                stack := [], mem := m_nc, os := os0 } 16 0 =
              { regs := appBlockRegs R1 s2 s3 s4
                  (.int .i64 (BitVec.ofInt IntKind.i64.bits 8))
                  (.int .i64 (BitVec.ofInt IntKind.i64.bits 8)),
                stack := [], mem := m_nc, os := os0 } := by
            simp [SymState.exitBlock, Mem.freeStack, appBlockRegs, R1e, R1, URLRegs.toEnv, hR_end]
          change vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
            _ (SymState.exitBlock
                { regs := appBlockRegs R1e s2 s3 s4
                    (.int .i64 (BitVec.ofInt IntKind.i64.bits 8))
                    (.int .i64 (BitVec.ofInt IntKind.i64.bits 8)),
                  stack := [], mem := m_nc, os := os0 } 16 0) b27_tail_fin
          rw [hst_8]
          exact happ_finish m_nc s2 s3 s4 8 8 hinv_nc (by omega) (by omega)
        · refine ⟨fun h => False.elim (by simp [hreq] at h), fun _ => ?_⟩
          -- `{ if (slash4) appnamelen = slash4 - p; else if (slash3) ... else if (slash2) ...; applen = appnamelen; }`
          unfold vcStmtGen
          apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_s234 hK_s234
          -- Factor join after `if (slash4) ... else if (slash3) ... else if (slash2) ...`
          have h_after_s234 : ∀ an_n ≤ A.ulen - i1,
              vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
                { normal := fun s' =>
                    vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
                      { normal := fun s'' =>
                          vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
                            { normal := fun s''' =>
                                ParseURLSpecPost prog.tags m0 os0
                                  [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                                   .ptr A.bpp A.opp, .ptr A.ba A.oa] .undef (s'''.exitBlock 6 0).exitFn (s'''.exitBlock 6 0).os
                              onBreak := fun _ => False
                              onContinue := fun _ => False
                              onReturn := fun rv m' os' =>
                                ParseURLSpecPost prog.tags m0 os0
                                  [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                                   .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
                              onGoto := fun _ _ => False }
                            (s''.exitBlock 11 0) tl28
                        onBreak := fun _ => False
                        onContinue := fun _ => False
                        onReturn := fun rv m' os' =>
                          ParseURLSpecPost prog.tags m0 os0
                            [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                             .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
                        onGoto := fun _ _ => False }
                      (s'.exitBlock 16 0) b27_tail_fin
                  onBreak := fun _ => False
                  onContinue := fun _ => False
                  onReturn := fun rv m' os' =>
                    ParseURLSpecPost prog.tags m0 os0
                      [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                       .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
                  onGoto := fun _ _ => False }
                { regs := appBlockRegs R1e s2 s3 s4
                    (.int .i64 (BitVec.ofInt IntKind.i64.bits ((A.ulen - i1 : Nat) : Int)))
                    (.int .i64 (BitVec.ofInt IntKind.i64.bits an_n)),
                  stack := [], mem := m_nc, os := os0 }
                [.expr (.assign .eq (.var "applen") (.var "appnamelen"))] := by
            intro an_n han_n
            rw [vcStmtListGen_singleton_mk]
            dsimp only [appBlockRegs, R1e, R1, URLRegs.toEnv, List.cons_append, List.nil_append]
            iterate 8 vc_unfold
            refine ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩; subst hnv
            rw [← hR_end]
            exact happ_finish m_nc s2 s3 s4 an_n an_n hinv_nc han_n han_n
          -- Step `if (slash4) ... else if (slash3) ... else if (slash2) ...`
          dsimp only [appBlockRegs, R1e, R1, URLRegs.toEnv, List.cons_append, List.nil_append]
          iterate 6 vc_unfold
          rcases hs4 with rfl | ⟨j4, hj4_ge, hj4_lt, rfl⟩
          · refine ⟨(by intro h; cases h), ?_⟩
            unfold vcBranch vcTruthy; dsimp only
            refine ⟨fun h => False.elim h, fun _ => ?_⟩
            iterate 6 vc_unfold
            rcases hs3 with rfl | ⟨j3, hj3_ge, hj3_lt, rfl⟩
            · refine ⟨(by intro h; cases h), ?_⟩
              dsimp only
              refine ⟨fun h => False.elim h, fun _ => ?_⟩
              iterate 6 vc_unfold
              rcases hs2 with rfl | ⟨j2, hj2_ge, hj2_lt, rfl⟩
              · refine ⟨(by intro h; cases h), ?_⟩
                dsimp only
                refine ⟨fun h => False.elim h, fun _ => ?_⟩
                rw [hK_s234]
                dsimp only [List.length, appBlockRegs, R1e, R1, URLRegs.toEnv, List.cons_append, List.nil_append]
                exact h_after_s234 (A.ulen - i1) (Nat.le_refl _)
              · refine ⟨(by intro h; cases h), ?_⟩
                dsimp only
                refine ⟨fun _ => ?_, fun h => False.elim (h trivial)⟩
                iterate 10 vc_unfold
                have hd2 := url_evalPtrDiff (tags := prog.tags) hinv_nc.url_str (Nat.le_of_lt hj2_lt) hi1_le
                  (el1 := .int .i8) (el2 := .int .i8) rfl
                rw [show (j2 : Int) - (i1 : Int) = ((j2 - i1 : Nat) : Int) by omega] at hd2
                apply url_vcBinary_ptr rfl hd2
                apply url_vcCast_ptrdiff_i64
                refine ⟨⟨_, rfl⟩, url_vcBindVal ?_⟩
                rw [hK_s234]
                dsimp only [List.length, appBlockRegs, R1e, R1, URLRegs.toEnv, List.cons_append, List.nil_append]
                exact h_after_s234 (j2 - i1) (by omega)
            · refine ⟨(by intro h; cases h), ?_⟩
              dsimp only
              refine ⟨fun _ => ?_, fun h => False.elim (h trivial)⟩
              iterate 10 vc_unfold
              have hd3 := url_evalPtrDiff (tags := prog.tags) hinv_nc.url_str (Nat.le_of_lt hj3_lt) hi1_le
                (el1 := .int .i8) (el2 := .int .i8) rfl
              rw [show (j3 : Int) - (i1 : Int) = ((j3 - i1 : Nat) : Int) by omega] at hd3
              apply url_vcBinary_ptr rfl hd3
              apply url_vcCast_ptrdiff_i64
              refine ⟨⟨_, rfl⟩, url_vcBindVal ?_⟩
              rw [hK_s234]
              dsimp only [List.length, appBlockRegs, R1e, R1, URLRegs.toEnv, List.cons_append, List.nil_append]
              exact h_after_s234 (j3 - i1) (by omega)
          · refine ⟨(by intro h; cases h), ?_⟩
            unfold vcBranch vcTruthy; dsimp only
            refine ⟨fun _ => ?_, fun h => False.elim (h trivial)⟩
            iterate 10 vc_unfold
            have hd4 := url_evalPtrDiff (tags := prog.tags) hinv_nc.url_str (Nat.le_of_lt hj4_lt) hi1_le
              (el1 := .int .i8) (el2 := .int .i8) rfl
            rw [show (j4 : Int) - (i1 : Int) = ((j4 - i1 : Nat) : Int) by omega] at hd4
            apply url_vcBinary_ptr rfl hd4
            apply url_vcCast_ptrdiff_i64
            refine ⟨⟨_, rfl⟩, url_vcBindVal ?_⟩
            rw [hK_s234]
            dsimp only [List.length, appBlockRegs, R1e, R1, URLRegs.toEnv, List.cons_append, List.nil_append]
            exact h_after_s234 (j4 - i1) (by omega)
      -- Now step `ba2`: `if (ques && ques >= p && strstr(p, "slist=")) { appnamelen = ques - p; } else else_slist`
      have hba2_eq : ba2 = .ifStmt (.logAnd (.logAnd (.var "ques") (.binary .ge (.var "ques") (.var "p")))
          (.call (.var "strstr") [.var "p", .strLit "slist="]))
          (.block [.expr (.assign .eq (.var "appnamelen") (.binary .sub (.var "ques") (.var "p")))])
          (some else_slist) := rfl
      rw [hba2_eq]
      change vcStmtGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
        _ { regs := appBlockRegs R1e s2 s3 s4
              (.int .i64 (BitVec.ofInt IntKind.i64.bits ((A.ulen - i1 : Nat) : Int)))
              (.int .i64 (BitVec.ofInt IntKind.i64.bits ((A.ulen - i1 : Nat) : Int))),
            stack := [], mem := m_s, os := os0 } _
      iterate 6 vc_unfold
      rcases hR_ques with hq_null | ⟨iq, hiq_lt, hq_ptr⟩
      · -- `ques == NULL` → short-circuit `&&` to `0` → `else_slist`
        have hlu_q : (appBlockRegs R1e s2 s3 s4
            (.int .i64 (BitVec.ofInt IntKind.i64.bits ((A.ulen - i1 : Nat) : Int)))
            (.int .i64 (BitVec.ofInt IntKind.i64.bits ((A.ulen - i1 : Nat) : Int)))).lookup "ques" =
            some (.null, strTy) := by simp [appBlockRegs, R1e, R1, URLRegs.toEnv, hq_null]
        simp only [hlu_q, vcVarCont_some, isScalarPlaceTy, strTy, CTy.unqual,
          List.not_mem_nil, not_false_eq_true, true_and]
        refine ⟨(by intro h; cases h), ?_⟩
        unfold vcBranch vcTruthy; dsimp only
        refine ⟨fun h => False.elim h, fun _ => ⟨fun h => False.elim (h rfl), fun _ => ⟨fun h => False.elim (h rfl), fun _ => h_else_slist m_s hinv_s⟩⟩⟩
      · -- `ques == url + iq` (`iq < A.ulen`)
        have hlu_q : (appBlockRegs R1e s2 s3 s4
            (.int .i64 (BitVec.ofInt IntKind.i64.bits ((A.ulen - i1 : Nat) : Int)))
            (.int .i64 (BitVec.ofInt IntKind.i64.bits ((A.ulen - i1 : Nat) : Int)))).lookup "ques" =
            some (.ptr A.ub (Int64.ofInt (A.uo.toInt + iq)), strTy) := by
          simp [appBlockRegs, R1e, R1, URLRegs.toEnv, hq_ptr]
        simp only [hlu_q, vcVarCont_some, isScalarPlaceTy, strTy, CTy.unqual,
          List.not_mem_nil, not_false_eq_true, true_and]
        refine ⟨(by intro h; cases h), ?_⟩
        unfold vcBranch vcTruthy; dsimp only
        refine ⟨fun _ => ?_, fun h => False.elim (h trivial)⟩
        -- Evaluate `ques >= p`
        have hlu_p : (appBlockRegs R1e s2 s3 s4
            (.int .i64 (BitVec.ofInt IntKind.i64.bits ((A.ulen - i1 : Nat) : Int)))
            (.int .i64 (BitVec.ofInt IntKind.i64.bits ((A.ulen - i1 : Nat) : Int)))).lookup "p" =
            some (.ptr A.ub (Int64.ofInt (A.uo.toInt + i1)), strTy) := rfl
        rw [vcExprR_binary_mk, vcExprR_var_mk]
        simp only [hlu_q, vcVarCont_some, isScalarPlaceTy, strTy, CTy.unqual,
          List.not_mem_nil, not_false_eq_true, true_and]
        refine ⟨(by intro h; cases h), ?_⟩
        rw [vcExprR_var_mk]
        simp only [hlu_p, vcVarCont_some, isScalarPlaceTy, strTy, CTy.unqual,
          List.not_mem_nil, not_false_eq_true, true_and]
        refine ⟨(by intro h; cases h), ?_⟩
        have hge_qp := url_evalPtrCmp (tags := prog.tags) (.inr (.inr (.inr rfl))) hinv_s.url_str
          (Nat.le_of_lt hiq_lt) hi1_le (el1 := .int .i8) (el2 := .int .i8)
        apply url_vcBinary_ptr rfl hge_qp
        dsimp only
        by_cases hge : i1 ≤ iq
        · have hord : Sem.cmpOrd .ge (iq : Int) (i1 : Int) = true := by simp [Sem.cmpOrd]; omega
          simp only [hord, ↓reduceIte]
          refine ⟨fun _ => ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩, fun h => False.elim (h (by decide))⟩
          -- Evaluate `strstr(p, "slist=")`
          apply url_strstr_expr hP hgenv hfn_log hfn_pp hinv_s rfl hi1_le (lit := "slist=")
            (by decide) (by decide)
            (fun K hk => by
              dsimp only [appBlockRegs, R1e, R1, URLRegs.toEnv, List.cons_append, List.nil_append]
              iterate 4 vc_unfold
              exact hk)
          intro rv_ss m_ss hinv_ss hss_res
          rcases hss_res with rfl | ⟨jss, _, _, rfl⟩
          · -- `strstr == NULL` → `else_slist`
            dsimp only
            exact ⟨fun h => False.elim h, fun _ => ⟨fun h => False.elim (h rfl), fun _ => h_else_slist m_ss hinv_ss⟩⟩
          · -- `strstr != NULL` → `{ appnamelen = ques - p; }` → `happ_finish`
            dsimp only
            refine ⟨fun _ => ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩, fun h => False.elim (h trivial)⟩
            dsimp only [appBlockRegs, R1e, R1, URLRegs.toEnv, List.cons_append, List.nil_append]
            iterate 10 vc_unfold
            rw [hq_ptr]
            have hdq := url_evalPtrDiff (tags := prog.tags) hinv_ss.url_str (Nat.le_of_lt hiq_lt) hi1_le
              (el1 := .int .i8) (el2 := .int .i8) rfl
            rw [show (iq : Int) - (i1 : Int) = ((iq - i1 : Nat) : Int) by omega] at hdq
            refine ⟨(by intro h; cases h), ?_⟩
            apply url_vcBinary_ptr rfl hdq
            apply url_vcCast_ptrdiff_i64
            refine ⟨⟨_, rfl⟩, fun nv hnv => ?_⟩; subst hnv
            rw [← hR_end, ← hq_ptr]
            exact happ_finish m_ss s2 s3 s4 (A.ulen - i1) (iq - i1) hinv_ss (Nat.le_refl _) (by omega)
        · have hord : Sem.cmpOrd .ge (iq : Int) (i1 : Int) = false := by simp [Sem.cmpOrd]; omega
          simp only [hord, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun h => False.elim (h rfl), fun _ => ⟨fun h => False.elim (h rfl), fun _ => ⟨fun h => False.elim (h rfl), fun _ => h_else_slist m_s hinv_s⟩⟩⟩
    -- Now step the top of Stmt 27: 5 local decls + `slash2/3/4 = strchr(...)`!
    rw [hs27_eq]
    unfold vcStmtGen
    rw [hb27_0_7]
    apply vcStmtListGen_append (fun _ => rfl) (fun _ => rfl)
    · -- First 8 stmts of Stmt 27: 5 decls + `slash2` + `if (slash2) slash3 = ...` + `if (slash3) slash4 = ...`
      let d0 := match b27 with | s :: _ => s | [] => .nop
      let d1 := match b27.drop 1 with | s :: _ => s | [] => .nop
      let d2 := match b27.drop 2 with | s :: _ => s | [] => .nop
      let d3 := match b27.drop 3 with | s :: _ => s | [] => .nop
      let d4 := match b27.drop 4 with | s :: _ => s | [] => .nop
      let d5 := match b27.drop 5 with | s :: _ => s | [] => .nop
      let d6 := match b27.drop 6 with | s :: _ => s | [] => .nop
      let d7 := match b27.drop 7 with | s :: _ => s | [] => .nop
      have ht8 : b27.take 8 = [d0, d1, d2, d3, d4, d5, d6, d7] := rfl
      rw [ht8]
      -- d0..d4: 5 register local decls (`slash2`, `slash3 = NULL`, `slash4 = NULL`, `applen`, `appnamelen`)
      have hcd_s2 : (["av"].contains "slash2") = false := rfl
      have hcd_s3 : (["av"].contains "slash3") = false := rfl
      have hcd_s4 : (["av"].contains "slash4") = false := rfl
      have hcd_al : (["av"].contains "applen") = false := rfl
      have hcd_an : (["av"].contains "appnamelen") = false := rfl
      have hsz_ptr : max 1 (sizeofTy prog.tags strTy) < ptrDiffLimit := by
        rw [sizeofTy_ptr]; decide
      have hal_ptr : 0 < max 1 (alignofTy prog.tags strTy) := by
        rw [alignofTy_ptr]; decide
      have hsz_pd : max 1 (sizeofTy prog.tags ptrdiffTTy) < ptrDiffLimit := by
        rw [show sizeofTy prog.tags ptrdiffTTy = sizeofTy prog.tags (.int .i64) from by
          rw [← sizeofTy_unqual]; rfl, sizeofTy_int]; decide
      have hal_pd : 0 < max 1 (alignofTy prog.tags ptrdiffTTy) := by
        rw [show alignofTy prog.tags ptrdiffTTy = alignofTy prog.tags (.int .i64) from by
          rw [← alignofTy_unqual]; rfl, alignofTy_int]; decide
      apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_d0 hK_d0
      dsimp only [d0, b27, s27, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
        annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
      rw [hcd_s2]; simp only [Bool.false_eq_true, ↓reduceIte, vcStmtGen, vcDeclList]
      refine ⟨hsz_ptr, hal_ptr, rfl, ?_⟩; rw [hK_d0]
      apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_d1 hK_d1
      dsimp only [d1, b27, s27, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
        annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
      rw [hcd_s3]; simp only [Bool.false_eq_true, ↓reduceIte, vcStmtGen, vcDeclList]
      iterate 8 vc_unfold
      refine ⟨hsz_ptr, hal_ptr, .inl rfl, ?_⟩; rw [hK_d1]
      apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_d2 hK_d2
      dsimp only [d2, b27, s27, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
        annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
      rw [hcd_s4]; simp only [Bool.false_eq_true, ↓reduceIte, vcStmtGen, vcDeclList]
      iterate 8 vc_unfold
      refine ⟨hsz_ptr, hal_ptr, .inl rfl, ?_⟩; rw [hK_d2]
      apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_d3 hK_d3
      dsimp only [d3, b27, s27, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
        annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
      rw [hcd_al]; simp only [Bool.false_eq_true, ↓reduceIte, vcStmtGen, vcDeclList]
      refine ⟨hsz_pd, hal_pd, rfl, ?_⟩; rw [hK_d3]
      apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_d4 hK_d4
      dsimp only [d4, b27, s27, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
        annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
      rw [hcd_an]; simp only [Bool.false_eq_true, ↓reduceIte, vcStmtGen, vcDeclList]
      refine ⟨hsz_pd, hal_pd, rfl, ?_⟩; rw [hK_d4]
      -- d5: `slash2 = strchr(p, '/');`
      apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_d5 hK_d5
      change vcStmtGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
        _ { regs := appBlockRegs R1 .undef .null .null .undef .undef, stack := [], mem := m, os := os0 } _
      dsimp only [d5, b27, s27, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
        annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
      unfold vcStmtGen; rw [vcExprDiscard_assign_var_mk]
      simp only [appBlockRegs, R1, URLRegs.toEnv, List.cons_append, List.nil_append,
        RegEnv.lookup, beq_self_eq_true, ↓reduceIte]
      change vcExprR prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv
        { regs := appBlockRegs R1 .undef .null .null .undef .undef, stack := [], mem := m, os := os0 } [] [] _ _
      apply url_strchr_expr hP hgenv hfn_log hfn_pp hinv rfl hi1_le (ch := 47) (by decide) (by decide)
        (fun K hk => by
          dsimp only [appBlockRegs, R1, URLRegs.toEnv, List.cons_append, List.nil_append]
          iterate 4 vc_unfold
          exact hk)
      intro rv2 m2 hinv2 hres2
      -- Cast & assign `slash2 = rv2`
      have hsc2 : ValScalarTyped strTy rv2 := by
        rcases hres2 with rfl | ⟨_, _, _, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨_, _, rfl⟩
      refine ⟨by simp, rfl, ?_⟩
      simp only [vcDiscardAssignStepCont, appBlockRegs, R1, URLRegs.toEnv,
        List.cons_append, List.nil_append, RegEnv.lookup, assignOpToBin?,
        beq_self_eq_true, ↓reduceIte]
      refine ⟨rfl, ?_⟩
      apply url_vcCast_str_opt hsc2
      refine ⟨hsc2, url_vcBindVal ?_⟩
      rw [hK_d5]
      change vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
        _ { regs := appBlockRegs R1 rv2 .null .null .undef .undef, stack := [], mem := m2, os := os0 } [d6, d7]
      -- Factor `d7`: `if (slash3) slash4 = strchr(slash3 + 1, '/');`
      have hd7_join : ∀ (m3 : Mem) (s3 : Val),
          URLInv prog.tags A m0 os0 m3 →
          (s3 = .null ∨ ∃ j3, i1 ≤ j3 ∧ j3 < A.ulen ∧ s3 = .ptr A.ub (Int64.ofInt (A.uo.toInt + j3))) →
          vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
            { normal := fun s1 =>
                vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
                  { normal := fun s' =>
                      vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
                        { normal := fun s'' =>
                            ParseURLSpecPost prog.tags m0 os0
                              [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                               .ptr A.bpp A.opp, .ptr A.ba A.oa] .undef (s''.exitBlock 6 0).exitFn (s''.exitBlock 6 0).os
                          onBreak := fun _ => False
                          onContinue := fun _ => False
                          onReturn := fun rv m' os' =>
                            ParseURLSpecPost prog.tags m0 os0
                              [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                               .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
                          onGoto := fun _ _ => False }
                        (s'.exitBlock 11 0) tl28
                    onBreak := fun _ => False
                    onContinue := fun _ => False
                    onReturn := fun rv m' os' =>
                      ParseURLSpecPost prog.tags m0 os0
                        [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                         .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
                    onGoto := fun _ _ => False }
                  s1 b27_after_slashes
              onBreak := fun _ => False
              onContinue := fun _ => False
              onReturn := fun rv m' os' =>
                ParseURLSpecPost prog.tags m0 os0
                  [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                   .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
              onGoto := fun _ _ => False }
            { regs := appBlockRegs R1 rv2 s3 .null .undef .undef, stack := [], mem := m3, os := os0 } [d7] := by
        intro m3 s3 hinv3 hs3
        rw [vcStmtListGen_singleton_mk]
        dsimp only [d7, b27, s27, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
          annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
        unfold vcStmtGen; rw [vcExprR_var_mk]
        have hlu_s3 : (appBlockRegs R1 rv2 s3 .null .undef .undef).lookup "slash3" = some (s3, strTy) := rfl
        rw [hlu_s3, vcVarCont_some]
        simp only [isScalarPlaceTy, strTy, CTy.unqual, List.not_mem_nil, not_false_eq_true, true_and]
        rcases hs3 with rfl | ⟨j3, hj3_ge, hj3_lt, rfl⟩
        · refine ⟨(by intro h; cases h), ?_⟩
          unfold vcBranch vcTruthy; dsimp only
          exact ⟨fun h => False.elim h, fun _ => happ_after_slashes m3 rv2 .null .null hinv3 hres2 (.inl rfl) (.inl rfl)⟩
        · refine ⟨(by intro h; cases h), ?_⟩
          unfold vcBranch vcTruthy; dsimp only
          refine ⟨fun _ => ?_, fun h => False.elim (h trivial)⟩
          unfold vcStmtGen; rw [vcExprDiscard_assign_var_mk]
          change vcExprR prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv
            { regs := appBlockRegs R1 rv2 (.ptr A.ub (Int64.ofInt (A.uo.toInt + j3))) .null .undef .undef,
              stack := [], mem := m3, os := os0 } [] [] _ _
          apply url_strchr_expr hP hgenv hfn_log hfn_pp hinv3 rfl (idx := j3 + 1) (by omega) (ch := 47)
            (by decide) (by decide)
            (fun K hk => by
              dsimp only [appBlockRegs, R1, URLRegs.toEnv, List.cons_append, List.nil_append]
              iterate 8 vc_unfold
              erw [url_evalPtrAdd_const (tags := prog.tags) hinv3.url_str
                (idx := j3) (k := 1) (by omega) (el := .int .i8) rfl (by decide)]
              exact hk)
          intro rv4 m4 hinv4 hres4
          have hsc4 : ValScalarTyped strTy rv4 := by
            rcases hres4 with rfl | ⟨_, _, _, rfl⟩
            · exact .inl rfl
            · exact .inr ⟨_, _, rfl⟩
          refine ⟨by simp, rfl, ?_⟩
          simp only [vcDiscardAssignStepCont, appBlockRegs, R1, URLRegs.toEnv,
            List.cons_append, List.nil_append, RegEnv.lookup, assignOpToBin?,
            beq_self_eq_true, ↓reduceIte]
          refine ⟨rfl, ?_⟩
          apply url_vcCast_str_opt hsc4
          refine ⟨hsc4, url_vcBindVal ?_⟩
          have hres4' : rv4 = .null ∨ ∃ j, i1 ≤ j ∧ j < A.ulen ∧ rv4 = .ptr A.ub (Int64.ofInt (A.uo.toInt + j)) := by
            rcases hres4 with rfl | ⟨j4, hj4_ge, hj4_lt, rfl⟩
            · exact .inl rfl
            · exact .inr ⟨j4, by omega, hj4_lt, rfl⟩
          exact happ_after_slashes m4 rv2 (.ptr A.ub (Int64.ofInt (A.uo.toInt + j3))) rv4
            hinv4 hres2 (.inr ⟨j3, hj3_ge, hj3_lt, rfl⟩) hres4'
      -- Now step `d6`: `if (slash2) slash3 = strchr(slash2 + 1, '/');`
      apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_d6 hK_d6
      dsimp only [d6, b27, s27, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
        annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
      unfold vcStmtGen; rw [vcExprR_var_mk]
      have hlu_s2 : (appBlockRegs R1 rv2 .null .null .undef .undef).lookup "slash2" = some (rv2, strTy) := rfl
      rw [hlu_s2, vcVarCont_some]
      simp only [isScalarPlaceTy, strTy, CTy.unqual, List.not_mem_nil, not_false_eq_true, true_and]
      rcases hres2 with rfl | ⟨j2, hj2_ge, hj2_lt, rfl⟩
      · refine ⟨(by intro h; cases h), ?_⟩
        unfold vcBranch vcTruthy; dsimp only
        refine ⟨fun h => False.elim h, fun _ => ?_⟩
        rw [hK_d6]
        exact hd7_join m2 .null hinv2 (.inl rfl)
      · refine ⟨(by intro h; cases h), ?_⟩
        unfold vcBranch vcTruthy; dsimp only
        refine ⟨fun _ => ?_, fun h => False.elim (h trivial)⟩
        unfold vcStmtGen; rw [vcExprDiscard_assign_var_mk]
        change vcExprR prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv
          { regs := appBlockRegs R1 (.ptr A.ub (Int64.ofInt (A.uo.toInt + j2))) .null .null .undef .undef,
            stack := [], mem := m2, os := os0 } [] [] _ _
        apply url_strchr_expr hP hgenv hfn_log hfn_pp hinv2 rfl (idx := j2 + 1) (by omega) (ch := 47)
          (by decide) (by decide)
          (fun K hk => by
            dsimp only [appBlockRegs, R1, URLRegs.toEnv, List.cons_append, List.nil_append]
            iterate 8 vc_unfold
            erw [url_evalPtrAdd_const (tags := prog.tags) hinv2.url_str
              (idx := j2) (k := 1) (by omega) (el := .int .i8) rfl (by decide)]
            exact hk)
        intro rv3 m3 hinv3 hres3
        have hsc3 : ValScalarTyped strTy rv3 := by
          rcases hres3 with rfl | ⟨_, _, _, rfl⟩
          · exact .inl rfl
          · exact .inr ⟨_, _, rfl⟩
        refine ⟨by simp, rfl, ?_⟩
        simp only [vcDiscardAssignStepCont, appBlockRegs, R1, URLRegs.toEnv,
          List.cons_append, List.nil_append, RegEnv.lookup, assignOpToBin?,
          beq_self_eq_true, ↓reduceIte]
        refine ⟨rfl, ?_⟩
        apply url_vcCast_str_opt hsc3
        refine ⟨hsc3, url_vcBindVal ?_⟩
        rw [hK_d6]
        have hres3' : rv3 = .null ∨ ∃ j, i1 ≤ j ∧ j < A.ulen ∧ rv3 = .ptr A.ub (Int64.ofInt (A.uo.toInt + j)) := by
          rcases hres3 with rfl | ⟨j3, hj3_ge, hj3_lt, rfl⟩
          · exact .inl rfl
          · exact .inr ⟨j3, by omega, hj3_lt, rfl⟩
        exact hd7_join m3 rv3 hinv3 hres3'
    · exact fun _ h => h

/-! ## 6. Phase 2: Hostname & Port Parsing (`parsehost:` tail, `stmts 17..30`) -/

private def hostBlockRegs (R : URLRegs) (hl : Val) : RegEnv :=
  [("hostlen", hl, ptrdiffTTy)] ++ R.toEnv

private def portBlockRegs (R : URLRegs) (p2 : Val) : RegEnv :=
  [("p2", p2, .int .u32)] ++ R.toEnv

private theorem url_vcCast_u32_of_i32 {m : Mem} {v : BitVec IntKind.i32.bits}
    {K : Val → CTy → Prop}
    (hk : K (.int .u32 (BitVec.ofInt IntKind.u32.bits v.toInt)) (.int .u32)) :
    vcCast m (.int .u32) (.int .i32 v) K := by
  unfold vcCast vcPureCast? valIntNum Sem.ofIntCast
  simp only [CTy.isVoid, CTy.unqual, CTy.intKind?, IntKind.signed,
    Bool.false_eq_true, ↓reduceIte]
  exact hk

private theorem url_vcCast_u32 {m : Mem} {v : BitVec IntKind.u32.bits}
    {K : Val → CTy → Prop} (hk : K (.int .u32 v) (.int .u32)) :
    vcCast m (.int .u32) (.int .u32 v) K := by
  have hbv : BitVec.ofInt IntKind.u32.bits (v.toNat : Int) = v := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]
    have hlt : v.toNat < 2 ^ 32 := v.isLt
    change ((v.toNat : Int) % (2 ^ 32 : Int)).toNat = v.toNat; omega
  unfold vcCast vcPureCast? valIntNum Sem.ofIntCast
  simp only [CTy.isVoid, CTy.unqual, CTy.intKind?, IntKind.signed,
    Bool.false_eq_true, ↓reduceIte, hbv]
  exact hk

private theorem parseURL_parsehost_tail {prog : Prog} {baseEnv : Env}
    (hP : ParseurlProgFacts prog baseEnv) (hgenv : prog.globalEnv = baseEnv)
    (hfn_log : prog.fns "RTMP_Log" = none)
    (hfn_pp : prog.fns "RTMP_ParsePlaypath" = some parseurlTU_fn_RTMP_ParsePlaypath)
    {A : URLAddrs} {m0 m : Mem} {os0 : OSState} {R : URLRegs} {i_sep : Nat}
    (hD : URLDisj A os0.errnoBlk)
    (hinv : URLInv prog.tags A m0 os0 m)
    (hm0_h : m0.blocks A.bh ≠ none) (hm0_port : m0.blocks A.bport ≠ none)
    (hm0_pp : m0.blocks A.bpp ≠ none) (hm0_a : m0.blocks A.ba ≠ none)
    (hR_host : R.host = .ptr A.bh A.oh)
    (hR_port : R.port = .ptr A.bport A.oport)
    (hR_pp : R.playpath = .ptr A.bpp A.opp)
    (hR_app : R.app = .ptr A.ba A.oa)
    (hR_p : R.p = .ptr A.ub (Int64.ofInt (A.uo.toInt + i_sep)))
    (hi_sep : i_sep + 3 ≤ A.ulen) :
    vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
      { normal := fun s' =>
          ParseURLSpecPost prog.tags m0 os0
            [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
             .ptr A.bpp A.opp, .ptr A.ba A.oa] .undef (s'.exitBlock 6 0).exitFn (s'.exitBlock 6 0).os
        onBreak := fun _ => False
        onContinue := fun _ => False
        onReturn := fun rv m' os' =>
          ParseURLSpecPost prog.tags m0 os0
            [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
             .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
        onGoto := fun _ _ => False }
      { regs := R.toEnv, stack := [], mem := m, os := os0 }
      (urlAnnStmts.drop 17) := by
  let s17 := match urlAnnStmts.drop 17 with | s :: _ => s | [] => .nop
  let s18 := match urlAnnStmts.drop 18 with | s :: _ => s | [] => .nop
  let s19 := match urlAnnStmts.drop 19 with | s :: _ => s | [] => .nop
  let s20 := match urlAnnStmts.drop 20 with | s :: _ => s | [] => .nop
  let s21 := match urlAnnStmts.drop 21 with | s :: _ => s | [] => .nop
  let s22 := match urlAnnStmts.drop 22 with | s :: _ => s | [] => .nop
  let s23 := match urlAnnStmts.drop 23 with | s :: _ => s | [] => .nop
  let s24 := match urlAnnStmts.drop 24 with | s :: _ => s | [] => .nop
  let tl25 := urlAnnStmts.drop 25
  have hdrop17 : urlAnnStmts.drop 17 = [s17, s18, s19, s20, s21, s22, s23, s24] ++ tl25 := rfl
  rw [hdrop17]; dsimp only [List.cons_append, List.nil_append]
  -- s17: `p += 3;`
  apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_17 hK_17
  have hadd3 := url_evalPtrAdd_const (tags := prog.tags) hinv.url_str (idx := i_sep) (k := 3)
    hi_sep (el := .int .i8) rfl (by decide)
  dsimp only [s17, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop, URLRegs.toEnv]
  iterate 10 vc_unfold
  rw [hR_p]
  refine ⟨(by intro h; cases h), ?_⟩
  apply url_vcBinary_ptr rfl hadd3
  apply url_vcCast_ptr (el := .int .i8) rfl
  refine ⟨.inr ⟨A.ub, _, rfl⟩, url_vcBindVal ?_⟩
  rw [hK_17]
  let i0 : Nat := i_sep + 3
  have hi0_le : i0 ≤ A.ulen := hi_sep
  let R0 : URLRegs := { R with p := .ptr A.ub (Int64.ofInt (A.uo.toInt + i0)) }
  change vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
    _ { regs := R0.toEnv, stack := [], mem := m, os := os0 } (s18 :: s19 :: s20 :: s21 :: s22 :: s23 :: s24 :: tl25)
  -- s18: `if (*p == 0) { RTMP_Log(RTMP_LOGWARNING, "No hostname in URL!"); return 0; }`
  apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_18 hK_18
  obtain ⟨blkU0, vbyte0, hbu0, _, _, hrb0⟩ :=
    strlenAt_readVal_i8 (tags := prog.tags) hinv.url_str hi0_le (ty := .int .i8) rfl
  let vb0 : BitVec IntKind.i8.bits := vbyte0.toBitVec
  have hrd_p0 : Sem.readVal prog.tags m A.ub (Int64.ofInt (A.uo.toInt + i0)) (.int .i8) =
      some (.int .i8 vb0) := hrb0
  dsimp only [s18, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
    annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
  unfold vcStmtGen; rw [vcExprR_binary_mk, vcExprR_deref_mk, vcExprR_var_mk]
  have hlu_p0_18 : R0.toEnv.lookup "p" = some (.ptr A.ub (Int64.ofInt (A.uo.toInt + i0)), strTy) := rfl
  rw [hlu_p0_18, vcVarCont_some]
  simp only [isScalarPlaceTy, strTy, CTy.unqual, CTy.decay, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨(by intro h; cases h), ?_⟩
  simp only [vcReadDerefPlace, CTy.unqual, CTy.decay]
  refine ⟨rfl, ⟨blkU0, hbu0⟩, fun _ h => False.elim (List.not_mem_nil h), ?_⟩
  rw [hrd_p0]; dsimp only
  rw [vcExprR_lit_mk]
  dsimp only [vcBinary, CTy.isPtr, CTy.unqual, isFnCTy, CTy.intKind?, Sem.ofIntCast]
  rw [url_vcIntBinOp_i8_eq_i32]
  dsimp only
  refine ⟨trivial, ?_⟩
  unfold vcBranch vcTruthy; dsimp only
  by_cases hz0 : vb0.toInt = (BitVec.ofInt IntKind.i32.bits 0).toInt
  · simp only [hz0, ↓reduceIte]
    refine ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩
    unfold vcStmtGen
    apply url_vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
    change vcStmtGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
      _ { regs := R0.toEnv, stack := [], mem := m, os := os0 } _
    apply url_rtmpLog_0 hP hgenv hfn_log hfn_pp hinv hD
      (hP.noGlobal "RTMP_LOGWARNING" (by simp)) hP.enumLogWarning
      (by decide) (by decide) (by decide) rfl rfl
    intro m_w hinv_w
    iterate 8 vc_unfold
    exact hinv_w.to_early_post 0 (.inl rfl)
  · simp only [hz0, ↓reduceIte]
    refine ⟨fun h => False.elim (h rfl), fun _ => ?_⟩
    rw [hK_18]
    change vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
      _ { regs := R0.toEnv, stack := [], mem := m, os := os0 } (s19 :: s20 :: s21 :: s22 :: s23 :: s24 :: tl25)
    -- s19: `end = p + strlen(p);`
    apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_19 hK_19
    dsimp only [s19, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
      annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
    unfold vcStmtGen; rw [vcExprDiscard_assign_var_mk]
    have hlu_end : R0.toEnv.lookup "end" = some (R.end_, strTy) := rfl
    rw [hlu_end]; dsimp only [vcDiscardAssignVarCont]
    rw [vcExprR_binary_mk, vcExprR_var_mk]
    have hlu_p0 : R0.toEnv.lookup "p" = some (.ptr A.ub (Int64.ofInt (A.uo.toInt + i0)), strTy) := rfl
    rw [hlu_p0, vcVarCont_some]
    simp only [isScalarPlaceTy, strTy, CTy.unqual, List.not_mem_nil, not_false_eq_true, true_and]
    refine ⟨(by intro h; cases h), ?_⟩
    apply url_strlen_expr hP hgenv hfn_log hfn_pp hinv rfl hi0_le
      (fun K hk => by
        dsimp only [R0, URLRegs.toEnv]
        iterate 4 vc_unfold
        exact hk)
    intro m_sl hinv_sl
    have hadd_end := url_evalPtrAdd_u64 (tags := prog.tags) hinv_sl.url_str (idx := i0) (k := A.ulen - i0)
      (by omega) (el := .int .i8) rfl
    rw [show i0 + (A.ulen - i0) = A.ulen by omega] at hadd_end
    apply url_vcBinary_ptr rfl hadd_end
    refine ⟨by simp, rfl, ?_⟩
    simp only [vcDiscardAssignStepCont, R0, URLRegs.toEnv, RegEnv.lookup, assignOpToBin?,
      beq_self_eq_true, ↓reduceIte]
    refine ⟨rfl, ?_⟩
    apply url_vcCast_ptr (el := .int .i8) rfl
    refine ⟨.inr ⟨A.ub, _, rfl⟩, url_vcBindVal ?_⟩
    rw [hK_19]
    let R1 : URLRegs := { R0 with end_ := .ptr A.ub (Int64.ofInt (A.uo.toInt + A.ulen)) }
    change vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
      _ { regs := R1.toEnv, stack := [], mem := m_sl, os := os0 } (s20 :: s21 :: s22 :: s23 :: s24 :: tl25)
    -- s20: `col = strchr(p, ':');`
    apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_20 hK_20
    dsimp only [s20, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
      annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
    unfold vcStmtGen; rw [vcExprDiscard_assign_var_mk]
    have hlu_col20 : R1.toEnv.lookup "col" = some (R.col, strTy) := rfl
    rw [hlu_col20]; dsimp only [vcDiscardAssignVarCont]
    apply url_strchr_expr hP hgenv hfn_log hfn_pp hinv_sl rfl hi0_le (ch := 58) (by decide) (by decide)
      (fun K hk => by
        rw [vcExprR_var_mk, show R1.toEnv.lookup "p" = some (.ptr A.ub (Int64.ofInt (A.uo.toInt + i0)), strTy) from rfl, vcVarCont_some]
        simp only [isScalarPlaceTy, strTy, CTy.unqual, CTy.decay, List.not_mem_nil, not_false_eq_true, true_and]
        exact ⟨(by intro h; cases h), hk⟩)
    intro rv_c m_c hinv_c hres_c
    have hsc_c : ValScalarTyped strTy rv_c := by
      rcases hres_c with rfl | ⟨_, _, _, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨_, _, rfl⟩
    refine ⟨by simp, rfl, ?_⟩
    simp only [vcDiscardAssignStepCont, R1, R0, URLRegs.toEnv, RegEnv.lookup, assignOpToBin?,
      beq_self_eq_true, ↓reduceIte]
    refine ⟨rfl, ?_⟩
    apply url_vcCast_str_opt hsc_c
    refine ⟨hsc_c, url_vcBindVal ?_⟩
    rw [hK_20]
    let R2 : URLRegs := { R1 with col := rv_c }
    change vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
      _ { regs := R2.toEnv, stack := [], mem := m_c, os := os0 } (s21 :: s22 :: s23 :: s24 :: tl25)
    -- s21: `ques = strchr(p, '?');`
    apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_21 hK_21
    dsimp only [s21, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
      annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
    unfold vcStmtGen; rw [vcExprDiscard_assign_var_mk]
    have hlu_ques21 : R2.toEnv.lookup "ques" = some (R.ques, strTy) := rfl
    rw [hlu_ques21]; dsimp only [vcDiscardAssignVarCont]
    apply url_strchr_expr hP hgenv hfn_log hfn_pp hinv_c rfl hi0_le (ch := 63) (by decide) (by decide)
      (fun K hk => by
        rw [vcExprR_var_mk, show R2.toEnv.lookup "p" = some (.ptr A.ub (Int64.ofInt (A.uo.toInt + i0)), strTy) from rfl, vcVarCont_some]
        simp only [isScalarPlaceTy, strTy, CTy.unqual, CTy.decay, List.not_mem_nil, not_false_eq_true, true_and]
        exact ⟨(by intro h; cases h), hk⟩)
    intro rv_q m_q hinv_q hres_q
    have hsc_q : ValScalarTyped strTy rv_q := by
      rcases hres_q with rfl | ⟨_, _, _, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨_, _, rfl⟩
    refine ⟨by simp, rfl, ?_⟩
    simp only [vcDiscardAssignStepCont, R2, R1, R0, URLRegs.toEnv, RegEnv.lookup, assignOpToBin?,
      beq_self_eq_true, ↓reduceIte]
    refine ⟨rfl, ?_⟩
    apply url_vcCast_str_opt hsc_q
    refine ⟨hsc_q, url_vcBindVal ?_⟩
    rw [hK_21]
    let R3 : URLRegs := { R2 with ques := rv_q }
    change vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
      _ { regs := R3.toEnv, stack := [], mem := m_q, os := os0 } (s22 :: s23 :: s24 :: tl25)
    -- s22: `slash = strchr(p, '/');`
    apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_22 hK_22
    dsimp only [s22, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
      annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
    unfold vcStmtGen; rw [vcExprDiscard_assign_var_mk]
    have hlu_sl22 : R3.toEnv.lookup "slash" = some (R.slash, strTy) := rfl
    rw [hlu_sl22]; dsimp only [vcDiscardAssignVarCont]
    apply url_strchr_expr hP hgenv hfn_log hfn_pp hinv_q rfl hi0_le (ch := 47) (by decide) (by decide)
      (fun K hk => by
        rw [vcExprR_var_mk, show R3.toEnv.lookup "p" = some (.ptr A.ub (Int64.ofInt (A.uo.toInt + i0)), strTy) from rfl, vcVarCont_some]
        simp only [isScalarPlaceTy, strTy, CTy.unqual, CTy.decay, List.not_mem_nil, not_false_eq_true, true_and]
        exact ⟨(by intro h; cases h), hk⟩)
    intro rv_s m_s hinv_s hres_s
    have hsc_s : ValScalarTyped strTy rv_s := by
      rcases hres_s with rfl | ⟨_, _, _, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨_, _, rfl⟩
    refine ⟨by simp, rfl, ?_⟩
    simp only [vcDiscardAssignStepCont, R3, R2, R1, R0, URLRegs.toEnv, RegEnv.lookup, assignOpToBin?,
      beq_self_eq_true, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    apply url_vcCast_str_opt hsc_s
    refine ⟨hsc_s, url_vcBindVal ?_⟩
    rw [hK_22]
    let R4 : URLRegs := { R3 with slash := rv_s }
    have hq4 : R4.ques = .null ∨ ∃ iq < A.ulen, R4.ques = .ptr A.ub (Int64.ofInt (A.uo.toInt + iq)) := by
      rcases hres_q with rfl | ⟨jq, _, hjq, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨jq, hjq, rfl⟩
    have hs4 : R4.slash = .null ∨ ∃ is_ < A.ulen, R4.slash = .ptr A.ub (Int64.ofInt (A.uo.toInt + is_)) := by
      rcases hres_s with rfl | ⟨js, _, hjs, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨js, hjs, rfl⟩
    change vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
      _ { regs := R4.toEnv, stack := [], mem := m_s, os := os0 } (s23 :: s24 :: tl25)
    -- Factor `s24 :: tl25` (port parsing + `parseURL_app_tail`) for any `p = url + idx_p` (`idx_p ≤ A.ulen`)
    have h_s24_tail : ∀ (m_p : Mem) (idx_p : Nat),
        URLInv prog.tags A m0 os0 m_p → idx_p ≤ A.ulen →
        vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
          { normal := fun s' =>
              ParseURLSpecPost prog.tags m0 os0
                [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                 .ptr A.bpp A.opp, .ptr A.ba A.oa] .undef (s'.exitBlock 6 0).exitFn (s'.exitBlock 6 0).os
            onBreak := fun _ => False
            onContinue := fun _ => False
            onReturn := fun rv m' os' =>
              ParseURLSpecPost prog.tags m0 os0
                [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                 .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
            onGoto := fun _ _ => False }
          { regs := ({ R4 with p := .ptr A.ub (Int64.ofInt (A.uo.toInt + idx_p)) } : URLRegs).toEnv,
            stack := [], mem := m_p, os := os0 } (s24 :: tl25) := by
      intro m_p idx_p hinv_p hidx_p
      let Rp : URLRegs := { R4 with p := .ptr A.ub (Int64.ofInt (A.uo.toInt + idx_p)) }
      apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_24 hK_24
      obtain ⟨blkUp, vbp, hbup, _, hiffp, hrbp⟩ :=
        strlenAt_readVal_i8 (tags := prog.tags) hinv_p.url_str hidx_p (ty := .int .i8) rfl
      let vbp8 : BitVec IntKind.i8.bits := vbp.toBitVec
      have hrd_pp : Sem.readVal prog.tags m_p A.ub (Int64.ofInt (A.uo.toInt + idx_p)) (.int .i8) =
          some (.int .i8 vbp8) := hrbp
      dsimp only [s24, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
        annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
      unfold vcStmtGen; rw [vcExprR_binary_mk, vcExprR_deref_mk, vcExprR_var_mk]
      have hlu_pp24 : Rp.toEnv.lookup "p" = some (.ptr A.ub (Int64.ofInt (A.uo.toInt + idx_p)), strTy) := rfl
      rw [hlu_pp24, vcVarCont_some]
      simp only [isScalarPlaceTy, strTy, CTy.unqual, CTy.decay, List.not_mem_nil, not_false_eq_true, true_and]
      refine ⟨(by intro h; cases h), ?_⟩
      simp only [vcReadDerefPlace, CTy.unqual, CTy.decay]
      refine ⟨rfl, ⟨blkUp, hbup⟩, fun _ h => False.elim (List.not_mem_nil h), ?_⟩
      rw [hrd_pp]; dsimp only
      rw [vcExprR_lit_mk]
      dsimp only [vcBinary, CTy.isPtr, CTy.unqual, isFnCTy, CTy.intKind?, Sem.ofIntCast]
      rw [url_vcIntBinOp_i8_eq_i32]
      dsimp only
      refine ⟨trivial, ?_⟩
      unfold vcBranch vcTruthy; dsimp only
      by_cases hcol : vbp8.toInt = (BitVec.ofInt IntKind.i32.bits 58).toInt
      · simp only [hcol, ↓reduceIte]
        refine ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩
        have hlt_p : idx_p < A.ulen := Classical.byContradiction fun hge => by
          have heq : idx_p = A.ulen := by omega
          have hv0 : vbp = 0 := hiffp.mpr heq
          have hvb0 : vbp8.toInt = 0 := by simp [vbp8, hv0]
          have h58 : (BitVec.ofInt IntKind.i32.bits 58).toInt = 58 := by decide
          rw [hvb0, h58] at hcol; cases hcol
        -- Block inside `if (*p == ':')`: `[p0, p1, p2s, p3]`
        -- p0: `unsigned int p2;`
        unfold vcStmtGen
        apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_p0 hK_p0
        have hsz_u32 : max 1 (sizeofTy prog.tags (.int .u32)) < ptrDiffLimit := by
          rw [sizeofTy_int]; decide
        have hal_u32 : 0 < max 1 (alignofTy prog.tags (.int .u32)) := by
          rw [alignofTy_int]; decide
        have hcd_p2 : ["av"].contains "p2" = false := rfl
        rw [hcd_p2]; simp only [Bool.false_eq_true, ↓reduceIte, vcStmtGen, vcDeclList]
        refine ⟨hsz_u32, hal_u32, rfl, ?_⟩; rw [hK_p0]
        -- p1: `p++;`
        apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_p1 hK_p1
        have hadd1 := url_evalPtrAdd_const (tags := prog.tags) hinv_p.url_str (idx := idx_p) (k := 1)
          (by omega) (el := .int .i8) rfl (by decide)
        iterate 10 vc_unfold
        refine ⟨(by intro h; cases h), (by intro h; cases h), rfl, ?_⟩
        apply url_vcBinary_ptr rfl hadd1
        apply url_vcCast_ptr (el := .int .i8) rfl
        refine ⟨.inr ⟨A.ub, _, rfl⟩, url_vcBindVal ?_⟩
        dsimp only; rw [hK_p1]
        let Rp1 : URLRegs := { R4 with p := .ptr A.ub (Int64.ofInt (A.uo.toInt + ((idx_p + 1 : Nat) : Int))) }
        change vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
          _ { regs := portBlockRegs Rp1 .undef, stack := [], mem := m_p, os := os0 } _
        -- p2s: `p2 = atoi(p);`
        apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_p2s hK_p2s
        unfold vcStmtGen; rw [vcExprDiscard_assign_var_mk]
        have hlu_p2_u : (portBlockRegs Rp1 .undef).lookup "p2" = some (.undef, .int .u32) := rfl
        rw [hlu_p2_u]; dsimp only [vcDiscardAssignVarCont]
        apply url_atoi_expr hP hgenv hfn_log hfn_pp hinv_p hD rfl (idx := idx_p + 1) (by omega)
          (fun K hk => by
            dsimp only [portBlockRegs, Rp1, R4, R3, R2, R1, R0, URLRegs.toEnv, List.cons_append, List.nil_append]
            iterate 4 vc_unfold
            exact hk)
        intro r_at m_at hinv_at
        let p2v : BitVec IntKind.u32.bits := BitVec.ofInt IntKind.u32.bits r_at.toInt
        refine ⟨by simp, rfl, ?_⟩
        simp only [vcDiscardAssignStepCont, portBlockRegs, Rp1, R4, R3, R2, R1, R0, URLRegs.toEnv,
          List.cons_append, List.nil_append, RegEnv.lookup, assignOpToBin?,
          beq_self_eq_true, ↓reduceIte]
        refine ⟨trivial, ?_⟩
        apply url_vcCast_u32_of_i32
        refine ⟨⟨p2v, rfl⟩, url_vcBindVal ?_⟩
        rw [hK_p2s]
        change vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
          _ { regs := portBlockRegs Rp1 (.int .u32 p2v), stack := [], mem := m_at, os := os0 } _
        -- p3: `if (p2 > 65535) { RTMP_Log(...); } else { *port = p2; }`
        rw [vcStmtListGen_singleton_mk]
        unfold vcStmtGen; rw [vcExprR_binary_mk, vcExprR_var_mk]
        have hlu_p2 : (portBlockRegs Rp1 (.int .u32 p2v)).lookup "p2" = some (.int .u32 p2v, .int .u32) := rfl
        rw [hlu_p2, vcVarCont_some]
        simp only [isScalarPlaceTy, CTy.unqual, List.not_mem_nil, not_false_eq_true, true_and]
        refine ⟨(by intro h; cases h), ?_⟩
        rw [vcExprR_lit_mk]
        dsimp only [vcBinary, CTy.decay, CTy.isPtr, CTy.unqual, isFnCTy, CTy.intKind?, Sem.ofIntCast]
        erw [url_vcIntBinOp_u32_gt_i32 p2v 65535 (by decide)]
        dsimp only
        refine ⟨trivial, ?_⟩
        unfold vcBranch vcTruthy; dsimp only
        have hexit_p : ∀ m_fin, URLInv prog.tags A m0 os0 m_fin →
            vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
              { normal := fun s' =>
                  ParseURLSpecPost prog.tags m0 os0
                    [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                     .ptr A.bpp A.opp, .ptr A.ba A.oa] .undef (s'.exitBlock 6 0).exitFn (s'.exitBlock 6 0).os
                onBreak := fun _ => False
                onContinue := fun _ => False
                onReturn := fun rv m' os' =>
                  ParseURLSpecPost prog.tags m0 os0
                    [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                     .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
                onGoto := fun _ _ => False }
              (SymState.exitBlock { regs := portBlockRegs Rp1 (.int .u32 p2v), stack := [], mem := m_fin, os := os0 } 11 0)
              tl25 := by
          intro m_fin hinv_fin
          have hst : SymState.exitBlock { regs := portBlockRegs Rp1 (.int .u32 p2v), stack := [], mem := m_fin, os := os0 } 11 0 =
              { regs := Rp1.toEnv, stack := [], mem := m_fin, os := os0 } := by
            simp [SymState.exitBlock, Mem.freeStack, portBlockRegs, Rp1, R4, R3, R2, R1, R0, URLRegs.toEnv]
          rw [hst]
          exact parseURL_app_tail hP hgenv hfn_log hfn_pp hD hinv_fin hm0_pp hm0_a hR_pp hR_app rfl hq4 hs4
        by_cases hgt : ((65535 : Nat) : Int) < (p2v.toNat : Int)
        · simp only [hgt, decide_true, ↓reduceIte]
          refine ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩
          unfold vcStmtGen; rw [vcStmtListGen_singleton_mk]
          change vcStmtGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
            _ { regs := portBlockRegs Rp1 (.int .u32 p2v), stack := [], mem := m_at, os := os0 } _
          apply url_rtmpLog_0 hP hgenv hfn_log hfn_pp hinv_at hD
            (hP.noGlobal "RTMP_LOGWARNING" (by simp)) hP.enumLogWarning
            (by decide) (by decide) (by decide) rfl rfl
          intro m_pw hinv_pw
          dsimp only
          have hst_in : SymState.exitBlock { regs := portBlockRegs Rp1 (.int .u32 p2v), stack := [], mem := m_pw, os := os0 } 12 0 =
              { regs := portBlockRegs Rp1 (.int .u32 p2v), stack := [], mem := m_pw, os := os0 } := by
            simp [SymState.exitBlock, Mem.freeStack, portBlockRegs, Rp1, R4, R3, R2, R1, R0, URLRegs.toEnv]
          change K_24 (SymState.exitBlock (SymState.exitBlock { regs := portBlockRegs Rp1 (.int .u32 p2v), stack := [], mem := m_pw, os := os0 } 12 0) 11 0)
          rw [hst_in, hK_24]
          exact hexit_p m_pw hinv_pw
        · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun h => False.elim (h rfl), fun _ => ?_⟩
          obtain ⟨m_pt, hw_pt, hinv_pt⟩ := hinv_at.write_port hP.aval hD hm0_port p2v
          obtain ⟨_, _, blkPt, hpPt, hbPt, _, _, _⟩ := hinv_at.portCell
          injection hpPt with h1 h2; subst h1 h2
          unfold vcStmtGen; rw [vcStmtListGen_singleton_mk]
          dsimp only [portBlockRegs, Rp1, R4, R3, R2, R1, R0, URLRegs.toEnv, List.cons_append, List.nil_append]
          iterate 14 vc_unfold
          rw [hR_port]
          have hp2_id : BitVec.ofInt IntKind.u32.bits (p2v.toNat : Int) = p2v := by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]
            have hlt : p2v.toNat < 2 ^ 32 := p2v.isLt
            change ((p2v.toNat : Int) % (2 ^ 32 : Int)).toNat = p2v.toNat; omega
          refine ⟨(by intro h; cases h), ⟨blkPt, hbPt⟩, ⟨_, rfl⟩, ?_⟩
          rw [hp2_id, hw_pt]; dsimp only
          rw [← hR_port, hK_24]
          exact parseURL_app_tail (R := Rp1) hP hgenv hfn_log hfn_pp hD hinv_pt hm0_pp hm0_a hR_pp hR_app rfl hq4 hs4
      · simp only [hcol, ↓reduceIte]
        refine ⟨fun h => False.elim (h rfl), fun _ => ?_⟩
        rw [hK_24]
        change vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
          _ { regs := Rp.toEnv, stack := [], mem := m_p, os := os0 } tl25
        exact parseURL_app_tail hP hgenv hfn_log hfn_pp hD hinv_p hm0_pp hm0_a hR_pp hR_app rfl hq4 hs4
    -- Now step `s23`: `{ ptrdiff_t hostlen; if (slash) ...; if (col && col - p < hostlen) ...; if (hostlen < 256) ...; p += hostlen; }`
    apply url_vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
    let b23 := match s23 with | .block ss => ss | s => [s]
    have hs23_eq : s23 = .block b23 := rfl
    let h0 := match b23 with | s :: _ => s | [] => .nop
    let h1 := match b23.drop 1 with | s :: _ => s | [] => .nop
    let h2 := match b23.drop 2 with | s :: _ => s | [] => .nop
    let h3 := match b23.drop 3 with | s :: _ => s | [] => .nop
    let h4 := match b23.drop 4 with | s :: _ => s | [] => .nop
    have hb23_eq : b23 = [h0, h1, h2, h3, h4] := rfl
    -- Factor `[h3, h4]` for any `hl_n ≤ A.ulen - i0`
    have h_h34 : ∀ (hl_n : Nat), hl_n ≤ A.ulen - i0 →
        vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
          { normal := fun s' =>
              vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
                { normal := fun s'' =>
                    ParseURLSpecPost prog.tags m0 os0
                      [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                       .ptr A.bpp A.opp, .ptr A.ba A.oa] .undef (s''.exitBlock 6 0).exitFn (s''.exitBlock 6 0).os
                  onBreak := fun _ => False
                  onContinue := fun _ => False
                  onReturn := fun rv m' os' =>
                    ParseURLSpecPost prog.tags m0 os0
                      [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                       .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
                  onGoto := fun _ _ => False }
                (s'.exitBlock 11 0) (s24 :: tl25)
            onBreak := fun _ => False
            onContinue := fun _ => False
            onReturn := fun rv m' os' =>
              ParseURLSpecPost prog.tags m0 os0
                [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                 .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
            onGoto := fun _ _ => False }
          { regs := hostBlockRegs R4 (.int .i64 (BitVec.ofInt IntKind.i64.bits hl_n)),
            stack := [], mem := m_s, os := os0 } [h3, h4] := by
      intro hl_n hhl_le
      -- Factor `h4`: `p += hostlen;` → exitBlock → `h_s24_tail`
      have h_h4 : ∀ (m_h : Mem), URLInv prog.tags A m0 os0 m_h →
          vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
            { normal := fun s' =>
                vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
                  { normal := fun s'' =>
                      ParseURLSpecPost prog.tags m0 os0
                        [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                         .ptr A.bpp A.opp, .ptr A.ba A.oa] .undef (s''.exitBlock 6 0).exitFn (s''.exitBlock 6 0).os
                    onBreak := fun _ => False
                    onContinue := fun _ => False
                    onReturn := fun rv m' os' =>
                      ParseURLSpecPost prog.tags m0 os0
                        [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                         .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
                    onGoto := fun _ _ => False }
                  (s'.exitBlock 11 0) (s24 :: tl25)
              onBreak := fun _ => False
              onContinue := fun _ => False
              onReturn := fun rv m' os' =>
                ParseURLSpecPost prog.tags m0 os0
                  [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                   .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
              onGoto := fun _ _ => False }
            { regs := hostBlockRegs R4 (.int .i64 (BitVec.ofInt IntKind.i64.bits hl_n)),
              stack := [], mem := m_h, os := os0 } [h4] := by
        intro m_h hinv_h
        rw [vcStmtListGen_singleton_mk]
        have hadd_hl := url_evalPtrAdd_i64 (tags := prog.tags) hinv_h.url_str (idx := i0) (k := hl_n)
          (by omega) (el := .int .i8) rfl
        dsimp only [h4, b23, s23, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
          annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop,
          hostBlockRegs, R4, R3, R2, R1, R0, URLRegs.toEnv, List.cons_append, List.nil_append]
        iterate 10 vc_unfold
        erw [hadd_hl]; dsimp only
        apply url_vcCast_ptr (el := .int .i8) rfl
        refine ⟨.inr ⟨A.ub, _, rfl⟩, url_vcBindVal ?_⟩
        exact h_s24_tail m_h (i0 + hl_n) hinv_h (by omega)
      -- Step `h3`: `if (hostlen < 256) { host->av_val = p; host->av_len = (int)hostlen; RTMP_Log(...); } else { RTMP_Log(...); }`
      apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_h3 hK_h3
      dsimp only [h3, b23, s23, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
        annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
      unfold vcStmtGen; rw [vcExprR_binary_mk, vcExprR_var_mk]
      have hlu_hl : (hostBlockRegs R4 (.int .i64 (BitVec.ofInt IntKind.i64.bits hl_n))).lookup "hostlen" =
          some (.int .i64 (BitVec.ofInt IntKind.i64.bits hl_n), ptrdiffTTy) := rfl
      rw [hlu_hl, vcVarCont_some]
      simp only [isScalarPlaceTy, ptrdiffTTy, CTy.unqual, List.not_mem_nil, not_false_eq_true, true_and]
      refine ⟨(by intro h; cases h), ?_⟩
      rw [vcExprR_lit_mk]
      dsimp only [vcBinary, CTy.decay, CTy.isPtr, CTy.unqual, isFnCTy, CTy.intKind?, Sem.ofIntCast]
      rw [url_vcIntBinOp_i64_cmp_i32 .lt (.inr rfl)]
      rw [url_int64_toInt_nat hinv_s.url_str (by omega)]
      have h256 : (BitVec.ofInt IntKind.i32.bits 256).toInt = 256 := by decide
      rw [h256]
      dsimp only [Sem.cmpOrd]
      refine ⟨trivial, ?_⟩
      unfold vcBranch vcTruthy; dsimp only
      by_cases hlt256 : (hl_n : Int) < 256
      · simp only [hlt256, decide_true, ↓reduceIte]
        refine ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩
        let hl32 : BitVec IntKind.i32.bits := BitVec.ofInt IntKind.i32.bits hl_n
        obtain ⟨m_h1, m_h2, hwh1, hwh2, hrv_h, hinv_h2⟩ :=
          hinv_s.write_host hP.aval hD hm0_h (.inr ⟨A.ub, Int64.ofInt (A.uo.toInt + i0), rfl⟩) hl32
        obtain ⟨_, _, blkH0, hpH0, hbh0, _, _, _⟩ := hinv_s.hostCell
        injection hpH0 with h1 h2; subst h1 h2
        have hbh1 : ∃ blk, m_h1.blocks A.bh = some blk := by
          unfold Sem.writeVal at hwh1
          simp only [strTy, CTy.isConst, Bool.not_false, guard_true, hbh0, CTy.unqual,
            bind, Option.bind] at hwh1
          split at hwh1
          · cases hwh1
          · exact ⟨_, writeBytes_blocks_eq hbh0 hwh1⟩
        have hfl_val : fieldLayout? prog.tags avalTy "av_val" = some (0, strTy) := hP.aval.valField
        have hfl_len : fieldLayout? prog.tags avalTy "av_len" = some (8, .int .i32) := hP.aval.lenField
        have ho0_h : Int64.ofInt (A.oh.toInt + (0 : Nat)) = A.oh := by
          rw [Int.ofNat_zero, Int.add_zero, int64_ofInt_toInt_self]
        unfold vcStmtGen
        -- `host->av_val = p;`
        apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_hv hK_hv
        dsimp only [hostBlockRegs, R4, R3, R2, R1, R0, URLRegs.toEnv, List.cons_append, List.nil_append]
        iterate 12 vc_unfold
        rw [hR_host]
        simp only [hfl_val, ho0_h, strTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
        refine ⟨(by intro h; cases h), ⟨blkH0, hbh0⟩, ?_⟩
        simp only [CTy.isVoid, CTy.intKind?]
        refine ⟨.inr ⟨A.ub, _, rfl⟩, ?_⟩
        rw [hwh1]; dsimp only; rw [hK_hv]
        -- `host->av_len = (int)hostlen;`
        apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_hl hK_hl
        iterate 12 vc_unfold
        simp only [hfl_len, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
        iterate 8 vc_unfold
        rw [url_int64_toInt_nat hinv_s.url_str (by omega)]
        refine ⟨hbh1, ⟨hl32, rfl⟩, ?_⟩
        rw [hwh2]; dsimp only; rw [hK_hl]
        -- `RTMP_Log(RTMP_LOGDEBUG, "Parsed host    : %.*s", (int)hostlen, host->av_val);`
        rw [vcStmtListGen_singleton_mk]
        have hregs_hl : [("hostlen", Val.int .i64 (BitVec.ofInt IntKind.i64.bits hl_n), ptrdiffTTy),
            ("slash", rv_s, strTy), ("ques", rv_q, strTy), ("col", rv_c, strTy),
            ("end", Val.ptr A.ub (Int64.ofInt (A.uo.toInt + A.ulen)), strTy),
            ("p", Val.ptr A.ub (Int64.ofInt (A.uo.toInt + i0)), strTy),
            ("app", R.app, avalPtrTy), ("playpath", R.playpath, avalPtrTy),
            ("port", R.port, uintPtrTy), ("host", Val.ptr A.bh A.oh, avalPtrTy),
            ("protocol", R.protocol, intPtrTy), ("url", R.url, cstrTy)] =
            hostBlockRegs R4 (.int .i64 (BitVec.ofInt IntKind.i64.bits hl_n)) := by
          simp [hostBlockRegs, R4, R3, R2, R1, R0, URLRegs.toEnv, hR_host]
        rw [hregs_hl]
        apply url_rtmpLog_2_i32_ptr hP hgenv hfn_log hfn_pp hinv_h2 hD
          (hP.noGlobal "RTMP_LOGDEBUG" (by simp)) hP.enumLogDebug
          (by decide) (by decide) (by decide) rfl rfl
          (arg1Val := hl32) (arg2Val := .ptr A.ub (Int64.ofInt (A.uo.toInt + i0))) (arg2Ty := strTy)
          (fun m1 K hinv1 hk1 => by
            dsimp only [hostBlockRegs, R4, R3, R2, R1, R0, URLRegs.toEnv, List.cons_append, List.nil_append]
            iterate 6 vc_unfold
            rw [url_int64_toInt_nat hinv1.url_str (by omega)]
            exact hk1)
          (fun m1 K hinv1 hm1_eq hk2 => by
            obtain ⟨_, _, blkH2, hpH2, hbh2, _, _, _⟩ := hinv_h2.hostCell
            injection hpH2 with h1 h2; subst h1 h2
            have hbh1_m1 : m1.blocks A.bh = some blkH2 :=
              (hm1_eq A.bh (by rw [hbh2]; simp)).trans hbh2
            have hrv_m1 : Sem.readVal prog.tags m1 A.bh A.oh strTy =
                some (.ptr A.ub (Int64.ofInt (A.uo.toInt + i0))) := by
              unfold Sem.readVal Mem.readBytes at hrv_h ⊢
              simpa [hbh1_m1, hbh2] using hrv_h
            dsimp only [hostBlockRegs, R4, R3, R2, R1, R0, URLRegs.toEnv, List.cons_append, List.nil_append]
            iterate 10 vc_unfold
            rw [hR_host]
            simp only [hfl_val, ho0_h, strTy, CTy.unqual, CTy.decay]
            refine ⟨(by intro h; cases h), trivial, ?_⟩
            rw [hrv_m1]; dsimp only
            refine ⟨⟨blkH2, hbh1_m1⟩, ?_⟩
            rw [← hR_host]
            exact hk2)
        intro m_h3 hinv_h3
        dsimp only
        have hst_in : SymState.exitBlock
            { regs := hostBlockRegs R4 (.int .i64 (BitVec.ofInt IntKind.i64.bits hl_n)), stack := [], mem := m_h3, os := os0 } 12 0 =
            { regs := hostBlockRegs R4 (.int .i64 (BitVec.ofInt IntKind.i64.bits hl_n)), stack := [], mem := m_h3, os := os0 } := by
          simp [SymState.exitBlock, Mem.freeStack, hostBlockRegs, R4, R3, R2, R1, R0, URLRegs.toEnv]
        change K_h3 (SymState.exitBlock
          { regs := hostBlockRegs R4 (.int .i64 (BitVec.ofInt IntKind.i64.bits hl_n)), stack := [], mem := m_h3, os := os0 } 12 0)
        rw [hst_in, hK_h3]
        exact h_h4 m_h3 hinv_h3
      · simp only [hlt256, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun h => False.elim (h rfl), fun _ => ?_⟩
        unfold vcStmtGen; rw [vcStmtListGen_singleton_mk]
        apply url_rtmpLog_0 hP hgenv hfn_log hfn_pp hinv_s hD
          (hP.noGlobal "RTMP_LOGWARNING" (by simp)) hP.enumLogWarning
          (by decide) (by decide) (by decide) rfl rfl
        intro m_hw hinv_hw
        dsimp only
        have hst_in : SymState.exitBlock
            { regs := hostBlockRegs R4 (.int .i64 (BitVec.ofInt IntKind.i64.bits hl_n)), stack := [], mem := m_hw, os := os0 } 12 0 =
            { regs := hostBlockRegs R4 (.int .i64 (BitVec.ofInt IntKind.i64.bits hl_n)), stack := [], mem := m_hw, os := os0 } := by
          simp [SymState.exitBlock, Mem.freeStack, hostBlockRegs, R4, R3, R2, R1, R0, URLRegs.toEnv]
        change K_h3 (SymState.exitBlock
          { regs := hostBlockRegs R4 (.int .i64 (BitVec.ofInt IntKind.i64.bits hl_n)), stack := [], mem := m_hw, os := os0 } 12 0)
        rw [hst_in, hK_h3]
        exact h_h4 m_hw hinv_hw
    -- Factor `[h2, h3, h4]` for any `hl_n ≤ A.ulen - i0`: `if (col && col - p < hostlen) hostlen = col - p;`
    have h_h234 : ∀ (hl_n : Nat), hl_n ≤ A.ulen - i0 →
        vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
          { normal := fun s' =>
              vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
                { normal := fun s'' =>
                    ParseURLSpecPost prog.tags m0 os0
                      [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                       .ptr A.bpp A.opp, .ptr A.ba A.oa] .undef (s''.exitBlock 6 0).exitFn (s''.exitBlock 6 0).os
                  onBreak := fun _ => False
                  onContinue := fun _ => False
                  onReturn := fun rv m' os' =>
                    ParseURLSpecPost prog.tags m0 os0
                      [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                       .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
                  onGoto := fun _ _ => False }
                (s'.exitBlock 11 0) (s24 :: tl25)
            onBreak := fun _ => False
            onContinue := fun _ => False
            onReturn := fun rv m' os' =>
              ParseURLSpecPost prog.tags m0 os0
                [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                 .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
            onGoto := fun _ _ => False }
          { regs := hostBlockRegs R4 (.int .i64 (BitVec.ofInt IntKind.i64.bits hl_n)),
            stack := [], mem := m_s, os := os0 } [h2, h3, h4] := by
      intro hl_n hhl_le
      apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_h2 hK_h2
      dsimp only [h2, b23, s23, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
        annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
      unfold vcStmtGen; rw [vcExprR_logAnd_mk, vcExprR_var_mk]
      have hlu_c : (hostBlockRegs R4 (.int .i64 (BitVec.ofInt IntKind.i64.bits hl_n))).lookup "col" =
          some (rv_c, strTy) := rfl
      rw [hlu_c, vcVarCont_some]
      simp only [isScalarPlaceTy, strTy, CTy.unqual, List.not_mem_nil, not_false_eq_true, true_and]
      rcases hres_c with rfl | ⟨ic, hic_ge, hic_lt, rfl⟩
      · refine ⟨(by intro h; cases h), ?_⟩
        unfold vcBranch vcTruthy; dsimp only
        refine ⟨fun h => False.elim h, fun _ => ⟨fun h => False.elim (h rfl), fun _ => ?_⟩⟩
        rw [hK_h2]; exact h_h34 hl_n hhl_le
      · refine ⟨(by intro h; cases h), ?_⟩
        unfold vcBranch vcTruthy; dsimp only
        refine ⟨fun _ => ?_, fun h => False.elim (h trivial)⟩
        rw [vcExprR_binary_mk, vcExprR_binary_mk, vcExprR_var_mk]
        have hlu_c2 : (hostBlockRegs R4 (.int .i64 (BitVec.ofInt IntKind.i64.bits hl_n))).lookup "col" =
            some (.ptr A.ub (Int64.ofInt (A.uo.toInt + ic)), strTy) := rfl
        rw [hlu_c2, vcVarCont_some]
        simp only [isScalarPlaceTy, strTy, CTy.unqual, List.not_mem_nil, not_false_eq_true, true_and]
        refine ⟨(by intro h; cases h), ?_⟩
        rw [vcExprR_var_mk]
        have hlu_p2 : (hostBlockRegs R4 (.int .i64 (BitVec.ofInt IntKind.i64.bits hl_n))).lookup "p" =
            some (.ptr A.ub (Int64.ofInt (A.uo.toInt + i0)), strTy) := rfl
        rw [hlu_p2, vcVarCont_some]
        simp only [isScalarPlaceTy, strTy, CTy.unqual, List.not_mem_nil, not_false_eq_true, true_and]
        refine ⟨(by intro h; cases h), ?_⟩
        have hdiff_cp := url_evalPtrDiff (tags := prog.tags) hinv_s.url_str (Nat.le_of_lt hic_lt) hi0_le
          (el1 := .int .i8) (el2 := .int .i8) rfl
        rw [show (ic : Int) - (i0 : Int) = ((ic - i0 : Nat) : Int) by omega] at hdiff_cp
        apply url_vcBinary_ptr rfl hdiff_cp
        rw [vcExprR_var_mk]
        have hlu_hl2 : (hostBlockRegs R4 (.int .i64 (BitVec.ofInt IntKind.i64.bits hl_n))).lookup "hostlen" =
            some (.int .i64 (BitVec.ofInt IntKind.i64.bits hl_n), ptrdiffTTy) := rfl
        rw [hlu_hl2, vcVarCont_some]
        simp only [isScalarPlaceTy, ptrdiffTTy, CTy.unqual, List.not_mem_nil, not_false_eq_true, true_and]
        refine ⟨(by intro h; cases h), ?_⟩
        dsimp only [vcBinary, CTy.decay, CTy.isPtr, CTy.unqual, isFnCTy, CTy.intKind?]
        rw [url_vcIntBinOp_i64_lt_i64]
        rw [url_int64_toInt_nat hinv_s.url_str (by omega), url_int64_toInt_nat hinv_s.url_str (by omega)]
        dsimp only
        refine ⟨trivial, ?_⟩
        by_cases hlt_c : ((ic - i0 : Nat) : Int) < (hl_n : Int)
        · simp only [hlt_c, decide_true, ↓reduceIte]
          refine ⟨fun _ => ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩,
            fun h => False.elim (h (by decide))⟩
          dsimp only [hostBlockRegs, R4, R3, R2, R1, R0, URLRegs.toEnv, List.cons_append, List.nil_append]
          iterate 10 vc_unfold
          apply url_vcBinary_ptr rfl hdiff_cp
          apply url_vcCast_ptrdiff_i64
          refine ⟨⟨_, rfl⟩, url_vcBindVal ?_⟩
          rw [hK_h2]
          exact h_h34 (ic - i0) (by omega)
        · simp only [hlt_c, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun h => False.elim (h rfl), fun _ => ⟨fun h => False.elim (h rfl), fun _ => ?_⟩⟩
          rw [hK_h2]
          exact h_h34 hl_n hhl_le
    -- Step `h0` (`ptrdiff_t hostlen;`) and `h1` (`if (slash) hostlen = slash - p; else hostlen = end - p;`)
    rw [hs23_eq]; unfold vcStmtGen; rw [hb23_eq]
    have hsz_pd : max 1 (sizeofTy prog.tags ptrdiffTTy) < ptrDiffLimit := by
      rw [show sizeofTy prog.tags ptrdiffTTy = sizeofTy prog.tags (.int .i64) from by
        rw [← sizeofTy_unqual]; rfl, sizeofTy_int]; decide
    have hal_pd : 0 < max 1 (alignofTy prog.tags ptrdiffTTy) := by
      rw [show alignofTy prog.tags ptrdiffTTy = alignofTy prog.tags (.int .i64) from by
        rw [← alignofTy_unqual]; rfl, alignofTy_int]; decide
    have hcd_hl : ["av"].contains "hostlen" = false := rfl
    apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_h0 hK_h0
    dsimp only [h0, b23, s23, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
      annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
    rw [hcd_hl]; simp only [Bool.false_eq_true, ↓reduceIte, vcStmtGen, vcDeclList]
    refine ⟨hsz_pd, hal_pd, rfl, ?_⟩; rw [hK_h0]
    -- `h1`: `if (slash) hostlen = slash - p; else hostlen = end - p;`
    apply url_step1 (fun _ => rfl) (fun _ => rfl); intro K_h1 hK_h1
    change vcStmtGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
      _ { regs := hostBlockRegs R4 .undef, stack := [], mem := m_s, os := os0 } h1
    dsimp only [h1, b23, s23, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
      annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
    unfold vcStmtGen; rw [vcExprR_var_mk]
    have hlu_s : (hostBlockRegs R4 .undef).lookup "slash" = some (rv_s, strTy) := rfl
    rw [hlu_s, vcVarCont_some]
    simp only [isScalarPlaceTy, strTy, CTy.unqual, List.not_mem_nil, not_false_eq_true, true_and]
    rcases hres_s with rfl | ⟨js, hjs_ge, hjs_lt, rfl⟩
    · refine ⟨(by intro h; cases h), ?_⟩
      unfold vcBranch vcTruthy; dsimp only
      refine ⟨fun h => False.elim h, fun _ => ?_⟩
      dsimp only [hostBlockRegs, R4, R3, R2, R1, R0, URLRegs.toEnv, List.cons_append, List.nil_append]
      iterate 10 vc_unfold
      have hdiff_ep := url_evalPtrDiff (tags := prog.tags) hinv_s.url_str (Nat.le_refl _) hi0_le
        (el1 := .int .i8) (el2 := .int .i8) rfl
      rw [show (A.ulen : Int) - (i0 : Int) = ((A.ulen - i0 : Nat) : Int) by omega] at hdiff_ep
      apply url_vcBinary_ptr rfl hdiff_ep
      apply url_vcCast_ptrdiff_i64
      refine ⟨⟨_, rfl⟩, url_vcBindVal ?_⟩
      rw [hK_h1]
      exact h_h234 (A.ulen - i0) (Nat.le_refl _)
    · refine ⟨(by intro h; cases h), ?_⟩
      unfold vcBranch vcTruthy; dsimp only
      refine ⟨fun _ => ?_, fun h => False.elim (h trivial)⟩
      dsimp only [hostBlockRegs, R4, R3, R2, R1, R0, URLRegs.toEnv, List.cons_append, List.nil_append]
      iterate 10 vc_unfold
      have hdiff_sp := url_evalPtrDiff (tags := prog.tags) hinv_s.url_str (Nat.le_of_lt hjs_lt) hi0_le
        (el1 := .int .i8) (el2 := .int .i8) rfl
      rw [show (js : Int) - (i0 : Int) = ((js - i0 : Nat) : Int) by omega] at hdiff_sp
      apply url_vcBinary_ptr rfl hdiff_sp
      apply url_vcCast_ptrdiff_i64
      refine ⟨⟨_, rfl⟩, url_vcBindVal ?_⟩
      rw [hK_h1]
      exact h_h234 (js - i0) (by omega)

/-! ## 7. Phase 1: Entry, Initialization, Protocol Parsing & `goto parsehost;` (`stmts 0..16`) -/

private theorem url_step1_with_goto {prog : Prog} {cfg : PointerConfig} {contracts : ContractEnv}
    {baseEnv : Env} {retTy : CTy} {k : ContPost} {s : SymState} {hd : AnnStmt} {tl : List AnnStmt}
    (htl : tl ≠ [])
    (h : ∀ (K : SymState → Prop) (G : String → SymState → Prop),
      (∀ s1, K s1 ↔ vcStmtListGen true prog cfg contracts baseEnv retTy k s1 tl) →
      vcStmtGen true prog cfg contracts baseEnv retTy { k with normal := K, onGoto := G } s hd) :
    vcStmtListGen true prog cfg contracts baseEnv retTy k s (hd :: tl) := by
  cases tl with
  | nil => exact absurd rfl htl
  | cons t0 ttl =>
    rw [vcStmtListGen_cons_mk]
    exact h _ _ (fun _ => Iff.rfl)

private def protoBlockRegs (R : URLRegs) (lenV : Val) : RegEnv :=
  [("len", lenV, sizeTTy)] ++ R.toEnv

private def ParseURLSpecPre (tags : TypeEnv) (m0 : Mem) (os0 : OSState) (args : List Val) : Prop :=
  ∃ (A : URLAddrs),
    args = [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
            .ptr A.bpp A.opp, .ptr A.ba A.oa] ∧
    GlobalErrno m0 os0 ∧
    URLDisj A os0.errnoBlk ∧
    m0.strlenAt A.ub A.uo = some A.ulen ∧
    TypedCell tags m0 (.ptr A.bp A.op) (.int .i32) ∧
    TypedCell tags m0 (.ptr A.bh A.oh) (.structTy "AVal") ∧
    TypedCell tags m0 (.ptr A.bport A.oport) (.int .u32) ∧
    TypedCell tags m0 (.ptr A.bpp A.opp) (.structTy "AVal") ∧
    TypedCell tags m0 (.ptr A.ba A.oa) (.structTy "AVal")

/-- Discharge one branch of the 7-way protocol check inside Stmt 14:
`if (len == k && strncasecmp(url, lit, k) == 0) *protocol = valExpr; else elseStmt`. -/
private theorem url_proto_branch {prog : Prog} {baseEnv : Env}
    (hP : ParseurlProgFacts prog baseEnv) (hgenv : prog.globalEnv = baseEnv)
    (hfn_log : prog.fns "RTMP_Log" = none)
    (hfn_pp : prog.fns "RTMP_ParsePlaypath" = some parseurlTU_fn_RTMP_ParsePlaypath)
    {A : URLAddrs} {m0 m : Mem} {os0 : OSState} {R : URLRegs} {lenBv : BitVec IntKind.u64.bits}
    (hD : URLDisj A os0.errnoBlk)
    (hinv : URLInv prog.tags A m0 os0 m)
    (hm0_p : m0.blocks A.bp ≠ none)
    (hR_url : R.url = .ptr A.ub A.uo)
    (hR_proto : R.protocol = .ptr A.bp A.op)
    {k : Nat} (hk31 : k < 2 ^ 31) {lit : String}
    (hlit_sz : lit.utf8ByteSize + 1 < ptrDiffLimit)
    (hlit_nonnul : ∀ i < lit.utf8ByteSize, (lit.toUTF8[i]?).getD 0 ≠ 0)
    {valExpr : CExpr} {valBv : BitVec IntKind.i32.bits} {elseStmt : AnnStmt} {kPost : ContPost}
    (hval : ∀ m1 K,
      K (.int .i32 valBv) (.int .i32) { regs := protoBlockRegs R (.int .u64 lenBv), stack := [], mem := m1, os := os0 } [] [] →
      vcExprR prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv
        { regs := protoBlockRegs R (.int .u64 lenBv), stack := [], mem := m1, os := os0 } [] [] valExpr K)
    (hthen : ∀ m', URLInv prog.tags A m0 os0 m' →
      kPost.normal { regs := protoBlockRegs R (.int .u64 lenBv), stack := [], mem := m', os := os0 })
    (helse : ∀ m', URLInv prog.tags A m0 os0 m' →
      vcStmtGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
        kPost { regs := protoBlockRegs R (.int .u64 lenBv), stack := [], mem := m', os := os0 } elseStmt) :
    vcStmtGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
      kPost { regs := protoBlockRegs R (.int .u64 lenBv), stack := [], mem := m, os := os0 }
      (.ifStmt (.logAnd (.binary .eq (.var "len") (.lit k))
          (.binary .eq (.call (.var "strncasecmp") [.var "url", .strLit lit, .lit k]) (.lit 0)))
        (.expr (.assign .eq (.deref (.var "protocol")) valExpr)) (some elseStmt)) := by
  unfold vcStmtGen
  rw [vcExprR_logAnd_mk, vcExprR_binary_mk, vcExprR_var_mk]
  have hlu_len : (protoBlockRegs R (.int .u64 lenBv)).lookup "len" = some (.int .u64 lenBv, sizeTTy) := rfl
  rw [hlu_len, vcVarCont_some]
  simp only [isScalarPlaceTy, sizeTTy, CTy.unqual, List.not_mem_nil, not_false_eq_true, true_and]
  refine ⟨(by intro h; cases h), ?_⟩
  rw [vcExprR_lit_mk]
  dsimp only [vcBinary, CTy.decay, CTy.isPtr, CTy.unqual, isFnCTy, CTy.intKind?, Sem.ofIntCast]
  rw [url_vcIntBinOp_u64_eq_i32 lenBv k hk31]
  dsimp only
  refine ⟨trivial, ?_⟩
  unfold vcBranch vcTruthy; dsimp only
  by_cases hlen : (lenBv.toNat : Int) = (k : Int)
  · simp only [hlen, ↓reduceIte]
    refine ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩
    rw [vcExprR_binary_mk]
    have ho0_u : Int64.ofInt (A.uo.toInt + (0 : Nat)) = A.uo := by
      rw [Int.ofNat_zero, Int.add_zero, int64_ofInt_toInt_self]
    apply url_strncasecmp_expr hP hgenv hfn_log hfn_pp hinv rfl (idx := 0) (Nat.zero_le _) hk31
      hlit_sz hlit_nonnul
      (fun K hk => by
        rw [vcExprR_var_mk, show (protoBlockRegs R (.int .u64 lenBv)).lookup "url" = some (R.url, cstrTy) from rfl,
          vcVarCont_some]
        simp only [isScalarPlaceTy, cstrTy, CTy.unqual, CTy.decay, List.not_mem_nil, not_false_eq_true, true_and]
        rw [hR_url, ← ho0_u]
        exact ⟨(by intro h; cases h), hk⟩)
    intro r m_nc hinv_nc
    rw [vcExprR_lit_mk]
    dsimp only [vcBinary, CTy.isPtr, CTy.unqual, isFnCTy, CTy.intKind?, Sem.ofIntCast]
    erw [url_vcIntBinOp_i32_eq_0 r]
    dsimp only
    refine ⟨trivial, ?_⟩
    by_cases hreq : r.toInt = 0
    · simp only [hreq, ↓reduceIte]
      refine ⟨fun _ => ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩,
        fun h => False.elim (h (by decide))⟩
      obtain ⟨m_pr, hw_pr, hinv_pr⟩ := hinv_nc.write_proto hP.aval hD hm0_p valBv
      obtain ⟨_, _, blkPr, hpPr, hbPr, _, _, _⟩ := hinv_nc.protoCell
      injection hpPr with h1 h2; subst h1 h2
      unfold vcStmtGen
      rw [vcExprDiscard_assign_deref_mk]
      unfold vcExprL; rw [vcExprR_var_mk]
      have hlu_pr : (protoBlockRegs R (.int .u64 lenBv)).lookup "protocol" = some (R.protocol, intPtrTy) := rfl
      rw [hlu_pr, vcVarCont_some]
      simp only [isScalarPlaceTy, intPtrTy, CTy.unqual, CTy.decay, List.not_mem_nil, not_false_eq_true, true_and]
      rw [hR_proto]
      refine ⟨(by intro h; cases h), ?_⟩
      simp only [isAggTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
      apply hval m_nc
      unfold vcAssignPlaceFinish
      simp only [assignOpToBin?]
      refine ⟨⟨blkPr, hbPr⟩, fun _ h => False.elim (List.not_mem_nil h), ?_⟩
      apply url_vcCast_i32
      refine ⟨⟨valBv, rfl⟩, ?_⟩
      rw [hw_pr]; dsimp only
      exact hthen m_pr hinv_pr
    · simp only [hreq, ↓reduceIte]
      refine ⟨fun h => False.elim (h rfl), fun _ => ⟨fun h => False.elim (h rfl), fun _ => ?_⟩⟩
      exact helse m_nc hinv_nc
  · simp only [hlen, ↓reduceIte]
    refine ⟨fun h => False.elim (h rfl), fun _ => ⟨fun h => False.elim (h rfl), fun _ => ?_⟩⟩
    exact helse m hinv

private theorem parseURL_vcFn {prog : Prog} {baseEnv : Env}
    (hP : ParseurlProgFacts prog baseEnv) (hgenv : prog.globalEnv = baseEnv)
    (hfn_log : prog.fns "RTMP_Log" = none)
    (hfn_pp : prog.fns "RTMP_ParsePlaypath" = some parseurlTU_fn_RTMP_ParsePlaypath)
    (hstat_url : prog.fnStatics "RTMP_ParseURL" = []) :
    vcFn prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp) parseurlTU_fn_RTMP_ParseURL
      (annotateCStmt urlAnnCfg parseurlTU_fn_RTMP_ParseURL.body)
      (ParseURLSpecPre prog.tags) (ParseURLSpecPost prog.tags) := by
  intro m0 os0 args _ _ ⟨A, hargs, herr0, hD, hstr0, hproto0, hhost0, hport0, hpp0, happ0⟩
  subst args
  have hm0_p : m0.blocks A.bp ≠ none := by
    obtain ⟨_, _, _, hp, hb, _, _, _⟩ := hproto0; injection hp with h1 _; subst h1; rw [hb]; simp
  have hm0_h : m0.blocks A.bh ≠ none := by
    obtain ⟨_, _, _, hp, hb, _, _, _⟩ := hhost0; injection hp with h1 _; subst h1; rw [hb]; simp
  have hm0_port : m0.blocks A.bport ≠ none := by
    obtain ⟨_, _, _, hp, hb, _, _, _⟩ := hport0; injection hp with h1 _; subst h1; rw [hb]; simp
  have hm0_pp : m0.blocks A.bpp ≠ none := by
    obtain ⟨_, _, _, hp, hb, _, _, _⟩ := hpp0; injection hp with h1 _; subst h1; rw [hb]; simp
  have hm0_a : m0.blocks A.ba ≠ none := by
    obtain ⟨_, _, _, hp, hb, _, _, _⟩ := happ0; injection hp with h1 _; subst h1; rw [hb]; simp
  have hbody_eq : annotateCStmt urlAnnCfg parseurlTU_fn_RTMP_ParseURL.body = .block urlAnnStmts := rfl
  unfold vcStmt
  rw [hbody_eq]
  dsimp only [fnEntryState, fnEntryPost, parseurlTU_fn_RTMP_ParseURL,
    List.length, List.take, List.zip, List.zipWith, List.map, List.reverse, List.reverseAux,
    CTy.isVoid, CTy.unqual]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hstat_url, hgenv]
  simp only [List.nil_append]
  unfold vcStmtGen; dsimp only [List.length]
  -- Split stmts 0..16 + `tl17 := urlAnnStmts.drop 17`
  let s0 := match urlAnnStmts with | s :: _ => s | [] => .nop
  let s1 := match urlAnnStmts.drop 1 with | s :: _ => s | [] => .nop
  let s2 := match urlAnnStmts.drop 2 with | s :: _ => s | [] => .nop
  let s3 := match urlAnnStmts.drop 3 with | s :: _ => s | [] => .nop
  let s4 := match urlAnnStmts.drop 4 with | s :: _ => s | [] => .nop
  let s5 := match urlAnnStmts.drop 5 with | s :: _ => s | [] => .nop
  let s6 := match urlAnnStmts.drop 6 with | s :: _ => s | [] => .nop
  let s7 := match urlAnnStmts.drop 7 with | s :: _ => s | [] => .nop
  let s8 := match urlAnnStmts.drop 8 with | s :: _ => s | [] => .nop
  let s9 := match urlAnnStmts.drop 9 with | s :: _ => s | [] => .nop
  let s10 := match urlAnnStmts.drop 10 with | s :: _ => s | [] => .nop
  let s11 := match urlAnnStmts.drop 11 with | s :: _ => s | [] => .nop
  let s12 := match urlAnnStmts.drop 12 with | s :: _ => s | [] => .nop
  let s13 := match urlAnnStmts.drop 13 with | s :: _ => s | [] => .nop
  let s14 := match urlAnnStmts.drop 14 with | s :: _ => s | [] => .nop
  let s15 := match urlAnnStmts.drop 15 with | s :: _ => s | [] => .nop
  let s16 := match urlAnnStmts.drop 16 with | s :: _ => s | [] => .nop
  let tl17 := urlAnnStmts.drop 17
  have hall : urlAnnStmts = [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16] ++ tl17 := rfl
  rw [hall]; dsimp only [List.cons_append, List.nil_append]
  -- Stmts 0..4: `char * p, * end, * col, * ques, * slash;`
  have hsz_ptr : max 1 (sizeofTy prog.tags strTy) < ptrDiffLimit := by rw [sizeofTy_ptr]; decide
  have hal_ptr : 0 < max 1 (alignofTy prog.tags strTy) := by rw [alignofTy_ptr]; decide
  apply url_step1_with_goto (by simp); intro K_0 _ hK_0
  dsimp only [s0, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    parseurlTU_fn_RTMP_ParseURL, List.drop]
  rw [show ["av"].contains "p" = false from rfl]; simp only [Bool.false_eq_true, ↓reduceIte, vcStmtGen, vcDeclList]
  refine ⟨hsz_ptr, hal_ptr, rfl, ?_⟩; rw [hK_0]
  apply url_step1_with_goto (by simp); intro K_1 _ hK_1
  dsimp only [s1, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    parseurlTU_fn_RTMP_ParseURL, List.drop]
  rw [show ["av"].contains "end" = false from rfl]; simp only [Bool.false_eq_true, ↓reduceIte, vcStmtGen, vcDeclList]
  refine ⟨hsz_ptr, hal_ptr, rfl, ?_⟩; rw [hK_1]
  apply url_step1_with_goto (by simp); intro K_2 _ hK_2
  dsimp only [s2, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    parseurlTU_fn_RTMP_ParseURL, List.drop]
  rw [show ["av"].contains "col" = false from rfl]; simp only [Bool.false_eq_true, ↓reduceIte, vcStmtGen, vcDeclList]
  refine ⟨hsz_ptr, hal_ptr, rfl, ?_⟩; rw [hK_2]
  apply url_step1_with_goto (by simp); intro K_3 _ hK_3
  dsimp only [s3, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    parseurlTU_fn_RTMP_ParseURL, List.drop]
  rw [show ["av"].contains "ques" = false from rfl]; simp only [Bool.false_eq_true, ↓reduceIte, vcStmtGen, vcDeclList]
  refine ⟨hsz_ptr, hal_ptr, rfl, ?_⟩; rw [hK_3]
  apply url_step1_with_goto (by simp); intro K_4 _ hK_4
  dsimp only [s4, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    parseurlTU_fn_RTMP_ParseURL, List.drop]
  rw [show ["av"].contains "slash" = false from rfl]; simp only [Bool.false_eq_true, ↓reduceIte, vcStmtGen, vcDeclList]
  refine ⟨hsz_ptr, hal_ptr, rfl, ?_⟩; rw [hK_4]
  let R0 : URLRegs :=
    { url := .ptr A.ub A.uo, protocol := .ptr A.bp A.op, host := .ptr A.bh A.oh,
      port := .ptr A.bport A.oport, playpath := .ptr A.bpp A.opp, app := .ptr A.ba A.oa,
      p := .undef, end_ := .undef, col := .undef, ques := .undef, slash := .undef }
  change vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
    _ { regs := R0.toEnv, stack := [], mem := m0, os := os0 } (s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: s12 :: s13 :: s14 :: s15 :: s16 :: tl17)
  -- Stmt 5: `RTMP_Log(RTMP_LOGDEBUG, "Parsing...");` (pre-init: preserves all non-errno blocks + new blocks global)
  apply url_step1_with_goto (by simp); intro K_5 _ hK_5
  dsimp only [s5, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    parseurlTU_fn_RTMP_ParseURL, List.drop]
  have hlog_ng := hP.noGlobal "RTMP_Log" (by simp)
  have hlog_ne := hP.noEnum "RTMP_Log" (by simp)
  have hproto_log := hP.proto_RTMP_Log
  have hreg_log : R0.toEnv.lookup "RTMP_Log" = none := rfl
  have hreg_dbg : R0.toEnv.lookup "RTMP_LOGDEBUG" = none := rfl
  iterate 8 vc_unfold
  simp only [hreg_log, vcVarCont_none, hlog_ng, hlog_ne, hproto_log,
    parseurlModSpecs, rtmpLogSpec, CallSpec.of_rel, Option.map_some, List.map, CTy.unqual, cstrTy]
  refine ⟨trivial, trivial, trivial, trivial, ?_⟩
  iterate 6 vc_unfold
  simp only [hreg_dbg, vcVarCont_none, hP.noGlobal "RTMP_LOGDEBUG" (by simp), hP.enumLogDebug]
  iterate 4 vc_unfold
  have hfmt5_sz : ("Parsing...").utf8ByteSize + 1 < ptrDiffLimit := by decide
  refine ⟨hfmt5_sz, fun bid5 hle5 base5 => ?_⟩
  let m_lit5 := allocAt m0 bid5 hle5 (("Parsing...").utf8ByteSize + 1) 1 .ro .global base5
    (fun i => .byte ((("Parsing...").toUTF8[i]?).getD 0)) hfmt5_sz (by decide) (Nat.mod_one _)
  have hlit5_ne : ∀ x, m0.blocks x ≠ none → m_lit5.blocks x = m0.blocks x := fun x hx => by
    cases hmx : m0.blocks x with
    | none => exact absurd hmx hx
    | some blk =>
      exact (allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _
        (Nat.ne_of_lt (Nat.lt_of_lt_of_le (C99.Proof.lt_nextBlock_of_some hmx) hle5))).trans hmx
  have herr_lit5 : GlobalErrno m_lit5 os0 := by
    obtain ⟨eb, hbe, hpe, hke, hse⟩ := herr0
    exact ⟨eb, (hlit5_ne _ (by rw [hbe]; simp)).trans hbe, hpe, hke, hse⟩
  have hfmt5 : Libc.printfFmtOk m_lit5 bid5 0 :=
    (allocAt_strLit_props hfmt5_sz (by decide)).2.2 (by decide)
  iterate 4 vc_unfold
  rw [url_coerce_rtmpLog m_lit5 _ bid5 []]; dsimp only [List.map]
  refine ⟨⟨herr_lit5.toValidErrno, _, bid5, 0, [], rfl, hfmt5⟩, fun rv5 m_log os5 hpost5 => ?_⟩
  obtain ⟨_, hos5, _, hmem5⟩ := hpost5
  subst os5
  have h5_props : m_lit5.nextBlock ≤ m_log.nextBlock ∧
      (∀ x, x ≠ os0.errnoBlk → m_log.blocks x = m_lit5.blocks x) ∧
      GlobalErrno m_log os0 := by
    rcases hmem5 with ⟨hle_u, hblks_u⟩ | ⟨_, hle_e, hne_e, herr_e⟩
    · obtain ⟨eb, hbe, hpe, hke, hse⟩ := herr_lit5
      exact ⟨hle_u, fun x _ => hblks_u x, ⟨eb, (hblks_u os0.errnoBlk).trans hbe, hpe, hke, hse⟩⟩
    · obtain ⟨eb, hbe, hpe, hke, hse⟩ := herr_lit5
      obtain ⟨eb', _, hme', hwa⟩ := herr_e eb hbe
      exact ⟨hle_e, hne_e, ⟨eb', hme', hwa.1.2.2.1 ▸ hpe, hwa.1.2.2.2.1 ▸ hke, hwa.1.1 ▸ hse⟩⟩
  obtain ⟨hnext5_le, hblks5, herr_log⟩ := h5_props
  have hm_log_ne : ∀ x, x ≠ os0.errnoBlk → m0.blocks x ≠ none → m_log.blocks x = m0.blocks x := fun x hne h0 =>
    (hblks5 x hne).trans (hlit5_ne x h0)
  have hm_log_new : ∀ x blk, m0.blocks x = none → m_log.blocks x = some blk → blk.kind = .global := by
    intro x blk h0 hx
    have hne_err : x ≠ os0.errnoBlk := by
      intro heq; subst x; obtain ⟨eb, hbe, _⟩ := herr0; rw [h0] at hbe; cases hbe
    rw [hblks5 x hne_err] at hx
    by_cases hxb : x = bid5
    · subst x; rw [allocAt_blocks_eq] at hx; cases hx; rfl
    · rw [allocAt_blocks_ne _ _ _ _ _ _ _ _ _ _ _ _ hxb, h0] at hx; cases hx
  have hnext_log : m0.nextBlock ≤ m_log.nextBlock :=
    Nat.le_trans (by rw [allocAt_nextBlock]; exact Nat.le_trans hle5 (Nat.le_succ _)) hnext5_le
  have hstr_log : m_log.strlenAt A.ub A.uo = some A.ulen := by
    obtain ⟨_, hbu0, _, _, _⟩ := strlenAt_spec hstr0
    rw [strlenAt_of_blocks_eq (hm_log_ne A.ub hD.u_ne_err (by rw [hbu0]; simp))]; exact hstr0
  have hproto_log_cell : TypedCell prog.tags m_log (.ptr A.bp A.op) (.int .i32) := by
    obtain ⟨b, o, blk, hp, hb, hpm, hin, hal⟩ := hproto0; injection hp with h1 h2; subst b o
    exact ⟨A.bp, A.op, blk, rfl, (hm_log_ne A.bp hD.p_ne_err (by rw [hb]; simp)).trans hb, hpm, hin, hal⟩
  have hhost_log_cell : TypedCell prog.tags m_log (.ptr A.bh A.oh) (.structTy "AVal") := by
    obtain ⟨b, o, blk, hp, hb, hpm, hin, hal⟩ := hhost0; injection hp with h1 h2; subst b o
    exact ⟨A.bh, A.oh, blk, rfl, (hm_log_ne A.bh hD.h_ne_err (by rw [hb]; simp)).trans hb, hpm, hin, hal⟩
  have hport_log_cell : TypedCell prog.tags m_log (.ptr A.bport A.oport) (.int .u32) := by
    obtain ⟨b, o, blk, hp, hb, hpm, hin, hal⟩ := hport0; injection hp with h1 h2; subst b o
    exact ⟨A.bport, A.oport, blk, rfl, (hm_log_ne A.bport hD.port_ne_err (by rw [hb]; simp)).trans hb, hpm, hin, hal⟩
  have hpp_log_cell : TypedCell prog.tags m_log (.ptr A.bpp A.opp) (.structTy "AVal") := by
    obtain ⟨b, o, blk, hp, hb, hpm, hin, hal⟩ := hpp0; injection hp with h1 h2; subst b o
    exact ⟨A.bpp, A.opp, blk, rfl, (hm_log_ne A.bpp hD.pp_ne_err (by rw [hb]; simp)).trans hb, hpm, hin, hal⟩
  have happ_log_cell : TypedCell prog.tags m_log (.ptr A.ba A.oa) (.structTy "AVal") := by
    obtain ⟨b, o, blk, hp, hb, hpm, hin, hal⟩ := happ0; injection hp with h1 h2; subst b o
    exact ⟨A.ba, A.oa, blk, rfl, (hm_log_ne A.ba hD.a_ne_err (by rw [hb]; simp)).trans hb, hpm, hin, hal⟩
  rw [hK_5]
  -- Pre-compute the 6 initial writes (Stmts 6..11) to establish `URLInv`!
  obtain ⟨bs6, m6, hbs6, hwb6, hwv6, hrv6, hproto6⟩ := writeCell_int32 (.inl rfl) hproto_log_cell 0
  obtain ⟨hnext6, hne6, _, _, _, _, _, _, _, _⟩ := writeBytes_spec hwb6
  have hport6_in := typedCell_of_writeBytes hport_log_cell hwb6
  obtain ⟨bs7, m7, hbs7, hwb7, hwv7, _, hport7⟩ := writeCell_int32 (.inr rfl) hport6_in 0
  obtain ⟨hnext7, hne7, _, _, _, _, _, _, _, _⟩ := writeBytes_spec hwb7
  have hpp7_in := typedCell_of_writeBytes (typedCell_of_writeBytes hpp_log_cell hwb6) hwb7
  obtain ⟨bs8, m8, hbs8, hwb8, hwv8, hpp_l8, _, hpp8⟩ := writeAVal_len hP.aval hpp7_in 0
  obtain ⟨hnext8, hne8, _, _, _, _, _, _, _, _⟩ := writeBytes_spec hwb8
  obtain ⟨bs9, m9, hbs9, hwb9, hwv9, hpp_v9, hpp_l9_eq, hpp9⟩ := writeAVal_val hP.aval hpp8 (.inl rfl)
  obtain ⟨hnext9, hne9, _, _, _, _, _, _, _, _⟩ := writeBytes_spec hwb9
  have hpp_l9 : readField? prog.tags m9 (.ptr A.bpp A.opp) "AVal" "av_len" = some (.int .i32 0) :=
    hpp_l9_eq.trans hpp_l8
  have happ9_in := typedCell_of_writeBytes (typedCell_of_writeBytes (typedCell_of_writeBytes
    (typedCell_of_writeBytes happ_log_cell hwb6) hwb7) hwb8) hwb9
  obtain ⟨bs10, m10, hbs10, hwb10, hwv10, _, _, happ10⟩ := writeAVal_len hP.aval happ9_in 0
  obtain ⟨hnext10, hne10, _, _, _, _, _, _, _, _⟩ := writeBytes_spec hwb10
  obtain ⟨bs11, m11, hbs11, hwb11, hwv11, _, _, happ11⟩ := writeAVal_val hP.aval happ10 (.inl rfl)
  obtain ⟨hnext11, hne11, _, _, _, _, _, _, _, _⟩ := writeBytes_spec hwb11
  -- Disjointness helpers for the 6 writes
  obtain ⟨_, _, blkPP, hpPP, hbPP8, _, hinPP, _⟩ := hpp7_in; injection hpPP with h1 h2; subst h1 h2
  rw [hP.aval.size] at hinPP
  have h0pp : 0 ≤ A.opp.toInt := (inBounds_iff.mp hinPP).1
  have hbdpp : A.opp.toInt.toNat + 16 ≤ blkPP.size := (inBounds_iff.mp hinPP).2
  have hlim_pp0 : A.opp.toInt.toNat + 0 < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blkPP.sizeLt
  have hlim_pp8 : A.opp.toInt.toNat + 8 < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blkPP.sizeLt
  have ho0_pp : Int64.ofInt (A.opp.toInt + (0 : Nat)) = A.opp := by
    rw [Int.ofNat_zero, Int.add_zero, int64_ofInt_toInt_self]
  obtain ⟨_, _, blkA, hpA, hbA10, _, hinA, _⟩ := happ9_in; injection hpA with h1 h2; subst h1 h2
  rw [hP.aval.size] at hinA
  have h0a : 0 ≤ A.oa.toInt := (inBounds_iff.mp hinA).1
  have hbda : A.oa.toInt.toNat + 16 ≤ blkA.size := (inBounds_iff.mp hinA).2
  have hlim_a0 : A.oa.toInt.toNat + 0 < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blkA.sizeLt
  have hlim_a8 : A.oa.toInt.toNat + 8 < ptrDiffLimit := Nat.lt_of_lt_of_le (by omega) blkA.sizeLt
  have ho0_a : Int64.ofInt (A.oa.toInt + (0 : Nat)) = A.oa := by
    rw [Int.ofNat_zero, Int.add_zero, int64_ofInt_toInt_self]
  have hdis8 : ∀ {p2 n2}, DisjointRange (.ptr A.bpp A.opp) 16 p2 n2 →
      DisjointRange (.ptr A.bpp (Int64.ofInt (A.opp.toInt + (8 : Nat)))) bs8.length p2 n2 := fun hd => by
    rw [hbs8]; exact disjointRange_sub_left hd h0pp (k := 8) (m_len := 4) (by omega) hlim_pp8
  have hdis9 : ∀ {p2 n2}, DisjointRange (.ptr A.bpp A.opp) 16 p2 n2 →
      DisjointRange (.ptr A.bpp A.opp) bs9.length p2 n2 := fun hd => by
    rw [hbs9, ← ho0_pp]; exact disjointRange_sub_left hd h0pp (k := 0) (m_len := 8) (by omega) hlim_pp0
  have hdis10 : ∀ {p2 n2}, DisjointRange (.ptr A.ba A.oa) 16 p2 n2 →
      DisjointRange (.ptr A.ba (Int64.ofInt (A.oa.toInt + (8 : Nat)))) bs10.length p2 n2 := fun hd => by
    rw [hbs10]; exact disjointRange_sub_left hd h0a (k := 8) (m_len := 4) (by omega) hlim_a8
  have hdis11 : ∀ {p2 n2}, DisjointRange (.ptr A.ba A.oa) 16 p2 n2 →
      DisjointRange (.ptr A.ba A.oa) bs11.length p2 n2 := fun hd => by
    rw [hbs11, ← ho0_a]; exact disjointRange_sub_left hd h0a (k := 0) (m_len := 8) (by omega) hlim_a0
  -- Build `hinv11 : URLInv prog.tags A m0 os0 m11`
  have hinv11 : URLInv prog.tags A m0 os0 m11 := by
    have hvp7 : Sem.readVal prog.tags m7 A.bp A.op (.int .i32) = some (.int .i32 0) := by
      rw [readVal_preserve_writeBytes_disjoint_int hwb7 (by rw [hbs7]; exact disjointRange_symm hD.p_port)]; exact hrv6
    have hvp8 : Sem.readVal prog.tags m8 A.bp A.op (.int .i32) = some (.int .i32 0) := by
      rw [readVal_preserve_writeBytes_disjoint_int hwb8 (hdis8 (disjointRange_symm hD.p_pp))]; exact hvp7
    have hvp9 : Sem.readVal prog.tags m9 A.bp A.op (.int .i32) = some (.int .i32 0) := by
      rw [readVal_preserve_writeBytes_disjoint_int hwb9 (hdis9 (disjointRange_symm hD.p_pp))]; exact hvp8
    have hvp10 : Sem.readVal prog.tags m10 A.bp A.op (.int .i32) = some (.int .i32 0) := by
      rw [readVal_preserve_writeBytes_disjoint_int hwb10 (hdis10 (disjointRange_symm hD.p_a))]; exact hvp9
    have hvp11 : Sem.readVal prog.tags m11 A.bp A.op (.int .i32) = some (.int .i32 0) := by
      rw [readVal_preserve_writeBytes_disjoint_int hwb11 (hdis11 (disjointRange_symm hD.p_a))]; exact hvp10
    obtain ⟨hpp_v10, hpp_l10⟩ := readField_aval_preserve_writeBytes hP.aval hpp9 hwb10 (hdis10 (disjointRange_symm hD.pp_a))
    have hpp10 := typedCell_of_writeBytes hpp9 hwb10
    obtain ⟨hpp_v11, hpp_l11⟩ := readField_aval_preserve_writeBytes hP.aval hpp10 hwb11 (hdis11 (disjointRange_symm hD.pp_a))
    obtain ⟨eb, hbe, hpe, hke, hse⟩ := herr_log
    exact
      { next_le := by rw [hnext11, hnext10, hnext9, hnext8, hnext7, hnext6]; exact hnext_log
        validErrno := ⟨eb, (hne11 _ hD.a_ne_err.symm).trans ((hne10 _ hD.a_ne_err.symm).trans
          ((hne9 _ hD.pp_ne_err.symm).trans ((hne8 _ hD.pp_ne_err.symm).trans
          ((hne7 _ hD.port_ne_err.symm).trans ((hne6 _ hD.p_ne_err.symm).trans hbe))))), hpe, hke, hse⟩
        old_eq := fun x hx h0 => by
          have hxp : x ≠ A.bp := fun e => hx (by simp [e])
          have hxpt : x ≠ A.bport := fun e => hx (by simp [e])
          have hxpp : x ≠ A.bpp := fun e => hx (by simp [e])
          have hxa : x ≠ A.ba := fun e => hx (by simp [e])
          have hxerr : x ≠ os0.errnoBlk := fun e => hx (by simp [e])
          exact (hne11 x hxa).trans ((hne10 x hxa).trans ((hne9 x hxpp).trans
            ((hne8 x hxpp).trans ((hne7 x hxpt).trans ((hne6 x hxp).trans (hm_log_ne x hxerr h0))))))
        new_global := fun x blk h0 hx => by
          have hxp : x ≠ A.bp := fun e => hm0_p (e ▸ h0)
          have hxpt : x ≠ A.bport := fun e => hm0_port (e ▸ h0)
          have hxpp : x ≠ A.bpp := fun e => hm0_pp (e ▸ h0)
          have hxa : x ≠ A.ba := fun e => hm0_a (e ▸ h0)
          rw [hne11 x hxa, hne10 x hxa, hne9 x hxpp, hne8 x hxpp, hne7 x hxpt, hne6 x hxp] at hx
          exact hm_log_new x blk h0 hx
        url_str :=
          strlenAt_preserve_writeBytes_disjoint
            (strlenAt_preserve_writeBytes_disjoint
              (strlenAt_preserve_writeBytes_disjoint
                (strlenAt_preserve_writeBytes_disjoint
                  (strlenAt_preserve_writeBytes_disjoint
                    (strlenAt_preserve_writeBytes_disjoint hstr_log hwb6 (by rw [hbs6]; exact hD.p_u))
                    hwb7 (by rw [hbs7]; exact hD.port_u))
                  hwb8 (hdis8 hD.pp_u))
                hwb9 (hdis9 hD.pp_u))
              hwb10 (hdis10 hD.a_u))
            hwb11 (hdis11 hD.a_u)
        protoCell := typedCell_of_writeBytes (typedCell_of_writeBytes (typedCell_of_writeBytes
          (typedCell_of_writeBytes (typedCell_of_writeBytes hproto6 hwb7) hwb8) hwb9) hwb10) hwb11
        protoInit := ⟨0, hvp11⟩
        hostCell := typedCell_of_writeBytes (typedCell_of_writeBytes (typedCell_of_writeBytes
          (typedCell_of_writeBytes (typedCell_of_writeBytes (typedCell_of_writeBytes hhost_log_cell hwb6)
            hwb7) hwb8) hwb9) hwb10) hwb11
        portCell := typedCell_of_writeBytes (typedCell_of_writeBytes (typedCell_of_writeBytes
          (typedCell_of_writeBytes hport7 hwb8) hwb9) hwb10) hwb11
        ppCell := typedCell_of_writeBytes hpp10 hwb11
        appCell := happ11
        pp_val := hpp_v11.trans (hpp_v10.trans hpp_v9)
        pp_len := hpp_l11.trans (hpp_l10.trans hpp_l9) }
  -- Now step Stmts 6..11 in VCGen!
  have hfl_val : fieldLayout? prog.tags avalTy "av_val" = some (0, strTy) := hP.aval.valField
  have hfl_len : fieldLayout? prog.tags avalTy "av_len" = some (8, .int .i32) := hP.aval.lenField
  -- Stmt 6: `*protocol = 0;`
  apply url_step1_with_goto (by simp); intro K_6 _ hK_6
  obtain ⟨_, _, blkP6, hpP6, hbP6, _, _, _⟩ := hproto_log_cell; injection hpP6 with h1 h2; subst h1 h2
  dsimp only [s6, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    parseurlTU_fn_RTMP_ParseURL, List.drop, R0, URLRegs.toEnv]
  iterate 12 vc_unfold
  refine ⟨⟨blkP6, hbP6⟩, ⟨0, rfl⟩, ?_⟩
  rw [hwv6]; dsimp only; rw [hK_6]
  -- Stmt 7: `*port = 0;`
  apply url_step1_with_goto (by simp); intro K_7 _ hK_7
  obtain ⟨_, _, blkPt7, hpPt7, hbPt7, _, _, _⟩ := hport6_in; injection hpPt7 with h1 h2; subst h1 h2
  dsimp only [s7, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    parseurlTU_fn_RTMP_ParseURL, List.drop]
  iterate 12 vc_unfold
  refine ⟨⟨blkPt7, hbPt7⟩, ⟨0, rfl⟩, ?_⟩
  rw [hwv7]; dsimp only; rw [hK_7]
  -- Stmt 8: `playpath->av_len = 0;`
  apply url_step1_with_goto (by simp); intro K_8 _ hK_8
  dsimp only [s8, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    parseurlTU_fn_RTMP_ParseURL, List.drop]
  iterate 12 vc_unfold
  simp only [hfl_len, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  iterate 6 vc_unfold
  refine ⟨⟨blkPP, hbPP8⟩, ⟨0, rfl⟩, ?_⟩
  erw [hwv8]; dsimp only; rw [hK_8]
  -- Stmt 9: `playpath->av_val = ((void *)0);`
  apply url_step1_with_goto (by simp); intro K_9 _ hK_9
  obtain ⟨_, _, blkPP9, hpPP9, hbPP9, _, _, _⟩ := hpp8; injection hpPP9 with h1 h2; subst h1 h2
  dsimp only [s9, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    parseurlTU_fn_RTMP_ParseURL, List.drop]
  iterate 12 vc_unfold
  simp only [hfl_val, ho0_pp, strTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  iterate 6 vc_unfold
  refine ⟨⟨blkPP9, hbPP9⟩, .inl rfl, ?_⟩
  rw [hwv9]; dsimp only; rw [hK_9]
  -- Stmt 10: `app->av_len = 0;`
  apply url_step1_with_goto (by simp); intro K_10 _ hK_10
  dsimp only [s10, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    parseurlTU_fn_RTMP_ParseURL, List.drop]
  iterate 12 vc_unfold
  simp only [hfl_len, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  iterate 6 vc_unfold
  refine ⟨⟨blkA, hbA10⟩, ⟨0, rfl⟩, ?_⟩
  erw [hwv10]; dsimp only; rw [hK_10]
  -- Stmt 11: `app->av_val = ((void *)0);`
  apply url_step1_with_goto (by simp); intro K_11 _ hK_11
  obtain ⟨_, _, blkA11, hpA11, hbA11, _, _, _⟩ := happ10; injection hpA11 with h1 h2; subst h1 h2
  dsimp only [s11, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    parseurlTU_fn_RTMP_ParseURL, List.drop]
  iterate 12 vc_unfold
  simp only [hfl_val, ho0_a, strTy, CTy.unqual, Bool.false_eq_true, ↓reduceIte]
  iterate 6 vc_unfold
  refine ⟨⟨blkA11, hbA11⟩, .inl rfl, ?_⟩
  rw [hwv11]; dsimp only; rw [hK_11]
  -- Stmt 12: `p = strstr(url, "://");`
  change vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
    _ { regs := R0.toEnv, stack := [], mem := m11, os := os0 } (s12 :: s13 :: s14 :: s15 :: s16 :: tl17)
  apply url_step1_with_goto (by simp); intro K_12 _ hK_12
  dsimp only [s12, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    parseurlTU_fn_RTMP_ParseURL, List.drop]
  unfold vcStmtGen; rw [vcExprDiscard_assign_var_mk]
  have hlu_p12 : R0.toEnv.lookup "p" = some (.undef, strTy) := rfl
  rw [hlu_p12]; dsimp only [vcDiscardAssignVarCont]
  have ho0_u : Int64.ofInt (A.uo.toInt + (0 : Nat)) = A.uo := by
    rw [Int.ofNat_zero, Int.add_zero, int64_ofInt_toInt_self]
  apply url_strstr_expr hP hgenv hfn_log hfn_pp hinv11 rfl (idx := 0) (Nat.zero_le _) (lit := "://")
    (by decide) (by decide)
    (fun K hk => by
      rw [vcExprR_var_mk, show R0.toEnv.lookup "url" = some (.ptr A.ub A.uo, cstrTy) from rfl, vcVarCont_some]
      simp only [isScalarPlaceTy, cstrTy, CTy.unqual, CTy.decay, List.not_mem_nil, not_false_eq_true, true_and]
      rw [← ho0_u]
      exact ⟨(by intro h; cases h), hk⟩)
  intro rv_p m12 hinv12 hres_p
  have hsc_p : ValScalarTyped strTy rv_p := by
    rcases hres_p with rfl | ⟨_, _, _, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨_, _, rfl⟩
  refine ⟨by simp, rfl, ?_⟩
  simp only [vcDiscardAssignStepCont, R0, URLRegs.toEnv, RegEnv.lookup, assignOpToBin?,
    beq_self_eq_true, ↓reduceIte]
  refine ⟨rfl, ?_⟩
  apply url_vcCast_str_opt hsc_p
  refine ⟨hsc_p, url_vcBindVal ?_⟩
  rw [hK_12]
  let Rp : URLRegs := { R0 with p := rv_p }
  change vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
    _ { regs := Rp.toEnv, stack := [], mem := m12, os := os0 } (s13 :: s14 :: s15 :: s16 :: tl17)
  -- Stmt 13: `if (!p) { RTMP_Log(RTMP_LOGERROR, "RTMP URL: No :// in url!"); return 0; }`
  apply url_step1_with_goto (by simp); intro K_13 _ hK_13
  dsimp only [s13, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
    parseurlTU_fn_RTMP_ParseURL, List.drop]
  unfold vcStmtGen; rw [vcExprR_unary_mk, vcExprR_var_mk]
  have hlu_p13 : Rp.toEnv.lookup "p" = some (rv_p, strTy) := rfl
  rw [hlu_p13, vcVarCont_some]
  simp only [isScalarPlaceTy, strTy, CTy.unqual, List.not_mem_nil, not_false_eq_true, true_and]
  rcases hres_p with rfl | ⟨i_sep, _, hi_sep_raw, rfl⟩
  · -- `p == NULL` → log error and `return 0;`
    refine ⟨(by intro h; cases h), ?_⟩
    simp only [vcUnary, Sem.evalUnary, vcBranch, vcTruthy]
    refine ⟨fun _ => ?_, fun h => False.elim (h (by decide))⟩
    unfold vcStmtGen
    apply url_vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
    apply url_rtmpLog_0 hP hgenv hfn_log hfn_pp hinv12 hD
      (hP.noGlobal "RTMP_LOGERROR" (by simp)) hP.enumLogError
      (by decide) (by decide) (by decide) rfl rfl
    intro m_e hinv_e
    iterate 8 vc_unfold
    exact hinv_e.to_early_post 0 (.inl rfl)
  · -- `p = url + i_sep` with `i_sep + 3 ≤ A.ulen`
    have hi_sep : i_sep + 3 ≤ A.ulen := by
      have hsz3 : ("://").utf8ByteSize = 3 := by decide
      omega
    refine ⟨(by intro h; cases h), ?_⟩
    simp only [vcUnary, Sem.evalUnary, vcBranch, vcTruthy]
    refine ⟨fun h => False.elim (h rfl), fun _ => ?_⟩
    rw [hK_13]
    -- Stmts 14, 15, 16 + `tl17`: split with `vcStmtListGen_cons_mk` (preserving `onGoto "parsehost"`!)
    rw [vcStmtListGen_cons_mk]
    -- Normal continuation after Stmt 14: Stmt 15 (`RTMP_Log(..., *protocol)`) → Stmt 16 (`parsehost:`) → `parseURL_parsehost_tail`
    have h_normal_15 : ∀ m_pr, URLInv prog.tags A m0 os0 m_pr →
        vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
          { normal := fun s' =>
              ParseURLSpecPost prog.tags m0 os0
                [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                 .ptr A.bpp A.opp, .ptr A.ba A.oa] .undef (s'.exitBlock 6 0).exitFn (s'.exitBlock 6 0).os
            onBreak := fun _ => False
            onContinue := fun _ => False
            onReturn := fun rv m' os' =>
              ParseURLSpecPost prog.tags m0 os0
                [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                 .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
            onGoto := fun _ _ => False }
          { regs := Rp.toEnv, stack := [], mem := m_pr, os := os0 } (s15 :: s16 :: tl17) := by
      intro m_pr hinv_pr
      apply url_step1_with_goto (by simp); intro K_15 _ hK_15
      obtain ⟨vp, hvp⟩ := hinv_pr.protoInit
      obtain ⟨_, _, blkPr, hpPr, hbPr, _, _, _⟩ := hinv_pr.protoCell
      injection hpPr with h1 h2; subst h1 h2
      dsimp only [s15, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
        parseurlTU_fn_RTMP_ParseURL, List.drop]
      apply url_rtmpLog_1_i32 hP hgenv hfn_log hfn_pp hinv_pr hD
        (hP.noGlobal "RTMP_LOGDEBUG" (by simp)) hP.enumLogDebug
        (by decide) (by decide) (by decide) rfl rfl (argVal := vp)
        (fun m1 K _ hm1_eq hk1 => by
          have hbPr1 : m1.blocks A.bp = some blkPr := (hm1_eq A.bp (by rw [hbPr]; simp)).trans hbPr
          have hvp1 : Sem.readVal prog.tags m1 A.bp A.op (.int .i32) = some (.int .i32 vp) := by
            unfold Sem.readVal Mem.readBytes at hvp ⊢
            simpa [hbPr1, hbPr] using hvp
          rw [vcExprR_deref_mk, vcExprR_var_mk,
            show Rp.toEnv.lookup "protocol" = some (.ptr A.bp A.op, intPtrTy) from rfl, vcVarCont_some]
          simp only [isScalarPlaceTy, intPtrTy, CTy.unqual, CTy.decay, List.not_mem_nil, not_false_eq_true, true_and]
          refine ⟨(by intro h; cases h), ?_⟩
          simp only [vcReadDerefPlace, CTy.unqual, CTy.decay]
          refine ⟨rfl, ⟨blkPr, hbPr1⟩, fun _ h => False.elim (List.not_mem_nil h), ?_⟩
          rw [hvp1]; dsimp only; exact hk1)
      intro m_15 hinv_15
      dsimp only; rw [hK_15]
      -- Stmt 16: `parsehost:` (`AnnStmt.labelStmt "parsehost" .nop`) → `parseURL_parsehost_tail`
      have htl17_ne : tl17 ≠ [] := fun h => by
        have heq : tl17 = (match tl17 with | s :: _ => s | [] => .nop) :: tl17.drop 1 := rfl
        rw [heq] at h; cases h
      apply url_step1_with_goto htl17_ne; intro K_16 _ hK_16
      dsimp only [s16, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux, annotateCStmtListAux,
        parseurlTU_fn_RTMP_ParseURL, List.drop]
      unfold vcStmtGen; unfold vcStmtGen; dsimp only; rw [hK_16]
      exact parseURL_parsehost_tail hP hgenv hfn_log hfn_pp hD hinv_15 hm0_h hm0_port hm0_pp hm0_a
        rfl rfl rfl rfl rfl hi_sep
    -- `onGoto "parsehost"` continuation: lands straight into `parseURL_parsehost_tail`!
    have hfind_ph : AnnStmt.findGotoAnnList "parsehost" (s15 :: s16 :: tl17) = some (.nop, [.stmts tl17]) := rfl
    -- Step Stmt 14: `{ size_t len = (size_t)(p - url); if/else ... else { RTMP_Log(...); goto parsehost; } }`
    let b14 := match s14 with | .block ss => ss | s => [s]
    have hs14_eq : s14 = .block b14 := rfl
    let p_decl := match b14 with | s :: _ => s | [] => .nop
    let p_if := match b14.drop 1 with | s :: _ => s | [] => .nop
    have hb14_eq : b14 = [p_decl, p_if] := rfl
    rw [hs14_eq]; unfold vcStmtGen; rw [hb14_eq]; dsimp only
    -- `p_decl`: `size_t len = (size_t)(p - url);`
    rw [vcStmtListGen_cons_mk]
    dsimp only [p_decl, b14, s14, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
      annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
    rw [show ["av"].contains "len" = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, vcStmtGen, vcDeclList]
    have hsz_sz : max 1 (sizeofTy prog.tags sizeTTy) < ptrDiffLimit := by
      rw [show sizeofTy prog.tags sizeTTy = sizeofTy prog.tags (.int .u64) from by
        rw [← sizeofTy_unqual]; rfl, sizeofTy_int]; decide
    have hal_sz : 0 < max 1 (alignofTy prog.tags sizeTTy) := by
      rw [show alignofTy prog.tags sizeTTy = alignofTy prog.tags (.int .u64) from by
        rw [← alignofTy_unqual]; rfl, alignofTy_int]; decide
    have hdiff_pu := url_evalPtrDiff (tags := prog.tags) hinv12.url_str (i1 := i_sep) (by omega)
      (i2 := 0) (Nat.zero_le _) (el1 := .int .i8) (el2 := .const_ (.int .i8)) rfl
    rw [ho0_u, show (i_sep : Int) - ((0 : Nat) : Int) = (i_sep : Int) by omega] at hdiff_pu
    rw [vcExprR_cast_mk, vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_var_mk]
    have hlu_p14 : Rp.toEnv.lookup "p" = some (.ptr A.ub (Int64.ofInt (A.uo.toInt + i_sep)), strTy) := rfl
    rw [hlu_p14, vcVarCont_some]
    simp only [isScalarPlaceTy, strTy, CTy.unqual, CTy.decay, List.not_mem_nil, not_false_eq_true, true_and]
    refine ⟨(by intro h; cases h), ?_⟩
    rw [vcExprR_var_mk]
    have hlu_u14 : Rp.toEnv.lookup "url" = some (.ptr A.ub A.uo, cstrTy) := rfl
    rw [hlu_u14, vcVarCont_some]
    simp only [isScalarPlaceTy, cstrTy, CTy.unqual, CTy.decay, List.not_mem_nil, not_false_eq_true, true_and]
    refine ⟨(by intro h; cases h), ?_⟩
    apply url_vcBinary_ptr rfl hdiff_pu
    have hki_sep : (BitVec.ofInt IntKind.i64.bits i_sep).toInt = i_sep :=
      url_int64_toInt_nat hinv12.url_str (by omega)
    let lenBv : BitVec IntKind.u64.bits := BitVec.ofInt IntKind.u64.bits i_sep
    have hbv_u64 : BitVec.ofInt IntKind.u64.bits (lenBv.toNat : Int) = lenBv := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]
      have hlt : lenBv.toNat < 2 ^ 64 := lenBv.isLt
      change ((lenBv.toNat : Int) % (2 ^ 64 : Int)).toNat = lenBv.toNat; omega
    unfold vcCast vcPureCast? valIntNum Sem.ofIntCast
    simp only [CTy.stripConst, CTy.isVoid, CTy.unqual, CTy.intKind?, IntKind.signed,
      Bool.false_eq_true, ↓reduceIte, hki_sep]
    rw [show BitVec.ofInt IntKind.u64.bits (BitVec.ofInt IntKind.u64.bits i_sep).toNat = lenBv from hbv_u64]
    refine ⟨hsz_sz, hal_sz, rfl, ⟨lenBv, rfl⟩, url_vcBindVal ?_⟩
    rw [vcStmtListGen_singleton_mk]
    have h_then_14 : ∀ m', URLInv prog.tags A m0 os0 m' →
        vcStmtListGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
          { normal := fun s' =>
              ParseURLSpecPost prog.tags m0 os0
                [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                 .ptr A.bpp A.opp, .ptr A.ba A.oa] .undef (s'.exitBlock 6 0).exitFn (s'.exitBlock 6 0).os
            onBreak := fun _ => False
            onContinue := fun _ => False
            onReturn := fun rv m' os' =>
              ParseURLSpecPost prog.tags m0 os0
                [.ptr A.ub A.uo, .ptr A.bp A.op, .ptr A.bh A.oh, .ptr A.bport A.oport,
                 .ptr A.bpp A.opp, .ptr A.ba A.oa] rv m' os'
            onGoto := fun _ _ => False }
          (SymState.exitBlock { regs := protoBlockRegs Rp (.int .u64 lenBv), stack := [], mem := m', os := os0 } 11 0)
          (s15 :: s16 :: tl17) := by
      intro m' hinv'
      have hst : SymState.exitBlock { regs := protoBlockRegs Rp (.int .u64 lenBv), stack := [], mem := m', os := os0 } 11 0 =
          { regs := Rp.toEnv, stack := [], mem := m', os := os0 } := by
        simp [SymState.exitBlock, Mem.freeStack, protoBlockRegs, Rp, R0, URLRegs.toEnv]
      rw [hst]; exact h_normal_15 m' hinv'
    dsimp only [p_if, b14, s14, urlAnnStmts, urlAnnCfg, annotateCStmt, annotateCStmtAux,
      annotateCStmtListAux, parseurlTU_fn_RTMP_ParseURL, List.drop]
    -- 1. `rtmp` (len == 4, *protocol = 0)
    apply url_proto_branch hP hgenv hfn_log hfn_pp hD hinv12 hm0_p rfl rfl (k := 4) (by decide)
      (lit := "rtmp") (by decide) (by decide) (valBv := 0)
      (fun _ _ hk => by rw [vcExprR_lit_mk]; exact hk) (fun m' h => h_then_14 m' h)
    intro m_1 hinv_1
    -- 2. `rtmpt` (len == 5, *protocol = 1)
    apply url_proto_branch hP hgenv hfn_log hfn_pp hD hinv_1 hm0_p rfl rfl (k := 5) (by decide)
      (lit := "rtmpt") (by decide) (by decide) (valBv := 1)
      (fun _ _ hk => by rw [vcExprR_lit_mk]; exact hk) (fun m' h => h_then_14 m' h)
    intro m_2 hinv_2
    -- 3. `rtmps` (len == 5, *protocol = 4)
    apply url_proto_branch hP hgenv hfn_log hfn_pp hD hinv_2 hm0_p rfl rfl (k := 5) (by decide)
      (lit := "rtmps") (by decide) (by decide) (valBv := 4)
      (fun _ _ hk => by rw [vcExprR_lit_mk]; exact hk) (fun m' h => h_then_14 m' h)
    intro m_3 hinv_3
    -- 4. `rtmpe` (len == 5, *protocol = 2)
    apply url_proto_branch hP hgenv hfn_log hfn_pp hD hinv_3 hm0_p rfl rfl (k := 5) (by decide)
      (lit := "rtmpe") (by decide) (by decide) (valBv := 2)
      (fun _ _ hk => by rw [vcExprR_lit_mk]; exact hk) (fun m' h => h_then_14 m' h)
    intro m_4 hinv_4
    -- 5. `rtmfp` (len == 5, *protocol = 8)
    apply url_proto_branch hP hgenv hfn_log hfn_pp hD hinv_4 hm0_p rfl rfl (k := 5) (by decide)
      (lit := "rtmfp") (by decide) (by decide) (valBv := 8)
      (fun _ _ hk => by rw [vcExprR_lit_mk]; exact hk) (fun m' h => h_then_14 m' h)
    intro m_5 hinv_5
    -- 6. `rtmpte` (len == 6, *protocol = (1 | 2))
    apply url_proto_branch hP hgenv hfn_log hfn_pp hD hinv_5 hm0_p rfl rfl (k := 6) (by decide)
      (lit := "rtmpte") (by decide) (by decide) (valBv := 3)
      (fun _ _ hk => by
        rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
        exact ⟨trivial, hk⟩) (fun m' h => h_then_14 m' h)
    intro m_6 hinv_6
    -- 7. `rtmpts` (len == 6, *protocol = (1 | 4))
    apply url_proto_branch hP hgenv hfn_log hfn_pp hD hinv_6 hm0_p rfl rfl (k := 6) (by decide)
      (lit := "rtmpts") (by decide) (by decide) (valBv := 5)
      (fun _ _ hk => by
        rw [vcExprR_paren_mk, vcExprR_binary_mk, vcExprR_lit_mk, vcExprR_lit_mk]
        exact ⟨trivial, hk⟩) (fun m' h => h_then_14 m' h)
    intro m_7 hinv_7
    -- 8. `else { RTMP_Log(RTMP_LOGWARNING, "Unknown protocol!\x0a"); goto parsehost; }`
    unfold vcStmtGen
    apply url_vcStmtListGen_split1 (fun _ => rfl) (fun _ => rfl)
    apply url_rtmpLog_0 hP hgenv hfn_log hfn_pp hinv_7 hD
      (hP.noGlobal "RTMP_LOGWARNING" (by simp)) hP.enumLogWarning
      (by decide) (by decide) (by decide) rfl rfl
    intro m_unk hinv_unk
    dsimp only
    rw [vcStmtListGen_singleton_mk]; unfold vcStmtGen
    dsimp only
    have hst_goto : (SymState.exitBlock
        (SymState.exitBlock { regs := protoBlockRegs Rp (.int .u64 lenBv), stack := [], mem := m_unk, os := os0 } 12 0)
        11 0) = { regs := Rp.toEnv, stack := [], mem := m_unk, os := os0 } := by
      simp [SymState.exitBlock, Mem.freeStack, protoBlockRegs, Rp, R0, URLRegs.toEnv]
    change match AnnStmt.findGotoAnnList "parsehost" (s15 :: s16 :: tl17) with
      | some (tgt, fs) =>
        vcStmtGen true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
          (vcFramesCont true prog strict (parseurlModSpecs hP hgenv hfn_log hfn_pp).toContracts baseEnv (.int .i32)
            _ (SymState.exitBlock
              (SymState.exitBlock { regs := protoBlockRegs Rp (.int .u64 lenBv), stack := [], mem := m_unk, os := os0 } 12 0)
              11 0) fs)
          (SymState.exitBlock
            (SymState.exitBlock { regs := protoBlockRegs Rp (.int .u64 lenBv), stack := [], mem := m_unk, os := os0 } 12 0)
            11 0) tgt
      | none => AnnStmt.annHasLabelList "parsehost" (s15 :: s16 :: tl17) = false ∧ False
    rw [hst_goto]
    split
    · rename_i tgt fs hgt
      rw [hfind_ph] at hgt
      injection hgt with hpair
      injection hpair with ht hf
      subst tgt fs
      unfold vcStmtGen
      rw [vcFramesCont.eq_def]
      have htl17_ne_empty : tl17.isEmpty = false := rfl
      simp only [htl17_ne_empty, Bool.false_eq_true, ↓reduceIte]
      rw [vcFramesCont.eq_def]
      exact parseURL_parsehost_tail hP hgenv hfn_log hfn_pp hD hinv_unk hm0_h hm0_port hm0_pp hm0_a
        rfl rfl rfl rfl rfl hi_sep
    · rename_i hgt
      rw [hfind_ph] at hgt; cases hgt

/-! ## 8. Final Theorem: `ParseURLSafety` -/

theorem parseURL_safety : ParseURLSafety := by
  refine ⟨parseurl_init_exists, ?_⟩
  intro gb sb str eb prog env m0 os0 hinit
  dsimp only
  intro m os args herr hlen htyped hpre
  have hi : ParseurlModInit prog env := unpack_parseurl_init hinit
  have hP : ParseurlProgFacts prog env := urlModProgFacts hi
  have hgenv : prog.globalEnv = env := hi.genv
  have hfn_log : prog.fns "RTMP_Log" = none := by rw [hi.fns]; cbv
  have hfn_pp : prog.fns "RTMP_ParsePlaypath" = some parseurlTU_fn_RTMP_ParsePlaypath := by
    rw [hi.fns]; cbv
  have hfn_url : prog.fns "RTMP_ParseURL" = some parseurlTU_fn_RTMP_ParseURL := by
    rw [hi.fns]; cbv
  have hsig_url : prog.fnProtos "RTMP_ParseURL" = some (parseurlTU_fn_RTMP_ParseURL.retTy,
      parseurlTU_fn_RTMP_ParseURL.params.map (·.ty), false) := by
    rw [hi.protos]; cbv
  have hstat_url : prog.fnStatics "RTMP_ParseURL" = [] := hi.statics "RTMP_ParseURL"
  -- Unpack `args` (6 arguments) and `ParseURLPre`
  obtain ⟨u, pr, h, po, pp, a, rfl⟩ : ∃ u pr h po pp a, args = [u, pr, h, po, pp, a] := by
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | _⟩⟩⟩⟩⟩⟩ <;>
      first | exact ⟨a0, a1, a2, a3, a4, a5, rfl⟩ | cases hlen
  obtain ⟨ub, uo, ulen, rfl, hstr, hdis_u, hcells, hpw⟩ := hpre
  have hcell_p := hcells (pr, .int .i32) (by simp)
  have hcell_h := hcells (h, .structTy "AVal") (by simp)
  have hcell_po := hcells (po, .int .u32) (by simp)
  have hcell_pp := hcells (pp, .structTy "AVal") (by simp)
  have hcell_a := hcells (a, .structTy "AVal") (by simp)
  obtain ⟨bp, op, _, rfl, _, _, _, _⟩ := hcell_p.1
  obtain ⟨bh, oh, _, rfl, _, _, _, _⟩ := hcell_h.1
  obtain ⟨bport, oport, _, rfl, _, _, _, _⟩ := hcell_po.1
  obtain ⟨bpp, opp, _, rfl, _, _, _, _⟩ := hcell_pp.1
  obtain ⟨ba, oa, _, rfl, _, _, _, _⟩ := hcell_a.1
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hpw
  have hsz_i32 : sizeofTy prog.tags (.int .i32) = 4 := by rw [sizeofTy_int]; rfl
  have hsz_u32 : sizeofTy prog.tags (.int .u32) = 4 := by rw [sizeofTy_int]; rfl
  have hsz_av : sizeofTy prog.tags (.structTy "AVal") = 16 := hP.aval.size
  let A : URLAddrs :=
    { ub := ub, uo := uo, ulen := ulen, bp := bp, op := op, bh := bh, oh := oh,
      bport := bport, oport := oport, bpp := bpp, opp := opp, ba := ba, oa := oa }
  have hD : URLDisj A os.errnoBlk :=
    { u_ne_err := fun e => hdis_u ub rfl e
      p_ne_err := fun e => hcell_p.2.1 bp rfl e
      h_ne_err := fun e => hcell_h.2.1 bh rfl e
      port_ne_err := fun e => hcell_po.2.1 bport rfl e
      pp_ne_err := fun e => hcell_pp.2.1 bpp rfl e
      a_ne_err := fun e => hcell_a.2.1 ba rfl e
      p_u := by rw [← hsz_i32]; exact hcell_p.2.2
      h_u := by rw [← hsz_av]; exact hcell_h.2.2
      port_u := by rw [← hsz_u32]; exact hcell_po.2.2
      pp_u := by rw [← hsz_av]; exact hcell_pp.2.2
      a_u := by rw [← hsz_av]; exact hcell_a.2.2
      p_h := by rw [← hsz_i32, ← hsz_av]; exact hpw.1.1
      p_port := by have h := hpw.1.2.1; rwa [hsz_i32, hsz_u32] at h
      p_pp := by rw [← hsz_i32, ← hsz_av]; exact hpw.1.2.2.1
      p_a := by rw [← hsz_i32, ← hsz_av]; exact hpw.1.2.2.2
      h_port := by rw [← hsz_av, ← hsz_u32]; exact hpw.2.1.1
      h_pp := by rw [← hsz_av]; exact hpw.2.1.2.1
      h_a := by rw [← hsz_av]; exact hpw.2.1.2.2
      port_pp := by rw [← hsz_u32, ← hsz_av]; exact hpw.2.2.1.1
      port_a := by rw [← hsz_u32, ← hsz_av]; exact hpw.2.2.1.2
      pp_a := by rw [← hsz_av]; exact hpw.2.2.2.1 }
  have hpre_spec : ParseURLSpecPre prog.tags m os
      [.ptr ub uo, .ptr bp op, .ptr bh oh, .ptr bport oport, .ptr bpp opp, .ptr ba oa] :=
    ⟨A, rfl, herr, hD, hstr, hcell_p.1, hcell_h.1, hcell_po.1, hcell_pp.1, hcell_a.1⟩
  obtain ⟨s, hs⟩ : ∃ s, callState prog env m os "RTMP_ParseURL"
      [.ptr ub uo, .ptr bp op, .ptr bh oh, .ptr bport oport, .ptr bpp opp, .ptr ba oa] = some s := by
    unfold callState; rw [hsig_url]; exact ⟨_, rfl⟩
  have hstyped : ∀ pv ∈ parseurlTU_fn_RTMP_ParseURL.params.zip
      [.ptr ub uo, .ptr bp op, .ptr bh oh, .ptr bport oport, .ptr bpp opp, .ptr ba oa],
      ValScalarTyped pv.1.ty pv.2 := by
    intro pv hpv
    simp [parseurlTU_fn_RTMP_ParseURL] at hpv
    rcases hpv with rfl | rfl | rfl | rfl | rfl | rfl <;> exact .inr ⟨_, _, rfl⟩
  have wp := WPTerm.callState_of_vcFn (fn := parseurlTU_fn_RTMP_ParseURL)
    hfn_url hsig_url rfl (erase_annotateCStmt _ _)
    (by intro p hp; simp [parseurlTU_fn_RTMP_ParseURL] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    (Or.inr ⟨rfl, fun _ _ _ _ _ _ h => h.2.1⟩)
    (fun m1 os1 args1 rv m2 m3 os' _ hblks ⟨hos, hrv, u1, pr1, h1, po1, pp1, a1, rv32, hargs1, hrv32, ⟨hret, hpp_p⟩, hfr, herr'⟩ => by
      refine ⟨hos, hrv, u1, pr1, h1, po1, pp1, a1, rv32, hargs1, hrv32, ⟨hret, ?_⟩, hfr.of_blocks_eq hblks, ?_⟩
      · obtain ⟨⟨v, l, hrv_f, hrl_f, hcases⟩, hunique⟩ := hpp_p
        refine ⟨⟨v, l, (url_readField_of_blocks_eq (fun b _ _ => hblks b)).trans hrv_f,
          (url_readField_of_blocks_eq (fun b _ _ => hblks b)).trans hrl_f, ?_⟩, ?_⟩
        · rcases hcases with hnull | ⟨b, blk, hp1, hm0b, hm1b, hk, hp, h0l, hlt, hstr', hrad⟩
          · exact .inl hnull
          · exact .inr ⟨b, blk, hp1, hm0b, (hblks b).trans hm1b, hk, hp, h0l, hlt,
              by rw [strlenAt_of_blocks_eq (hblks b)]; exact hstr',
              by
                obtain ⟨b', o', blk', hpeq, hb', hrb⟩ := hrad
                exact ⟨b', o', blk', hpeq, (hblks b').trans hb', hrb⟩⟩
        · intro b blk h0 h2 hk
          rw [hblks b] at h2
          exact (url_readField_of_blocks_eq (fun b _ _ => hblks b)).trans (hunique b blk h0 h2 hk)
      · obtain ⟨eb, hbe, hpe, hke, hse⟩ := herr'
        exact ⟨eb, (hblks os1.errnoBlk).trans hbe, hpe, hke, hse⟩)
    (parseURL_vcFn hP hgenv hfn_log hfn_pp hstat_url) rfl hstyped hpre_spec hs
  refine ⟨s, hs, wp.safe, wp.terminatesSafely, fun rv m' os' hr => ?_⟩
  obtain ⟨_, hrv, u1, pr1, h1, po1, pp1, a1, rv32, hargs1, hrv32, hpost, hfr, herr'⟩ := wp.post hr
  injection hargs1 with hu h1_; injection h1_ with hpr h2_; injection h2_ with hh h3_
  injection h3_ with hpo h4_; injection h4_ with hpp h5_; injection h5_ with ha _
  subst hu hpr hh hpo hpp ha hrv32
  exact ⟨hrv, hpost, hfr, herr'⟩

end Rtmpdump.Proof
