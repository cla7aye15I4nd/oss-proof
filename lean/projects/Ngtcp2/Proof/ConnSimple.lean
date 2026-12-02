import Ngtcp2.Proof.ConnBase

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-!
# `ngtcp2_conn.c` Simple Getters & 1-Arg Forwarding Wrappers (`Ngtcp2.Proof.ConnSimple`)

1. Exports all `ngtcp2_conn` field-layout and `structPath?` lemmas (shared by `ConnDag` & `ConnSet`).
2. Proves arbitrary-depth member-chain `WP` rules (`WP.eval_memberChain_lval`, `WP.eval_arrowPath_lval`,
   `WP.eval_arrowPath_rval`).
3. Proves 4 generic body templates (`connAddrPath_body`, `connReadPath_body`, `connFlagMaskNe0_body`,
   `connStateEqEnum_body`) + generic 1-arg forwarder runner `run_connFwd1`.
4. Discharges **38 of 59** `ngtcp2_conn.c` public APIs (20 base getters + 18 forwarding wrappers).
-/

namespace Ngtcp2.Proof

open Machine C99 C99.Sem C99.Spec C99.Proof C99.Logic SepLogic.PCM SepLogic.PCM.ApiTemplate
open Ngtcp2 Ngtcp2.Spec Ngtcp2.Proof.LoopFreeTerm Ngtcp2.Proof.PCM Ngtcp2.Proof.Leaf

/-! ## 1. Shared Field-Layout & `structPath?` Lemmas for `ngtcp2_conn` -/

theorem fieldLayout?_conn {fld : String}
    (hlk : match (collectTagEnv Conn.sourceTU.items).lookup "ngtcp2_conn" with
      | some (.structDef flds _) => flds.lookup fld = some (connFieldTy fld)
      | _ => False)
    (hnb : (connFieldTy fld).bitWidth? = none) :
    ∃ foff, fieldLayout? baseProg.tags (.structTy "ngtcp2_conn") fld = some (foff, connFieldTy fld) :=
  fieldLayout?_of_tu_keys (xs := pre18) (x := Conn.sourceTU) (rest := []) (st := "ngtcp2_conn")
    rfl preTgKeys18_eq (by decide) hlk hnb

def cstatFieldTy (fld : String) : CTy :=
  match (collectTagEnv Conn.sourceTU.items).lookup "ngtcp2_conn_stat" with
  | some (.structDef flds _) => (flds.lookup fld).getD .void
  | _ => .void

theorem fieldLayout?_cstat {fld : String}
    (hlk : match (collectTagEnv Conn.sourceTU.items).lookup "ngtcp2_conn_stat" with
      | some (.structDef flds _) => flds.lookup fld = some (cstatFieldTy fld)
      | _ => False)
    (hnb : (cstatFieldTy fld).bitWidth? = none) :
    ∃ foff, fieldLayout? baseProg.tags (.structTy "ngtcp2_conn_stat") fld = some (foff, cstatFieldTy fld) :=
  fieldLayout?_of_tu_keys (xs := pre18) (x := Conn.sourceTU) (rest := []) (st := "ngtcp2_conn_stat")
    rfl preTgKeys18_eq (by decide) hlk hnb

theorem fieldLayout?_pktns {fld : String}
    (hlk : match (collectTagEnv Conn.sourceTU.items).lookup "ngtcp2_pktns" with
      | some (.structDef flds _) => flds.lookup fld = some (pktnsFieldTy fld)
      | _ => False)
    (hnb : (pktnsFieldTy fld).bitWidth? = none) :
    ∃ foff, fieldLayout? baseProg.tags (.structTy "ngtcp2_pktns") fld = some (foff, pktnsFieldTy fld) :=
  fieldLayout?_of_tu_keys (xs := pre18) (x := Conn.sourceTU) (rest := []) (st := "ngtcp2_pktns")
    rfl preTgKeys18_eq (by decide) hlk hnb

def settingsFieldTy (fld : String) : CTy :=
  match (collectTagEnv Conn.sourceTU.items).lookup "ngtcp2_settings" with
  | some (.structDef flds _) => (flds.lookup fld).getD .void
  | _ => .void

theorem fieldLayout?_settings {fld : String}
    (hlk : match (collectTagEnv Conn.sourceTU.items).lookup "ngtcp2_settings" with
      | some (.structDef flds _) => flds.lookup fld = some (settingsFieldTy fld)
      | _ => False)
    (hnb : (settingsFieldTy fld).bitWidth? = none) :
    ∃ foff, fieldLayout? baseProg.tags (.structTy "ngtcp2_settings") fld = some (foff, settingsFieldTy fld) :=
  fieldLayout?_of_tu_keys (xs := pre18) (x := Conn.sourceTU) (rest := []) (st := "ngtcp2_settings")
    rfl preTgKeys18_eq (by decide) hlk hnb

def dcidFieldTy (fld : String) : CTy :=
  match (collectTagEnv Cid.sourceTU.items).lookup "ngtcp2_dcid" with
  | some (.structDef flds _) => (flds.lookup fld).getD .void
  | _ => .void

theorem fieldLayout?_dcid {fld : String}
    (hlk : match (collectTagEnv Cid.sourceTU.items).lookup "ngtcp2_dcid" with
      | some (.structDef flds _) => flds.lookup fld = some (dcidFieldTy fld)
      | _ => False)
    (hnb : (dcidFieldTy fld).bitWidth? = none) :
    ∃ foff, fieldLayout? baseProg.tags (.structTy "ngtcp2_dcid") fld = some (foff, dcidFieldTy fld) :=
  fieldLayout?_of_tu_keys (xs := pre9) (x := Cid.sourceTU) (rest := [Pq.sourceTU, Pv.sourceTU, Pmtud.sourceTU,
      Ringbuf.sourceTU, Map.sourceTU, Ksl.sourceTU, Log.sourceTU, Opl.sourceTU, Conn.sourceTU])
    (st := "ngtcp2_dcid") rfl preTgKeys9_eq (by decide) hlk hnb

def psFieldTy (fld : String) : CTy :=
  match (collectTagEnv Pkt.sourceTU.items).lookup "ngtcp2_path_storage" with
  | some (.structDef flds _) => (flds.lookup fld).getD .void
  | _ => .void

theorem fieldLayout?_ps {fld : String}
    (hlk : match (collectTagEnv Pkt.sourceTU.items).lookup "ngtcp2_path_storage" with
      | some (.structDef flds _) => flds.lookup fld = some (psFieldTy fld)
      | _ => False)
    (hnb : (psFieldTy fld).bitWidth? = none) :
    ∃ foff, fieldLayout? baseProg.tags (.structTy "ngtcp2_path_storage") fld = some (foff, psFieldTy fld) :=
  fieldLayout?_of_tu_keys (xs := pre5) (x := Pkt.sourceTU) (rest := [Range.sourceTU, Buf.sourceTU, Addr.sourceTU,
      Cid.sourceTU, Pq.sourceTU, Pv.sourceTU, Pmtud.sourceTU, Ringbuf.sourceTU, Map.sourceTU, Ksl.sourceTU,
      Log.sourceTU, Opl.sourceTU, Conn.sourceTU])
    (st := "ngtcp2_path_storage") rfl preTgKeys5_eq (by decide) hlk hnb

def pathFieldTy (fld : String) : CTy :=
  match (collectTagEnv Pkt.sourceTU.items).lookup "ngtcp2_path" with
  | some (.structDef flds _) => (flds.lookup fld).getD .void
  | _ => .void

theorem fieldLayout?_path {fld : String}
    (hlk : match (collectTagEnv Pkt.sourceTU.items).lookup "ngtcp2_path" with
      | some (.structDef flds _) => flds.lookup fld = some (pathFieldTy fld)
      | _ => False)
    (hnb : (pathFieldTy fld).bitWidth? = none) :
    ∃ foff, fieldLayout? baseProg.tags (.structTy "ngtcp2_path") fld = some (foff, pathFieldTy fld) :=
  fieldLayout?_of_tu_keys (xs := pre5) (x := Pkt.sourceTU) (rest := [Range.sourceTU, Buf.sourceTU, Addr.sourceTU,
      Cid.sourceTU, Pq.sourceTU, Pv.sourceTU, Pmtud.sourceTU, Ringbuf.sourceTU, Map.sourceTU, Ksl.sourceTU,
      Log.sourceTU, Opl.sourceTU, Conn.sourceTU])
    (st := "ngtcp2_path") rfl preTgKeys5_eq (by decide) hlk hnb

def logFieldTy (fld : String) : CTy :=
  match (collectTagEnv Pv.sourceTU.items).lookup "ngtcp2_log" with
  | some (.structDef flds _) => (flds.lookup fld).getD .void
  | _ => .void

theorem fieldLayout?_log {fld : String}
    (hlk : match (collectTagEnv Pv.sourceTU.items).lookup "ngtcp2_log" with
      | some (.structDef flds _) => flds.lookup fld = some (logFieldTy fld)
      | _ => False)
    (hnb : (logFieldTy fld).bitWidth? = none) :
    ∃ foff, fieldLayout? baseProg.tags (.structTy "ngtcp2_log") fld = some (foff, logFieldTy fld) :=
  fieldLayout?_of_tu_keys (xs := pre11) (x := Pv.sourceTU) (rest := [Pmtud.sourceTU, Ringbuf.sourceTU, Map.sourceTU,
      Ksl.sourceTU, Log.sourceTU, Opl.sourceTU, Conn.sourceTU])
    (st := "ngtcp2_log") rfl preTgKeys11_eq (by decide) hlk hnb

/-! ### Helper Combinators to Build `structPath?` Chains in 1–2 Lines -/

theorem structPath?_step {tags : TypeEnv} {ty t1 t2 : CTy} {f : String} {rest : List String} {o1 o2 : Nat}
    (hstruct : (∃ s, ty.unqual = .structTy s) ∨ (∃ flds, ty.unqual = .anonStruct flds))
    (hfl : fieldLayout? tags ty f = some (o1, t1))
    (hrest : structPath? tags t1 rest = some (o2, t2)) :
    structPath? tags ty (f :: rest) = some (o1 + o2, t2) := by
  unfold structPath?
  rcases hstruct with ⟨s, hu⟩ | ⟨flds, hu⟩
  · simp [hu, hfl, hrest]
  · simp [hu, hfl, hrest]

theorem structPath?_one {tags : TypeEnv} {ty t1 : CTy} {f : String} {o1 : Nat}
    (hstruct : (∃ s, ty.unqual = .structTy s) ∨ (∃ flds, ty.unqual = .anonStruct flds))
    (hfl : fieldLayout? tags ty f = some (o1, t1)) :
    structPath? tags ty [f] = some (o1, t1) := by
  simpa [Nat.add_zero] using structPath?_step (rest := []) hstruct hfl rfl

theorem fieldLayout?_of_unqual {tags : TypeEnv} {ty1 ty2 fty : CTy} {fld : String} {o : Nat}
    (hu : ty1.unqual = ty2.unqual) (h : fieldLayout? tags ty2 fld = some (o, fty)) :
    fieldLayout? tags ty1 fld = some (o, fty) := by
  unfold fieldLayout? at h ⊢; rw [hu]; exact h

theorem structPath?_conn_one {fld : String}
    (hlk : match (collectTagEnv Conn.sourceTU.items).lookup "ngtcp2_conn" with
      | some (.structDef flds _) => flds.lookup fld = some (connFieldTy fld)
      | _ => False)
    (hnb : (connFieldTy fld).bitWidth? = none) :
    ∃ foff, structPath? baseProg.tags (.structTy "ngtcp2_conn") [fld] = some (foff, connFieldTy fld) := by
  obtain ⟨o, h⟩ := fieldLayout?_conn hlk hnb
  exact ⟨o, structPath?_one (Or.inl ⟨"ngtcp2_conn", rfl⟩) h⟩

theorem structPath?_conn_anon1 {f1 f2 : String}
    (hlk1 : match (collectTagEnv Conn.sourceTU.items).lookup "ngtcp2_conn" with
      | some (.structDef flds _) => flds.lookup f1 = some (connFieldTy f1)
      | _ => False)
    (hnb1 : (connFieldTy f1).bitWidth? = none)
    (hlk2 : match (connFieldTy f1).unqual with
      | .anonStruct flds => flds.lookup f2 = some (anonFieldTy (connFieldTy f1) f2)
      | _ => False)
    (hnb2 : (anonFieldTy (connFieldTy f1) f2).bitWidth? = none) :
    ∃ foff, structPath? baseProg.tags (.structTy "ngtcp2_conn") [f1, f2] =
      some (foff, anonFieldTy (connFieldTy f1) f2) := by
  obtain ⟨o1, h1⟩ := fieldLayout?_conn hlk1 hnb1
  obtain ⟨o2, h2⟩ := fieldLayout?_anon (env := baseProg.tags) hlk2 hnb2
  have han : ∃ flds, (connFieldTy f1).unqual = .anonStruct flds := by
    cases hu : (connFieldTy f1).unqual <;> simp [hu] at hlk2; exact ⟨_, rfl⟩
  exact ⟨o1 + o2, structPath?_step (Or.inl ⟨"ngtcp2_conn", rfl⟩) h1 (structPath?_one (Or.inr han) h2)⟩

/-! ### Concrete `structPath?` Existence Lemmas (All O(1), Zero `sizeofTy` Reduction!) -/

theorem sp_rcid : ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["rcid"] = some (o, connFieldTy "rcid") :=
  structPath?_conn_one rfl rfl

theorem sp_state : ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["state"] = some (o, connFieldTy "state") :=
  structPath?_conn_one rfl rfl

theorem sp_client_chosen_version :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["client_chosen_version"] = some (o, connFieldTy "client_chosen_version") :=
  structPath?_conn_one rfl rfl

theorem sp_negotiated_version :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["negotiated_version"] = some (o, connFieldTy "negotiated_version") :=
  structPath?_conn_one rfl rfl

theorem sp_flags : ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["flags"] = some (o, connFieldTy "flags") :=
  structPath?_conn_one rfl rfl

theorem sp_server : ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["server"] = some (o, connFieldTy "server") :=
  structPath?_conn_one rfl rfl

theorem sp_local_tp :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["local", "transport_params"] =
      some (o, anonFieldTy (connFieldTy "local") "transport_params") :=
  structPath?_conn_anon1 rfl rfl rfl rfl

theorem sp_early_ctx :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["early", "ctx"] =
      some (o, anonFieldTy (connFieldTy "early") "ctx") :=
  structPath?_conn_anon1 rfl rfl rfl rfl

theorem sp_rx_ccerr :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["rx", "ccerr"] =
      some (o, anonFieldTy (connFieldTy "rx") "ccerr") :=
  structPath?_conn_anon1 rfl rfl rfl rfl

theorem sp_crypto_tls_native_handle :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["crypto", "tls_native_handle"] =
      some (o, anonFieldTy (connFieldTy "crypto") "tls_native_handle") :=
  structPath?_conn_anon1 rfl rfl rfl rfl

theorem sp_crypto_tls_error :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["crypto", "tls_error"] =
      some (o, anonFieldTy (connFieldTy "crypto") "tls_error") :=
  structPath?_conn_anon1 rfl rfl rfl rfl

theorem sp_crypto_tls_alert :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["crypto", "tls_alert"] =
      some (o, anonFieldTy (connFieldTy "crypto") "tls_alert") :=
  structPath?_conn_anon1 rfl rfl rfl rfl

theorem sp_tx_offset :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["tx", "offset"] =
      some (o, anonFieldTy (connFieldTy "tx") "offset") :=
  structPath?_conn_anon1 rfl rfl rfl rfl

theorem sp_tx_max_offset :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["tx", "max_offset"] =
      some (o, anonFieldTy (connFieldTy "tx") "max_offset") :=
  structPath?_conn_anon1 rfl rfl rfl rfl

theorem sp_keep_alive_timeout :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["keep_alive", "timeout"] =
      some (o, anonFieldTy (connFieldTy "keep_alive") "timeout") :=
  structPath?_conn_anon1 rfl rfl rfl rfl

theorem sp_cstat_ldt :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["cstat", "loss_detection_timer"] =
      some (o, cstatFieldTy "loss_detection_timer") := by
  obtain ⟨o1, h1⟩ := fieldLayout?_conn (fld := "cstat") rfl rfl
  obtain ⟨o2, h2⟩ := fieldLayout?_cstat (fld := "loss_detection_timer") rfl rfl
  have hu : (connFieldTy "cstat").unqual = CTy.unqual (.structTy "ngtcp2_conn_stat") := rfl
  exact ⟨o1 + o2, structPath?_step (Or.inl ⟨"ngtcp2_conn", rfl⟩) h1
    (structPath?_one (Or.inl ⟨"ngtcp2_conn_stat", hu⟩) (fieldLayout?_of_unqual hu h2))⟩

theorem sp_cstat_bif :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["cstat", "bytes_in_flight"] =
      some (o, cstatFieldTy "bytes_in_flight") := by
  obtain ⟨o1, h1⟩ := fieldLayout?_conn (fld := "cstat") rfl rfl
  obtain ⟨o2, h2⟩ := fieldLayout?_cstat (fld := "bytes_in_flight") rfl rfl
  have hu : (connFieldTy "cstat").unqual = CTy.unqual (.structTy "ngtcp2_conn_stat") := rfl
  exact ⟨o1 + o2, structPath?_step (Or.inl ⟨"ngtcp2_conn", rfl⟩) h1
    (structPath?_one (Or.inl ⟨"ngtcp2_conn_stat", hu⟩) (fieldLayout?_of_unqual hu h2))⟩

theorem sp_cstat_cwnd :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["cstat", "cwnd"] =
      some (o, cstatFieldTy "cwnd") := by
  obtain ⟨o1, h1⟩ := fieldLayout?_conn (fld := "cstat") rfl rfl
  obtain ⟨o2, h2⟩ := fieldLayout?_cstat (fld := "cwnd") rfl rfl
  have hu : (connFieldTy "cstat").unqual = CTy.unqual (.structTy "ngtcp2_conn_stat") := rfl
  exact ⟨o1 + o2, structPath?_step (Or.inl ⟨"ngtcp2_conn", rfl⟩) h1
    (structPath?_one (Or.inl ⟨"ngtcp2_conn_stat", hu⟩) (fieldLayout?_of_unqual hu h2))⟩

theorem sp_log_last_ts :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["log", "last_ts"] =
      some (o, logFieldTy "last_ts") := by
  obtain ⟨o1, h1⟩ := fieldLayout?_conn (fld := "log") rfl rfl
  obtain ⟨o2, h2⟩ := fieldLayout?_log (fld := "last_ts") rfl rfl
  have hu : (connFieldTy "log").unqual = CTy.unqual (.structTy "ngtcp2_log") := rfl
  exact ⟨o1 + o2, structPath?_step (Or.inl ⟨"ngtcp2_conn", rfl⟩) h1
    (structPath?_one (Or.inl ⟨"ngtcp2_log", hu⟩) (fieldLayout?_of_unqual hu h2))⟩

theorem sp_dcid_current_cid :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["dcid", "current", "cid"] =
      some (o, dcidFieldTy "cid") := by
  obtain ⟨o1, h1⟩ := fieldLayout?_conn (fld := "dcid") rfl rfl
  obtain ⟨o2, h2⟩ := fieldLayout?_anon (env := baseProg.tags) (ty := connFieldTy "dcid") (fld := "current")
    (fty := anonFieldTy (connFieldTy "dcid") "current") rfl rfl
  obtain ⟨o3, h3⟩ := fieldLayout?_dcid (fld := "cid") rfl rfl
  have hu2 : (anonFieldTy (connFieldTy "dcid") "current").unqual = CTy.unqual (.structTy "ngtcp2_dcid") := rfl
  exact ⟨o1 + (o2 + o3), structPath?_step (Or.inl ⟨"ngtcp2_conn", rfl⟩) h1
    (structPath?_step (Or.inr ⟨_, rfl⟩) h2
      (structPath?_one (Or.inl ⟨"ngtcp2_dcid", hu2⟩) (fieldLayout?_of_unqual hu2 h3)))⟩

theorem sp_dcid_current_ps_path :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["dcid", "current", "ps", "path"] =
      some (o, psFieldTy "path") := by
  obtain ⟨o1, h1⟩ := fieldLayout?_conn (fld := "dcid") rfl rfl
  obtain ⟨o2, h2⟩ := fieldLayout?_anon (env := baseProg.tags) (ty := connFieldTy "dcid") (fld := "current")
    (fty := anonFieldTy (connFieldTy "dcid") "current") rfl rfl
  obtain ⟨o3, h3⟩ := fieldLayout?_dcid (fld := "ps") rfl rfl
  obtain ⟨o4, h4⟩ := fieldLayout?_ps (fld := "path") rfl rfl
  have hu2 : (anonFieldTy (connFieldTy "dcid") "current").unqual = CTy.unqual (.structTy "ngtcp2_dcid") := rfl
  have hu3 : (dcidFieldTy "ps").unqual = CTy.unqual (.structTy "ngtcp2_path_storage") := rfl
  exact ⟨o1 + (o2 + (o3 + o4)), structPath?_step (Or.inl ⟨"ngtcp2_conn", rfl⟩) h1
    (structPath?_step (Or.inr ⟨_, rfl⟩) h2
      (structPath?_step (Or.inl ⟨"ngtcp2_dcid", hu2⟩) (fieldLayout?_of_unqual hu2 h3)
        (structPath?_one (Or.inl ⟨"ngtcp2_path_storage", hu3⟩) (fieldLayout?_of_unqual hu3 h4))))⟩

theorem sp_dcid_current_ps_path_user_data :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["dcid", "current", "ps", "path", "user_data"] =
      some (o, pathFieldTy "user_data") := by
  obtain ⟨o1, h1⟩ := sp_dcid_current_ps_path
  obtain ⟨o2, h2⟩ := fieldLayout?_path (fld := "user_data") rfl rfl
  have hu : (psFieldTy "path").unqual = CTy.unqual (.structTy "ngtcp2_path") := rfl
  have hrest : structPath? baseProg.tags (psFieldTy "path") ["user_data"] = some (o2, pathFieldTy "user_data") :=
    structPath?_one (Or.inl ⟨"ngtcp2_path", hu⟩) (fieldLayout?_of_unqual hu h2)
  exact ⟨o1 + o2, structPath?_append h1 hrest⟩

theorem sp_pktns_crypto_ctx :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["pktns", "crypto", "ctx"] =
      some (o, anonFieldTy (pktnsFieldTy "crypto") "ctx") := by
  obtain ⟨o1, h1⟩ := fieldLayout?_conn (fld := "pktns") rfl rfl
  obtain ⟨o2, h2⟩ := fieldLayout?_pktns (fld := "crypto") rfl rfl
  obtain ⟨o3, h3⟩ := fieldLayout?_anon (env := baseProg.tags) (ty := pktnsFieldTy "crypto") (fld := "ctx")
    (fty := anonFieldTy (pktnsFieldTy "crypto") "ctx") rfl rfl
  have hu1 : (connFieldTy "pktns").unqual = CTy.unqual (.structTy "ngtcp2_pktns") := rfl
  exact ⟨o1 + (o2 + o3), structPath?_step (Or.inl ⟨"ngtcp2_conn", rfl⟩) h1
    (structPath?_step (Or.inl ⟨"ngtcp2_pktns", hu1⟩) (fieldLayout?_of_unqual hu1 h2)
      (structPath?_one (Or.inr ⟨_, rfl⟩) h3))⟩

theorem sp_pktns_crypto_rx_ckm :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["pktns", "crypto", "rx", "ckm"] =
      some (o, anonFieldTy (anonFieldTy (pktnsFieldTy "crypto") "rx") "ckm") := by
  obtain ⟨o1, h1⟩ := fieldLayout?_conn (fld := "pktns") rfl rfl
  obtain ⟨o2, h2⟩ := fieldLayout?_pktns (fld := "crypto") rfl rfl
  obtain ⟨o3, h3⟩ := fieldLayout?_anon (env := baseProg.tags) (ty := pktnsFieldTy "crypto") (fld := "rx")
    (fty := anonFieldTy (pktnsFieldTy "crypto") "rx") rfl rfl
  obtain ⟨o4, h4⟩ := fieldLayout?_anon (env := baseProg.tags) (ty := anonFieldTy (pktnsFieldTy "crypto") "rx")
    (fld := "ckm") (fty := anonFieldTy (anonFieldTy (pktnsFieldTy "crypto") "rx") "ckm") rfl rfl
  have hu1 : (connFieldTy "pktns").unqual = CTy.unqual (.structTy "ngtcp2_pktns") := rfl
  exact ⟨o1 + (o2 + (o3 + o4)), structPath?_step (Or.inl ⟨"ngtcp2_conn", rfl⟩) h1
    (structPath?_step (Or.inl ⟨"ngtcp2_pktns", hu1⟩) (fieldLayout?_of_unqual hu1 h2)
      (structPath?_step (Or.inr ⟨_, rfl⟩) h3 (structPath?_one (Or.inr ⟨_, rfl⟩) h4)))⟩

theorem sp_pktns_crypto_tx_ckm :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["pktns", "crypto", "tx", "ckm"] =
      some (o, anonFieldTy (anonFieldTy (pktnsFieldTy "crypto") "tx") "ckm") := by
  obtain ⟨o1, h1⟩ := fieldLayout?_conn (fld := "pktns") rfl rfl
  obtain ⟨o2, h2⟩ := fieldLayout?_pktns (fld := "crypto") rfl rfl
  obtain ⟨o3, h3⟩ := fieldLayout?_anon (env := baseProg.tags) (ty := pktnsFieldTy "crypto") (fld := "tx")
    (fty := anonFieldTy (pktnsFieldTy "crypto") "tx") rfl rfl
  obtain ⟨o4, h4⟩ := fieldLayout?_anon (env := baseProg.tags) (ty := anonFieldTy (pktnsFieldTy "crypto") "tx")
    (fld := "ckm") (fty := anonFieldTy (anonFieldTy (pktnsFieldTy "crypto") "tx") "ckm") rfl rfl
  have hu1 : (connFieldTy "pktns").unqual = CTy.unqual (.structTy "ngtcp2_pktns") := rfl
  exact ⟨o1 + (o2 + (o3 + o4)), structPath?_step (Or.inl ⟨"ngtcp2_conn", rfl⟩) h1
    (structPath?_step (Or.inl ⟨"ngtcp2_pktns", hu1⟩) (fieldLayout?_of_unqual hu1 h2)
      (structPath?_step (Or.inr ⟨_, rfl⟩) h3 (structPath?_one (Or.inr ⟨_, rfl⟩) h4)))⟩

theorem sp_local_settings_max_tx :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["local", "settings", "max_tx_udp_payload_size"] =
      some (o, settingsFieldTy "max_tx_udp_payload_size") := by
  obtain ⟨o1, h1⟩ := fieldLayout?_conn (fld := "local") rfl rfl
  obtain ⟨o2, h2⟩ := fieldLayout?_anon (env := baseProg.tags) (ty := connFieldTy "local") (fld := "settings")
    (fty := anonFieldTy (connFieldTy "local") "settings") rfl rfl
  obtain ⟨o3, h3⟩ := fieldLayout?_settings (fld := "max_tx_udp_payload_size") rfl rfl
  have hu2 : (anonFieldTy (connFieldTy "local") "settings").unqual = CTy.unqual (.structTy "ngtcp2_settings") := rfl
  exact ⟨o1 + (o2 + o3), structPath?_step (Or.inl ⟨"ngtcp2_conn", rfl⟩) h1
    (structPath?_step (Or.inr ⟨_, rfl⟩) h2
      (structPath?_one (Or.inl ⟨"ngtcp2_settings", hu2⟩) (fieldLayout?_of_unqual hu2 h3)))⟩

theorem sp_local_settings_write_thresh :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["local", "settings", "write_stream_data_thresh"] =
      some (o, settingsFieldTy "write_stream_data_thresh") := by
  obtain ⟨o1, h1⟩ := fieldLayout?_conn (fld := "local") rfl rfl
  obtain ⟨o2, h2⟩ := fieldLayout?_anon (env := baseProg.tags) (ty := connFieldTy "local") (fld := "settings")
    (fty := anonFieldTy (connFieldTy "local") "settings") rfl rfl
  obtain ⟨o3, h3⟩ := fieldLayout?_settings (fld := "write_stream_data_thresh") rfl rfl
  have hu2 : (anonFieldTy (connFieldTy "local") "settings").unqual = CTy.unqual (.structTy "ngtcp2_settings") := rfl
  exact ⟨o1 + (o2 + o3), structPath?_step (Or.inl ⟨"ngtcp2_conn", rfl⟩) h1
    (structPath?_step (Or.inr ⟨_, rfl⟩) h2
      (structPath?_one (Or.inl ⟨"ngtcp2_settings", hu2⟩) (fieldLayout?_of_unqual hu2 h3)))⟩

theorem sp_tx_sub {sub fld : String} {flds1 flds2 : List (String × CTy)}
    (hu1 : (connFieldTy "tx").unqual = .anonStruct flds1)
    (hlk2 : flds1.lookup sub = some (anonFieldTy (connFieldTy "tx") sub))
    (hnb2 : (anonFieldTy (connFieldTy "tx") sub).bitWidth? = none)
    (hu2 : (anonFieldTy (connFieldTy "tx") sub).unqual = .anonStruct flds2)
    (hlk3 : flds2.lookup fld = some (anonFieldTy (anonFieldTy (connFieldTy "tx") sub) fld))
    (hnb3 : (anonFieldTy (anonFieldTy (connFieldTy "tx") sub) fld).bitWidth? = none) :
    ∃ o, structPath? baseProg.tags (.structTy "ngtcp2_conn") ["tx", sub, fld] =
      some (o, anonFieldTy (anonFieldTy (connFieldTy "tx") sub) fld) := by
  obtain ⟨o1, h1⟩ := fieldLayout?_conn (fld := "tx") rfl rfl
  obtain ⟨o2, h2⟩ := fieldLayout?_exists_of_anonStruct (env := baseProg.tags) hlk2 hnb2
  have h2' : fieldLayout? baseProg.tags (connFieldTy "tx") sub = some (o2, anonFieldTy (connFieldTy "tx") sub) :=
    fieldLayout?_of_unqual (ty2 := .anonStruct flds1) hu1 h2
  obtain ⟨o3, h3⟩ := fieldLayout?_exists_of_anonStruct (env := baseProg.tags) hlk3 hnb3
  have h3' : fieldLayout? baseProg.tags (anonFieldTy (connFieldTy "tx") sub) fld =
      some (o3, anonFieldTy (anonFieldTy (connFieldTy "tx") sub) fld) :=
    fieldLayout?_of_unqual (ty2 := .anonStruct flds2) hu2 h3
  exact ⟨o1 + (o2 + o3), structPath?_step (Or.inl ⟨"ngtcp2_conn", rfl⟩) h1
    (structPath?_step (Or.inr ⟨flds1, hu1⟩) h2' (structPath?_one (Or.inr ⟨flds2, hu2⟩) h3'))⟩

/-! ## 2. Arbitrary-Depth Member-Chain `WP` Engine (`memberChain`) -/

private theorem decay_unqual_of_ptr : ∀ {ty inner : CTy}, ty.unqual = .ptr inner → ty.decay.unqual = .ptr inner
  | .const_ t, inner, h => decay_unqual_of_ptr (ty := t) h
  | .typedef _ t, inner, h => decay_unqual_of_ptr (ty := t) h
  | .array _ _, _, h => by cases h
  | .ptr _, _, h => h
  | .void, _, h => by cases h
  | .int _, _, h => by cases h
  | .flt _, _, h => by cases h
  | .bool, _, h => by cases h
  | .structTy _, _, h => by cases h
  | .unionTy _, _, h => by cases h
  | .enumTy _ _, _, h => by cases h
  | .anonStruct _, _, h => by cases h
  | .anonUnion _, _, h => by cases h
  | .fnPtr _ _ _, _, h => by cases h
  | .bitField _ _ _, _, h => by cases h
  | .vaList, _, h => by cases h

private theorem list_snoc {α : Type} : ∀ (x : α) (xs : List α), ∃ init last, x :: xs = init ++ [last]
  | x, [] => ⟨[], x, rfl⟩
  | x, y :: ys => let ⟨init, last, h⟩ := list_snoc y ys; ⟨x :: init, last, by rw [h]; rfl⟩

theorem fnValid_of_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {fn : FnDef} {S : PCMFnSpec}
    (hf : prog.fns fn.name = some fn)
    (hmeta : S.paramTys = fn.params.map (·.ty) ∧ S.variadic = fn.variadic ∧ S.retTy = fn.retTy)
    (hbody : ∀ n, PCMBodyValid prog cfg ext n fn.name fn S) :
    ∀ n, PCMFnValid prog cfg ext n fn.name S := fun n => by
  cases n with
  | zero => exact PCMFnValid.zero _ _
  | succ k => exact pcm_fnValid_succ_of_body hf ⟨hmeta.1.symm, hmeta.2.1.symm, hmeta.2.2.symm⟩ (fun i _ => hbody i)

def memberChain (e : CExpr) : List String → CExpr
  | [] => e
  | f :: rest => memberChain (.member e f) rest

theorem memberChain_append (base : CExpr) : ∀ (xs ys : List String),
    memberChain base (xs ++ ys) = memberChain (memberChain base xs) ys
  | [], _ => rfl
  | f :: xs, ys => memberChain_append (.member base f) xs ys

theorem WP.eval_memberChain_lval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {b : BlockId} {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop} :
    ∀ (rest : List String) (base : CExpr) (o subOff : Nat) (ty0 finalTy : CTy),
      o + subOff < ptrDiffLimit →
      structPath? prog.tags ty0 rest = some (subOff, finalTy) →
      (∀ (fs' : List ExprFrame),
        WP prog cfg ext n (.running (.expr (.ret (.lval b (Int64.ofInt (o : Int)) ty0) fs') ctx mods) env blks m os k) Φ →
        WP prog cfg ext n (.running (.expr (.eval .lval base fs') ctx mods) env blks m os k) Φ) →
      WP prog cfg ext n (.running (.expr (.ret (.lval b (Int64.ofInt ((o + subOff : Nat) : Int)) finalTy) fs) ctx mods) env blks m os k) Φ →
      WP prog cfg ext n (.running (.expr (.eval .lval (memberChain base rest) fs) ctx mods) env blks m os k) Φ
  | [], base, o, subOff, ty0, finalTy, _, hpath, hbase, hk => by
    simp only [structPath?, Option.some.injEq, Prod.mk.injEq] at hpath
    obtain ⟨rfl, rfl⟩ := hpath
    exact hbase fs (by simpa [Nat.add_zero] using hk)
  | f :: tl, base, o, subOff, ty0, finalTy, hlim, hpath, hbase, hk => by
    unfold structPath? at hpath
    have hstep : ∃ o1 t1 o2, fieldLayout? prog.tags ty0 f = some (o1, t1) ∧
        structPath? prog.tags t1 tl = some (o2, finalTy) ∧ subOff = o1 + o2 := by
      cases hu : ty0.unqual <;> simp only [hu] at hpath
      all_goals try cases hpath
      · simp only [bind, Option.bind, pure, Pure.pure] at hpath
        cases hfl : fieldLayout? prog.tags ty0 f with
        | none => simp [hfl] at hpath
        | some p1 =>
          rcases p1 with ⟨o1, t1⟩; simp only [hfl] at hpath
          cases hsp : structPath? prog.tags t1 tl with
          | none => simp [hsp] at hpath
          | some p2 =>
            rcases p2 with ⟨o2, t2⟩
            simp only [hsp, Option.some.injEq, Prod.mk.injEq] at hpath
            obtain ⟨rfl, rfl⟩ := hpath; exact ⟨o1, t1, o2, rfl, hsp, rfl⟩
      · simp only [bind, Option.bind, pure, Pure.pure] at hpath
        cases hfl : fieldLayout? prog.tags ty0 f with
        | none => simp [hfl] at hpath
        | some p1 =>
          rcases p1 with ⟨o1, t1⟩; simp only [hfl] at hpath
          cases hsp : structPath? prog.tags t1 tl with
          | none => simp [hsp] at hpath
          | some p2 =>
            rcases p2 with ⟨o2, t2⟩
            simp only [hsp, Option.some.injEq, Prod.mk.injEq] at hpath
            obtain ⟨rfl, rfl⟩ := hpath; exact ⟨o1, t1, o2, rfl, hsp, rfl⟩
    obtain ⟨o1, t1, o2, hfl, hsp, rfl⟩ := hstep
    refine WP.eval_memberChain_lval (b := b) tl (.member base f) (o + o1) o2 t1 finalTy (by omega) hsp ?_ ?_
    · intro fs' hk'
      exact WP.of_det rfl (hbase (.memberF .lval f :: fs') (WP.member_lval hfl (by omega) hk'))
    · simpa [Nat.add_assoc] using hk

/-- Step `.eval .lval (memberChain (.arrow (.var pName) f0) rest)` from a stack slot `pName` holding
`.ptr b (Int64.ofInt o)`! -/
theorem WP.eval_arrowPath_lval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {b bid : BlockId} {o foff : Nat} {pTy finalTy : CTy} {pName st f0 : String}
    {rest : List String} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlkP : env.lookup pName = some (bid, pTy))
    (hpUnqual : ∃ inner, pTy.unqual = .ptr inner ∧ inner.unqual = .structTy st)
    (hnomodP : ModSet.conflicts mods bid 0 (sizeofTy prog.tags pTy) = false)
    (hs : PCMSt m (StackSlot prog.tags bid pTy (.ptr b (Int64.ofInt (o : Int))) ∗ R) F)
    (hlim : o + foff < ptrDiffLimit)
    (hpath : structPath? prog.tags (.structTy st) (f0 :: rest) = some (foff, finalTy))
    (hk : WP prog cfg ext n
      (.running (.expr (.ret (.lval b (Int64.ofInt ((o + foff : Nat) : Int)) finalTy) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.eval .lval (memberChain (.arrow (.var pName) f0) rest) fs) ctx mods) env blks m os k) Φ := by
  obtain ⟨inner, hpU, hinU⟩ := hpUnqual
  have hskP : scalarKind? pTy = some .ptr := by rw [← scalarKind?_unqual, hpU]; rfl
  have hdecU : pTy.decay.unqual = .ptr inner := decay_unqual_of_ptr hpU
  have hpath0 := hpath
  unfold structPath? at hpath0
  simp only [CTy.unqual, bind, Option.bind, pure, Pure.pure] at hpath0
  cases hfl0 : fieldLayout? prog.tags (.structTy st) f0 with
  | none => simp [hfl0] at hpath0
  | some p1 =>
    rcases p1 with ⟨o0, ty0⟩
    simp only [hfl0] at hpath0
    cases hsp : structPath? prog.tags ty0 rest with
    | none => simp [hsp] at hpath0
    | some p2 =>
      rcases p2 with ⟨oRest, tRest⟩
      simp only [hsp, Option.some.injEq, Prod.mk.injEq] at hpath0
      obtain ⟨rfl, rfl⟩ := hpath0
      refine WP.eval_memberChain_lval (b := b) rest (.arrow (.var pName) f0) (o + o0) oRest ty0 tRest (by omega) hsp ?_ ?_
      · intro fs' hk'
        refine WP.of_det rfl ?_
        have hreadP : Sem.readVal prog.tags m bid 0 pTy = some (.ptr b (Int64.ofInt (o : Int))) :=
          PCMSt.read_stackSlot rfl hs
        refine WP.of_exprPure (m' := m) (mods' := mods)
          (es' := .ret (.rval (.ptr b (Int64.ofInt (o : Int))) pTy.decay) (.arrowF .lval f0 :: fs')) ?_ ?_
        · unfold stepExprPure
          simp only [hlkP, readPlace_scalar hskP hnomodP hreadP, Option.map]
        · refine WP.of_exprPure (m' := m) (mods' := mods)
            (es' := .ret (.lval b (Int64.ofInt ((o + o0 : Nat) : Int)) ty0) fs') ?_ hk'
          unfold stepExprPure
          have hflInner : fieldLayout? prog.tags inner f0 = some (o0, ty0) :=
            fieldLayout?_of_unqual (ty2 := .structTy st) hinU hfl0
          have hadd : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (o0 : Int)) = Int64.ofInt ((o + o0 : Nat) : Int) := by
            rw [int64_ofNat_toInt (by omega)]; congr 1
          simp only [hdecU, hflInner, hadd, readPlace, bind, Option.bind, pure]
      · simpa [Nat.add_assoc] using hk

/-- Step `.eval .rval (memberChain (.arrow (.var pName) f0) rest)` reading a scalar/pointer leaf! -/
theorem WP.eval_arrowPath_rval {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler}
    {n : Nat} {b bid : BlockId} {o foff : Nat} {q : Frac} {pTy fty : CTy} {pName st f0 : String}
    {rest : List String} {v : Val} {sk : ScalarKind} {R : PProp} {F : Heaplet}
    {fs : List ExprFrame} {ctx : ExprCtx} {mods : ModSet}
    {env : Env} {blks : List BlockId} {m : Mem} {os : OSState} {k : Cont}
    {Φ : Val → Mem → OSState → Prop}
    (hlkP : env.lookup pName = some (bid, pTy))
    (hpUnqual : ∃ inner, pTy.unqual = .ptr inner ∧ inner.unqual = .structTy st)
    (hnomodP : ModSet.conflicts mods bid 0 (sizeofTy prog.tags pTy) = false)
    (hnomodF : ModSet.conflicts mods b (Int64.ofInt ((o + foff : Nat) : Int)) (sizeofTy prog.tags fty) = false)
    (hskF : scalarKind? fty = some sk)
    (hs : PCMSt m (StackSlot prog.tags bid pTy (.ptr b (Int64.ofInt (o : Int))) ∗
                   PointsTo prog.tags b (o + foff) q fty v ∗ R) F)
    (hlim : o + foff < ptrDiffLimit)
    (hpath : structPath? prog.tags (.structTy st) (f0 :: rest) = some (foff, fty))
    (hk : Canon sk v → WP prog cfg ext n
      (.running (.expr (.ret (.rval v fty.decay) fs) ctx mods) env blks m os k) Φ) :
    WP prog cfg ext n
      (.running (.expr (.eval .rval (memberChain (.arrow (.var pName) f0) rest) fs) ctx mods) env blks m os k) Φ := by
  obtain ⟨inner, hpU, hinU⟩ := hpUnqual
  have hskP : scalarKind? pTy = some .ptr := by rw [← scalarKind?_unqual, hpU]; rfl
  have hdecU : pTy.decay.unqual = .ptr inner := decay_unqual_of_ptr hpU
  have hsPts : PCMSt m (PointsTo prog.tags b (o + foff) q fty v ∗
      (StackSlot prog.tags bid pTy (.ptr b (Int64.ofInt (o : Int))) ∗ R)) F :=
    hs.conseq (psep_left_comm _ _ _).mp
  have hreadF : Sem.readVal prog.tags m b (Int64.ofInt ((o + foff : Nat) : Int)) fty = some v :=
    PCMSt.readVal_unqual rfl hsPts
  have hcan : Canon sk v := readVal_canon hskF hreadF
  match hrest : rest with
  | [] =>
    simp only [memberChain]
    have hfl0 : fieldLayout? prog.tags (.structTy st) f0 = some (foff, fty) := by
      unfold structPath? at hpath
      simp only [CTy.unqual, bind, Option.bind, pure, Pure.pure] at hpath
      cases hfl : fieldLayout? prog.tags (.structTy st) f0 with
      | none => rw [hfl] at hpath; cases hpath
      | some p1 =>
        rcases p1 with ⟨o0, t0⟩
        rw [hfl] at hpath
        simp only [structPath?, Option.some.injEq, Prod.mk.injEq, Nat.add_zero] at hpath
        obtain ⟨rfl, rfl⟩ := hpath; rfl
    refine WP.of_det rfl ?_
    have hreadP : Sem.readVal prog.tags m bid 0 pTy = some (.ptr b (Int64.ofInt (o : Int))) :=
      PCMSt.read_stackSlot rfl hs
    refine WP.of_exprPure (m' := m) (mods' := mods)
      (es' := .ret (.rval (.ptr b (Int64.ofInt (o : Int))) pTy.decay) (.arrowF .rval f0 :: fs)) ?_ ?_
    · unfold stepExprPure
      simp only [hlkP, readPlace_scalar hskP hnomodP hreadP, Option.map]
    · refine WP.of_exprPure (m' := m) (mods' := mods) (es' := .ret (.rval v fty.decay) fs) ?_ (hk hcan)
      unfold stepExprPure
      have hflInner : fieldLayout? prog.tags inner f0 = some (foff, fty) :=
        fieldLayout?_of_unqual (ty2 := .structTy st) hinU hfl0
      have hadd : Int64.ofInt ((Int64.ofInt (o : Int)).toInt + (foff : Int)) = Int64.ofInt ((o + foff : Nat) : Int) := by
        rw [int64_ofNat_toInt (by omega)]; congr 1
      simp only [hdecU, hflInner, hadd, readPlace_scalar hskF hnomodF hreadF, bind, Option.bind, pure]
  | hd :: tl =>
    obtain ⟨init, fLast, hsplit⟩ := list_snoc hd tl
    rw [hsplit, memberChain_append]
    simp only [memberChain]
    have hpathS : structPath? prog.tags (.structTy st) ((f0 :: init) ++ [fLast]) = some (foff, fty) := by
      simpa [hsplit] using hpath
    have hsplitPath : ∃ oInit tyInit oLast,
        structPath? prog.tags (.structTy st) (f0 :: init) = some (oInit, tyInit) ∧
        fieldLayout? prog.tags tyInit fLast = some (oLast, fty) ∧
        foff = oInit + oLast := by
      have aux : ∀ (ty : CTy) (xs : List String) (tot : Nat),
          structPath? prog.tags ty (xs ++ [fLast]) = some (tot, fty) →
          ∃ oI tI oL, structPath? prog.tags ty xs = some (oI, tI) ∧
            fieldLayout? prog.tags tI fLast = some (oL, fty) ∧ tot = oI + oL := by
        intro ty xs
        induction xs generalizing ty with
        | nil =>
          intro tot h
          simp only [List.nil_append] at h
          unfold structPath? at h
          cases hu : ty.unqual <;> simp only [hu] at h
          all_goals try cases h
          · simp only [bind, Option.bind, pure, Pure.pure] at h
            cases hfl : fieldLayout? prog.tags ty fLast with
            | none => rw [hfl] at h; cases h
            | some p1 =>
              rcases p1 with ⟨oL, tL⟩; rw [hfl] at h
              simp only [structPath?, Option.some.injEq, Prod.mk.injEq, Nat.add_zero] at h
              obtain ⟨rfl, rfl⟩ := h; exact ⟨0, ty, oL, rfl, hfl, by omega⟩
          · simp only [bind, Option.bind, pure, Pure.pure] at h
            cases hfl : fieldLayout? prog.tags ty fLast with
            | none => rw [hfl] at h; cases h
            | some p1 =>
              rcases p1 with ⟨oL, tL⟩; rw [hfl] at h
              simp only [structPath?, Option.some.injEq, Prod.mk.injEq, Nat.add_zero] at h
              obtain ⟨rfl, rfl⟩ := h; exact ⟨0, ty, oL, rfl, hfl, by omega⟩
        | cons x tl ih =>
          intro tot h
          simp only [List.cons_append] at h
          unfold structPath? at h
          cases hu : ty.unqual <;> simp only [hu] at h
          all_goals try cases h
          · simp only [bind, Option.bind, pure, Pure.pure] at h
            cases hfl : fieldLayout? prog.tags ty x with
            | none => rw [hfl] at h; cases h
            | some p1 =>
              rcases p1 with ⟨ox, tx⟩; simp only [hfl] at h
              cases hrest2 : structPath? prog.tags tx (tl ++ [fLast]) with
              | none => rw [hrest2] at h; cases h
              | some p2 =>
                rcases p2 with ⟨or2, tr2⟩; rw [hrest2] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨oI, tI, oL, hspI, hflL, htot⟩ := ih tx or2 hrest2
                exact ⟨ox + oI, tI, oL, structPath?_step (Or.inl ⟨_, hu⟩) hfl hspI, hflL, by omega⟩
          · simp only [bind, Option.bind, pure, Pure.pure] at h
            cases hfl : fieldLayout? prog.tags ty x with
            | none => rw [hfl] at h; cases h
            | some p1 =>
              rcases p1 with ⟨ox, tx⟩; simp only [hfl] at h
              cases hrest2 : structPath? prog.tags tx (tl ++ [fLast]) with
              | none => rw [hrest2] at h; cases h
              | some p2 =>
                rcases p2 with ⟨or2, tr2⟩; rw [hrest2] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨oI, tI, oL, hspI, hflL, htot⟩ := ih tx or2 hrest2
                exact ⟨ox + oI, tI, oL, structPath?_step (Or.inr ⟨_, hu⟩) hfl hspI, hflL, by omega⟩
      exact aux (.structTy st) (f0 :: init) foff hpathS
    obtain ⟨oInit, tyInit, oLast, hspInit, hflLast, rfl⟩ := hsplitPath
    refine WP.of_det rfl ?_
    refine WP.eval_arrowPath_lval hlkP ⟨inner, hpU, hinU⟩ hnomodP hs (by omega) hspInit ?_
    have hsPts' : PCMSt m (PointsTo prog.tags b ((o + oInit) + oLast) q fty v ∗
        (StackSlot prog.tags bid pTy (.ptr b (Int64.ofInt (o : Int))) ∗ R)) F := by
      simpa [Nat.add_assoc] using hsPts
    have hnomodF' : ModSet.conflicts mods b (Int64.ofInt (((o + oInit) + oLast : Nat) : Int)) (sizeofTy prog.tags fty) = false := by
      simpa [Nat.add_assoc] using hnomodF
    exact WP.member_read_pointsTo hflLast (by omega) rfl hskF hnomodF' hsPts' hk

/-! ## 3. Four Generic Body Templates & 1-Arg Forwarder Runner -/

/-- Helper to unpack a 1-arg `ptr` call and allocate/write the parameter stack slot. -/
theorem with_ptr1_param {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fn : FnDef} {S : PCMFnSpec} {pName : String} {pTy : CTy}
    {args : List Val} {g : S.ghost} {F : Heaplet}
    {m : Mem} {os : OSState} {env : Env} {blks : List BlockId}
    {fs : List ExprFrame} {ctx : ExprCtx} {k : Cont} {Φ : Val → Mem → OSState → Prop}
    {b : BlockId} {o : Nat}
    (hparams : fn.params = [⟨pName, pTy⟩])
    (hpPtr : pTy.isPtr = true)
    (hargs : args = [.ptr b (Int64.ofInt (o : Int))])
    (hsPre : PCMSt m (S.pre g args) F)
    (hbody : ∀ (bid : BlockId) (mW : Mem),
      PCMSt mW (StackSlot prog.tags bid pTy (.ptr b (Int64.ofInt (o : Int))) ∗ S.pre g args) F →
      WP prog cfg ext n
        (.running (.stmt fn.body) ((pName, bid, pTy) :: (prog.fnStatics fn.name ++ prog.globalEnv)) [bid] mW os
          (.callFrame env blks fn.retTy fn.body fs ctx k)) Φ) :
    (∃ callEnv callBlks m1,
      pushCallParams prog.tags m (fun _ => 0) 0 (fn.params.zip (args.take fn.params.length))
        (prog.fnStatics fn.name ++ prog.globalEnv) [] = some (callEnv, callBlks, m1)) ∧
    ∀ base callEnv callBlks m1,
      pushCallParams prog.tags m base 0 (fn.params.zip (args.take fn.params.length))
        (prog.fnStatics fn.name ++ prog.globalEnv) [] = some (callEnv, callBlks, m1) →
      WP prog cfg ext n (.running (.stmt fn.body) callEnv callBlks m1 os
        (.callFrame env blks fn.retTy fn.body fs ctx k)) Φ := by
  have henc : encodeTyped? pTy.stripConst (.ptr b (Int64.ofInt (o : Int))) =
      some (Mem.encodePtr b (Int64.ofInt (o : Int))) := by
    rw [← encodeTyped?_unqual, stripConst_unqual]
    unfold CTy.isPtr at hpPtr; cases hu : pTy.unqual <;> simp [hu] at hpPtr
    simp [encodeTyped?, scalarKind?, CTy.unqual, encodeScalar?]
  have hsz1 : sizeofTy prog.tags pTy = 8 := by
    rw [← sizeofTy_unqual]; unfold CTy.isPtr at hpPtr; cases hu : pTy.unqual <;> simp [hu] at hpPtr; simp [sizeofTy, sizeofAux]
  have hal1 : alignofTy prog.tags pTy = 8 := by
    rw [← alignofTy_unqual]; unfold CTy.isPtr at hpPtr; cases hu : pTy.unqual <;> simp [hu] at hpPtr; simp [alignofTy, alignofAux]
  have hszLt : max 1 (sizeofTy prog.tags pTy) < ptrDiffLimit := by rw [hsz1]; decide
  have halPos : 0 < max 1 (alignofTy prog.tags pTy) := by rw [hal1]; decide
  have hbaZ : (0 : UInt64).toNat % max 1 (alignofTy prog.tags pTy) = 0 := by rw [hal1]; decide
  refine ⟨?_, ?_⟩
  · have hsU0 := PCMSt.alloc_stackSlotUninit (tags := prog.tags) (ty := pTy) (base := 0) hsPre
      hszLt halPos hbaZ (by rw [hal1]; decide)
    cases ha0 : m.alloc (max 1 (sizeofTy prog.tags pTy)) (max 1 (alignofTy prog.tags pTy))
        .rw .stack 0 (fun _ => .undef) hszLt halPos hbaZ with
    | mk bid0 mA0 =>
      simp only [ha0] at hsU0
      obtain ⟨mW0, hwr0, _⟩ := PCMSt.write_stackSlotUninit hsU0 (stripConst_unqual pTy) (isConst_stripConst pTy) henc
      refine ⟨(pName, bid0, pTy) :: (prog.fnStatics fn.name ++ prog.globalEnv), [bid0], mW0, ?_⟩
      simp only [hparams, hargs, List.length_singleton, List.take_succ_cons, List.take_zero,
        List.zip_cons_cons, List.zip_nil_right, pushCallParams, hszLt, halPos, hbaZ, ↓reduceDIte,
        ha0, hwr0, Option.bind]
  · intro base callEnv callBlks m1 hpush
    simp only [hparams, hargs, List.length_singleton, List.take_succ_cons, List.take_zero,
      List.zip_cons_cons, List.zip_nil_right, pushCallParams, hszLt, halPos, ↓reduceDIte] at hpush
    split at hpush
    · rename_i hba
      cases ha : m.alloc (max 1 (sizeofTy prog.tags pTy)) (max 1 (alignofTy prog.tags pTy))
          .rw .stack (base 0) (fun _ => .undef) hszLt halPos hba with
      | mk bid mA =>
        simp only [ha, Option.bind] at hpush
        cases hw : Sem.writeVal mA bid 0 pTy.stripConst (.ptr b (Int64.ofInt (o : Int))) with
        | none => simp [hw] at hpush
        | some mW =>
          simp only [hw, Option.some.injEq, Prod.mk.injEq] at hpush
          obtain ⟨rfl, rfl, rfl⟩ := hpush
          have hsU := PCMSt.alloc_stackSlotUninit (tags := prog.tags) (ty := pTy) hsPre
            hszLt halPos hba (by rw [hal1]; decide)
          simp only [ha] at hsU
          obtain ⟨mW', hwr', hsW⟩ := PCMSt.write_stackSlotUninit hsU (stripConst_unqual pTy) (isConst_stripConst pTy) henc
          have hmEq : mW = mW' := by rw [hw] at hwr'; exact Option.some.inj hwr'
          subst hmEq
          exact hbody bid mW hsW
    · cases hpush

/-! ### Template A: Sub-struct Address Getter `return &conn->f0.f1...fk;` (7 base + 7 fwd = 14 APIs!) -/

def connAddrPathSpec (fn : FnDef) (foff : Nat) : PCMFnSpec where
  paramTys := fn.params.map (·.ty)
  retTy := fn.retTy
  ghost := BlockId × Nat
  pre g args := ⌜args = [.ptr g.1 (Int64.ofInt (g.2 : Int))] ∧ g.2 + foff < ptrDiffLimit⌝
  post g _ rv := ⌜rv = .ptr g.1 (Int64.ofInt ((g.2 + foff : Nat) : Int))⌝
  preOS _ _ _ := True
  postOS _ _ os _ os' := os' = os

theorem connAddrPath_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fn : FnDef} {pTy subTy : CTy} {f0 : String} {rest : List String} {foff : Nat}
    (hparams : fn.params = [⟨"conn", pTy⟩])
    (hpUnqual : ∃ inner, pTy.unqual = .ptr inner ∧ inner.unqual = .structTy "ngtcp2_conn")
    (hretPtr : fn.retTy.isPtr = true)
    (hbody : fn.body = .block [.returnStmt (some (.addrOf (memberChain (.arrow (.var "conn") f0) rest)))])
    (hpath : structPath? prog.tags (.structTy "ngtcp2_conn") (f0 :: rest) = some (foff, subTy)) :
    PCMBodyValid prog cfg ext n fn.name fn (connAddrPathSpec fn foff) := by
  intro args argVals g F m os env blks fs ctx k Φ _ hsPre _ hk
  rcases g with ⟨b, o⟩
  obtain ⟨⟨rfl, hlim⟩, _⟩ := hsPre.elim_pure_only
  have hpPtr : pTy.isPtr = true := by
    obtain ⟨inner, hu, _⟩ := hpUnqual; unfold CTy.isPtr; rw [hu]
  refine with_ptr1_param hparams hpPtr rfl hsPre (fun bid mW hsW => ?_)
  rw [hbody]
  refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_))
  have hlkP : (("conn", bid, pTy) :: (prog.fnStatics fn.name ++ prog.globalEnv)).lookup "conn" = some (bid, pTy) := by
    simp [List.lookup]
  have hnomod : ModSet.conflicts [] bid 0 (sizeofTy prog.tags pTy) = false := rfl
  refine WP.eval_arrowPath_lval hlkP hpUnqual hnomod hsW hlim hpath ?_
  refine WP.addrOf_lval ?_
  have hnv : fn.retTy.isVoid = false := by
    unfold CTy.isPtr at hretPtr; unfold CTy.isVoid; cases hu : fn.retTy.unqual <;> simp [hu] at hretPtr ⊢
  have hskR : scalarKind? fn.retTy = some .ptr := by
    rw [← scalarKind?_unqual]; unfold CTy.isPtr at hretPtr; cases hu : fn.retTy.unqual <;> simp [hu] at hretPtr ⊢; rfl
  have hcv : castVal mW fn.retTy (.ptr b (Int64.ofInt ((o + foff : Nat) : Int))) =
      some (.ptr b (Int64.ofInt ((o + foff : Nat) : Int))) :=
    castVal_self_of_retCanon (Or.inr (Or.inl hretPtr)) (RetCanon.of_canon hnv hskR trivial)
  have hsFree := PCMSt.free_stackSlot hsW
  refine WP.return_val_pcm rfl hnv hcv rfl hsFree (fun hP => ?_)
  exact hk _ _ os (hP.conseq (fun h hp => by obtain ⟨_, rfl⟩ := hp; exact ⟨rfl, rfl⟩)) rfl

theorem run_connSubstruct {gb sb str eb prog env m0 os0 m os args} {c : FnContract Unit}
    {fn : FnDef} {pTy subTy : CTy} {f0 subSt : String} {rest : List String} {foff : Nat}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (kept : GlobalsKept os0.errnoBlk m0 m)
    (hname : c.fnName = fn.name) (hnotVer : c.fnName ≠ "ngtcp2_version")
    (hretEq : c.retTy = fn.retTy) (hretPtr : fn.retTy.isPtr = true)
    (hvar : fn.variadic = false)
    (hf : prog.fns fn.name = some fn)
    (hp : prog.fnProtos fn.name = some (fn.retTy, fn.params.map (·.ty), false))
    (hparams : fn.params = [⟨"conn", pTy⟩])
    (hpUnqual : ∃ inner, pTy.unqual = .ptr inner ∧ inner.unqual = .structTy "ngtcp2_conn")
    (hbody : fn.body = .block [.returnStmt (some (.addrOf (memberChain (.arrow (.var "conn") f0) rest)))])
    (hpath : structPath? baseProg.tags (.structTy "ngtcp2_conn") (f0 :: rest) = some (foff, subTy))
    (hsubU : subTy.unqual = .structTy subSt)
    (hpre : ∃ p, args = [p] ∧ StructValid prog.tags m p "ngtcp2_conn")
    (hpostEq : ∀ p rv m', StructValid prog.tags m' rv subSt →
      c.post prog.tags (LibGlobals os0.errnoBlk m0) () m [p] rv m' ()) :
    SafetyOblig prog env m0 os0 c m os args := by
  have ⟨htags, _, _, _, _, _⟩ := init_prog_fields hi
  obtain ⟨p, rfl, hv⟩ := hpre
  have hpathP : structPath? prog.tags (.structTy "ngtcp2_conn") (f0 :: rest) = some (foff, subTy) := htags ▸ hpath
  obtain ⟨b, o, rfl, hlim, hvSub⟩ := StructValid_substruct hv hpathP hsubU
  have hpPtr : pTy.isPtr = true := by obtain ⟨_, hu, _⟩ := hpUnqual; unfold CTy.isPtr; rw [hu]
  have hnv : fn.retTy.isVoid = false := by
    unfold CTy.isPtr at hretPtr; unfold CTy.isVoid; cases hu : fn.retTy.unqual <;> simp [hu] at hretPtr ⊢
  have hco : coerceCallArgs m (connAddrPathSpec fn foff).paramTys false ([.ptr b (Int64.ofInt (o : Int))].map (·, .void)) =
      some [.ptr b (Int64.ofInt (o : Int))] := by
    simpa [connAddrPathSpec, hparams] using coerceCallArgs_ptr1 hpPtr (valHasCTy_ptr_of_isPtr hpPtr)
  have hlf : stmtOk (fun _ => false) fn.body = true := by
    rw [hbody]
    have hmc : ∀ (e : CExpr) (xs : List String), exprOk (fun _ => false) e = true →
        exprOk (fun _ => false) (memberChain e xs) = true := by
      intro e xs; induction xs generalizing e with
      | nil => intro h; exact h
      | cons _ tl ih => intro h; exact ih _ h
    simp [stmtOk, stmtsOk, exprOk, hmc (.arrow (.var "conn") f0) rest rfl]
  have hValid : ∀ n, PCMFnValid prog strict noExt n fn.name (connAddrPathSpec fn foff) :=
    fnValid_of_body hf ⟨rfl, hvar.symm, rfl⟩ (fun _ => connAddrPath_body hparams hpUnqual hretPtr hbody hpathP)
  have hsInit : PCMSt m ((connAddrPathSpec fn foff).pre (b, o) [.ptr b (Int64.ofInt (o : Int))] ∗ pemp)
      (frameHalfPCM m (writes [])) :=
    (of_frameHalf_emp m (writes [])).conseq ((psep_emp_right _).mpr.trans (psep_mono_left (fun _ he => ⟨⟨rfl, hlim⟩, he⟩)))
  refine run_leaf_nonvoid_empty kept hname hnotVer hretEq hnv (Or.inr (Or.inl hretPtr)) hf hp rfl rfl
    hco hlf hValid hsInit trivial ?_
  intro rv m' os' hsPost _
  obtain ⟨rfl, _⟩ := (hsPost.drop_right).elim_pure_only
  have hskR : scalarKind? fn.retTy = some .ptr := by
    rw [← scalarKind?_unqual]; unfold CTy.isPtr at hretPtr; cases hu : fn.retTy.unqual <;> simp [hu] at hretPtr ⊢; rfl
  refine ⟨RetCanon.of_canon hnv hskR trivial, ?_⟩
  intro hfr
  refine hpostEq _ _ m' ?_
  obtain ⟨⟨b', off', blk, hpeq, hb, hin, hal, hsub⟩, hrd⟩ := hvSub
  injection hpeq with hbe hoe; subst hbe; subst hoe
  have hb' : m'.blocks b = some blk := (hfr.1 b (by simp [hb]) (by simp [writes])).trans hb
  have hreadEq : ∀ (off : Int64) (fty : CTy), Sem.readVal prog.tags m' b off fty = Sem.readVal prog.tags m b off fty := by
    intro off fty
    unfold Sem.readVal
    cases ut : fty.unqual <;> simp [hb, hb', Mem.readBytes]
  refine ⟨⟨b, Int64.ofInt ((o + foff : Nat) : Int), blk, rfl, hb', hin, hal, hsub⟩, ?_⟩
  intro b2 off2 hp2 path' foff' fty' hsp' hscal'
  injection hp2 with h1 h2; subst h1; subst h2
  rw [hreadEq]
  exact hrd b _ rfl path' foff' fty' hsp' hscal'

/-! ### Template B: Direct Field Getter `return conn->f0.f1...fk;` (9 base + 7 fwd = 16 APIs!) -/

def connReadPathSpec (tags : TypeEnv) (fn : FnDef) (foff : Nat) (fty : CTy) : PCMFnSpec where
  paramTys := fn.params.map (·.ty)
  retTy := fn.retTy
  ghost := BlockId × Nat × Val
  pre g args := ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + foff < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + foff) q8 fty g.2.2
  post g _ rv := ⌜rv = g.2.2 ∧ PCMRetCanon fn.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + foff) q8 fty g.2.2
  preOS _ _ _ := True
  postOS _ _ os _ os' := os' = os

theorem connReadPath_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fn : FnDef} {pTy fty : CTy} {f0 : String} {rest : List String} {foff : Nat} {sk : ScalarKind}
    (hparams : fn.params = [⟨"conn", pTy⟩])
    (hpUnqual : ∃ inner, pTy.unqual = .ptr inner ∧ inner.unqual = .structTy "ngtcp2_conn")
    (hretEq : fty.unqual = fn.retTy.unqual)
    (hskF : scalarKind? fty = some sk)
    (hretScal : fn.retTy.isIntLike = true ∨ fn.retTy.isPtr = true)
    (hbody : fn.body = .block [.returnStmt (some (memberChain (.arrow (.var "conn") f0) rest))])
    (hpath : structPath? prog.tags (.structTy "ngtcp2_conn") (f0 :: rest) = some (foff, fty)) :
    PCMBodyValid prog cfg ext n fn.name fn (connReadPathSpec prog.tags fn foff fty) := by
  intro args argVals g F m os env blks fs ctx k Φ _ hsPre _ hk
  rcases g with ⟨b, o, v⟩
  obtain ⟨⟨rfl, hlim⟩, _⟩ := hsPre.elim_pure_left
  have hpPtr : pTy.isPtr = true := by obtain ⟨_, hu, _⟩ := hpUnqual; unfold CTy.isPtr; rw [hu]
  refine with_ptr1_param hparams hpPtr rfl hsPre (fun bid mW hsW => ?_)
  rw [hbody]
  refine WP.of_det rfl (WP.of_det rfl ?_)
  have hlkP : (("conn", bid, pTy) :: (prog.fnStatics fn.name ++ prog.globalEnv)).lookup "conn" = some (bid, pTy) := by
    simp [List.lookup]
  have hnomodP : ModSet.conflicts [] bid 0 (sizeofTy prog.tags pTy) = false := rfl
  have hnomodF : ModSet.conflicts [] b (Int64.ofInt ((o + foff : Nat) : Int)) (sizeofTy prog.tags fty) = false := rfl
  have hsFlat : PCMSt mW (StackSlot prog.tags bid pTy (.ptr b (Int64.ofInt (o : Int))) ∗
      PointsTo prog.tags b (o + foff) q8 fty v ∗
      ⌜([.ptr b (Int64.ofInt (o : Int))] : List Val) = [.ptr b (Int64.ofInt (o : Int))] ∧ o + foff < ptrDiffLimit⌝) F :=
    hsW.conseq (psep_mono_right (psep_comm _ _).mp)
  refine WP.eval_arrowPath_rval hlkP hpUnqual hnomodP hnomodF hskF hsFlat hlim hpath (fun hcan => ?_)
  have hnv : fn.retTy.isVoid = false := by
    rcases hretScal with hint | hptr
    · unfold CTy.isIntLike at hint; unfold CTy.isVoid; cases hu : fn.retTy.unqual <;> simp [hu] at hint ⊢
    · unfold CTy.isPtr at hptr; unfold CTy.isVoid; cases hu : fn.retTy.unqual <;> simp [hu] at hptr ⊢
  have hskR : scalarKind? fn.retTy = some sk := by
    rw [← scalarKind?_unqual, ← hretEq, scalarKind?_unqual]; exact hskF
  have hrc : PCMRetCanon fn.retTy v := RetCanon.of_canon hnv hskR hcan
  have hcv := castVal_self_of_retCanon (m := mW) (hretScal.imp id Or.inl) hrc
  have hsFree := PCMSt.free_stackSlot hsW
  refine WP.return_val_pcm rfl hnv hcv rfl hsFree (fun hP => ?_)
  refine hk v _ os (hP.conseq (fun h hp => ?_)) rfl
  obtain ⟨h1, h2, hc, rfl, hPure, hPts⟩ := hp
  exact ⟨h1, h2, hc, rfl, ⟨⟨rfl, hrc⟩, by obtain ⟨_, rfl⟩ := hPure; rfl⟩, hPts⟩

theorem run_connReadPath {gb sb str eb prog env m0 os0 m os args} {c : FnContract Unit}
    {fn : FnDef} {pTy fty : CTy} {f0 : String} {rest : List String} {foff : Nat} {sk : ScalarKind}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (kept : GlobalsKept os0.errnoBlk m0 m)
    (hname : c.fnName = fn.name) (hnotVer : c.fnName ≠ "ngtcp2_version")
    (hretEq : c.retTy = fn.retTy)
    (hftyEq : fty.unqual = fn.retTy.unqual)
    (hskF : scalarKind? fty = some sk)
    (hretScal : fn.retTy.isIntLike = true ∨ fn.retTy.isPtr = true)
    (hvar : fn.variadic = false)
    (hf : prog.fns fn.name = some fn)
    (hp : prog.fnProtos fn.name = some (fn.retTy, fn.params.map (·.ty), false))
    (hparams : fn.params = [⟨"conn", pTy⟩])
    (hpUnqual : ∃ inner, pTy.unqual = .ptr inner ∧ inner.unqual = .structTy "ngtcp2_conn")
    (hbody : fn.body = .block [.returnStmt (some (memberChain (.arrow (.var "conn") f0) rest))])
    (hpath : structPath? baseProg.tags (.structTy "ngtcp2_conn") (f0 :: rest) = some (foff, fty))
    (hpre : ∃ p, args = [p] ∧ StructValid prog.tags m p "ngtcp2_conn")
    (hpostEq : ∀ (b : BlockId) (o : Nat) (v : Val) (m' : Mem), (m.blocks b).isSome →
      o + foff < ptrDiffLimit →
      Sem.readVal prog.tags m b (Int64.ofInt ((o + foff : Nat) : Int)) fty = some v →
      FramePreserved m m' (writes []) →
      PCMRetCanon fn.retTy v →
      c.post prog.tags (LibGlobals os0.errnoBlk m0) () m [.ptr b (Int64.ofInt (o : Int))] v m' ()) :
    SafetyOblig prog env m0 os0 c m os args := by
  have ⟨htags, _, _, _, _, _⟩ := init_prog_fields hi
  obtain ⟨p, rfl, hv⟩ := hpre
  have hpathP : structPath? prog.tags (.structTy "ngtcp2_conn") (f0 :: rest) = some (foff, fty) := htags ▸ hpath
  have hscalF : (fty.isIntLike || fty.isPtr) = true := by
    rcases hretScal with hint | hptr
    · have : fty.isIntLike = true := by unfold CTy.isIntLike at hint ⊢; rw [hftyEq]; exact hint
      simp [this]
    · have : fty.isPtr = true := by unfold CTy.isPtr at hptr ⊢; rw [hftyEq]; exact hptr
      simp [this]
  obtain ⟨b, o, blk, v, h1, rfl, hb, hlim, hrd, hpts, hlb⟩ := structValid_field_pointsTo hv hpathP hscalF
  have hpPtr : pTy.isPtr = true := by obtain ⟨_, hu, _⟩ := hpUnqual; unfold CTy.isPtr; rw [hu]
  have hnv : fn.retTy.isVoid = false := by
    rcases hretScal with hint | hptr
    · unfold CTy.isIntLike at hint; unfold CTy.isVoid; cases hu : fn.retTy.unqual <;> simp [hu] at hint ⊢
    · unfold CTy.isPtr at hptr; unfold CTy.isVoid; cases hu : fn.retTy.unqual <;> simp [hu] at hptr ⊢
  have hco : coerceCallArgs m (connReadPathSpec prog.tags fn foff fty).paramTys false
      ([.ptr b (Int64.ofInt (o : Int))].map (·, .void)) = some [.ptr b (Int64.ofInt (o : Int))] := by
    simpa [connReadPathSpec, hparams] using coerceCallArgs_ptr1 hpPtr (valHasCTy_ptr_of_isPtr hpPtr)
  have hlf : stmtOk (fun _ => false) fn.body = true := by
    rw [hbody]
    have hmc : ∀ (e : CExpr) (xs : List String), exprOk (fun _ => false) e = true →
        exprOk (fun _ => false) (memberChain e xs) = true := by
      intro e xs; induction xs generalizing e with
      | nil => intro h; exact h
      | cons _ tl ih => intro h; exact ih _ h
    simp [stmtOk, stmtsOk, hmc (.arrow (.var "conn") f0) rest rfl]
  have hValid : ∀ n, PCMFnValid prog strict noExt n fn.name (connReadPathSpec prog.tags fn foff fty) :=
    fnValid_of_body hf ⟨rfl, hvar.symm, rfl⟩
      (fun _ => connReadPath_body hparams hpUnqual hftyEq hskF hretScal hbody hpathP)
  have hsPts : PCMSt m (PointsTo prog.tags b (o + foff) q8 fty v ∗ pemp) (frameHalfPCM m (writes [])) :=
    (liveBounded_to_frameHalf (allowed := writes []) (by decide) (by decide) hpts hlb).conseq (psep_emp_right _).mpr
  have hsInit : PCMSt m ((connReadPathSpec prog.tags fn foff fty).pre (b, o, v) [.ptr b (Int64.ofInt (o : Int))] ∗ pemp)
      (frameHalfPCM m (writes [])) :=
    hsPts.conseq (psep_mono_left (psep_pure_intro_left ⟨rfl, hlim⟩ (Entails.refl _)))
  refine run_leaf_nonvoid_empty kept hname hnotVer hretEq hnv (hretScal.imp id Or.inl) hf hp rfl rfl
    hco hlf hValid hsInit trivial ?_
  intro rv m' os' hsPost _
  obtain ⟨⟨rfl, hrc⟩, _⟩ := (hsPost.drop_right).elim_pure_left
  exact ⟨hrc, fun hfr => hpostEq b o rv m' (by simp [hb]) hlim hrd hfr hrc⟩

/-! ### Template C: Flag Mask Non-Zero `return (conn->flags & maskU) != 0;` (2 base + 2 fwd = 4 APIs!) -/

def connFlagSpec (tags : TypeEnv) (fn : FnDef) (foff : Nat) : PCMFnSpec where
  paramTys := fn.params.map (·.ty)
  retTy := fn.retTy
  ghost := BlockId × Nat × Val
  pre g args := ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + foff < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + foff) q8 (connFieldTy "flags") g.2.2
  post g _ rv := ⌜PCMRetCanon fn.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + foff) q8 (connFieldTy "flags") g.2.2
  preOS _ _ _ := True
  postOS _ _ os _ os' := os' = os

theorem connFlagMaskNe0_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fn : FnDef} {pTy : CTy} {foff : Nat} {mVal : Int} {hm1 hz1 : LitSuffix} {hm2 hz2 : LitRadix}
    {hm3 hz3 : Option String}
    (hparams : fn.params = [⟨"conn", pTy⟩])
    (hpUnqual : ∃ inner, pTy.unqual = .ptr inner ∧ inner.unqual = .structTy "ngtcp2_conn")
    (hretI32 : fn.retTy = .int .i32)
    (hbody : fn.body = .block [.returnStmt (some (.binary .ne
      (.paren (.binary .bitAnd (.arrow (.var "conn") "flags") (.lit mVal .u32 hm1 hm2 hm3)))
      (.lit 0 .i32 hz1 hz2 hz3)))])
    (hpath : structPath? prog.tags (.structTy "ngtcp2_conn") ["flags"] = some (foff, connFieldTy "flags")) :
    PCMBodyValid prog cfg ext n fn.name fn (connFlagSpec prog.tags fn foff) := by
  intro args argVals g F m os env blks fs ctx k Φ _ hsPre _ hk
  rcases g with ⟨b, o, v⟩
  obtain ⟨⟨rfl, hlim⟩, _⟩ := hsPre.elim_pure_left
  have hpPtr : pTy.isPtr = true := by obtain ⟨_, hu, _⟩ := hpUnqual; unfold CTy.isPtr; rw [hu]
  refine with_ptr1_param hparams hpPtr rfl hsPre (fun bid mW hsW => ?_)
  rw [hbody]
  refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_))))
  have hlkP : (("conn", bid, pTy) :: (prog.fnStatics fn.name ++ prog.globalEnv)).lookup "conn" = some (bid, pTy) := by
    simp [List.lookup]
  have hnomodP : ModSet.conflicts [] bid 0 (sizeofTy prog.tags pTy) = false := rfl
  have hnomodF : ModSet.conflicts [] b (Int64.ofInt ((o + foff : Nat) : Int)) (sizeofTy prog.tags (connFieldTy "flags")) = false := rfl
  have hskF : scalarKind? (connFieldTy "flags") = some (.int .u32) := rfl
  have hsFlat : PCMSt mW (StackSlot prog.tags bid pTy (.ptr b (Int64.ofInt (o : Int))) ∗
      PointsTo prog.tags b (o + foff) q8 (connFieldTy "flags") v ∗
      ⌜([.ptr b (Int64.ofInt (o : Int))] : List Val) = [.ptr b (Int64.ofInt (o : Int))] ∧ o + foff < ptrDiffLimit⌝) F :=
    hsW.conseq (psep_mono_right (psep_comm _ _).mp)
  refine WP.eval_arrowPath_rval (rest := []) hlkP hpUnqual hnomodP hnomodF hskF hsFlat hlim hpath (fun hcan => ?_)
  cases hv : v with
  | «int» k bv =>
    simp only [hv, Canon] at hcan; subst hcan
    refine WP.of_det rfl (WP.of_det rfl ?_)
    let bvAnd : BitVec 32 := BitVec.ofInt 32 (bv.toNat : Int) &&& BitVec.ofInt 32 ((BitVec.ofInt 32 mVal).toNat : Int)
    refine WP.of_exprPure (m' := mW) (mods' := [])
      (es' := .ret (.rval (.int .u32 bvAnd) (.int .u32))
        [.binLhsF .ne (.lit 0 .i32 hz1 hz2 hz3)]) rfl ?_
    refine WP.of_det rfl (WP.of_det rfl ?_)
    let bNe : BitVec 32 := if cmpOrd .ne ((BitVec.ofInt 32 (bvAnd.toNat : Int)).toNat : Int)
        ((BitVec.ofInt 32 (BitVec.ofInt 32 0).toInt).toNat : Int) then 1 else 0
    refine WP.of_exprPure (m' := mW) (mods' := []) (es' := .ret (.rval (.int .i32 bNe) (.int .i32)) []) rfl ?_
    have hnv : fn.retTy.isVoid = false := by rw [hretI32]; rfl
    have hrc : PCMRetCanon fn.retTy (.int .i32 bNe) := by rw [hretI32]; rfl
    have hcv := castVal_self_of_retCanon (m := mW) (Or.inl (by rw [hretI32]; rfl)) hrc
    have hsFree := PCMSt.free_stackSlot hsW
    refine WP.return_val_pcm rfl hnv hcv rfl hsFree (fun hP => ?_)
    refine hk (.int .i32 bNe) _ os (hP.conseq (fun h hp => ?_)) rfl
    obtain ⟨h1, h2, hc, rfl, hPure, hPts⟩ := hp
    exact ⟨h1, h2, hc, rfl, ⟨hrc, by obtain ⟨_, rfl⟩ := hPure; rfl⟩, hPts⟩
  | _ => simp [hv, Canon] at hcan

/-! ### Template D: State Enum Comparison `return conn->state == ENUM;` (2 base + 2 fwd = 4 APIs!) -/

def connStateSpec (tags : TypeEnv) (fn : FnDef) (foff : Nat) : PCMFnSpec where
  paramTys := fn.params.map (·.ty)
  retTy := fn.retTy
  ghost := BlockId × Nat × Val
  pre g args := ⌜args = [.ptr g.1 (Int64.ofInt (g.2.1 : Int))] ∧ g.2.1 + foff < ptrDiffLimit⌝ ∗
    PointsTo tags g.1 (g.2.1 + foff) q8 (connFieldTy "state") g.2.2
  post g _ rv := ⌜PCMRetCanon fn.retTy rv⌝ ∗
    PointsTo tags g.1 (g.2.1 + foff) q8 (connFieldTy "state") g.2.2
  preOS _ _ _ := True
  postOS _ _ os _ os' := os' = os

theorem connStateEqEnum_body {prog : Prog} {cfg : PointerConfig} {ext : ExtHandler} {n : Nat}
    {fn : FnDef} {pTy : CTy} {foff : Nat} {enumName : String} {ev : Int}
    (hparams : fn.params = [⟨"conn", pTy⟩])
    (hpUnqual : ∃ inner, pTy.unqual = .ptr inner ∧ inner.unqual = .structTy "ngtcp2_conn")
    (hretI32 : fn.retTy = .int .i32)
    (hbody : fn.body = .block [.returnStmt (some (.binary .eq (.arrow (.var "conn") "state") (.var enumName)))])
    (hneConn : enumName ≠ "conn")
    (hgenv : (prog.fnStatics fn.name ++ prog.globalEnv).lookup enumName = none)
    (henum : enumConst? prog.tags enumName = some ev)
    (hpath : structPath? prog.tags (.structTy "ngtcp2_conn") ["state"] = some (foff, connFieldTy "state")) :
    PCMBodyValid prog cfg ext n fn.name fn (connStateSpec prog.tags fn foff) := by
  intro args argVals g F m os env blks fs ctx k Φ _ hsPre _ hk
  rcases g with ⟨b, o, v⟩
  obtain ⟨⟨rfl, hlim⟩, _⟩ := hsPre.elim_pure_left
  have hpPtr : pTy.isPtr = true := by obtain ⟨_, hu, _⟩ := hpUnqual; unfold CTy.isPtr; rw [hu]
  refine with_ptr1_param hparams hpPtr rfl hsPre (fun bid mW hsW => ?_)
  rw [hbody]
  refine WP.of_det rfl (WP.of_det rfl (WP.of_det rfl ?_))
  have hlkP : (("conn", bid, pTy) :: (prog.fnStatics fn.name ++ prog.globalEnv)).lookup "conn" = some (bid, pTy) := by
    simp [List.lookup]
  have hnomodP : ModSet.conflicts [] bid 0 (sizeofTy prog.tags pTy) = false := rfl
  have hnomodF : ModSet.conflicts [] b (Int64.ofInt ((o + foff : Nat) : Int)) (sizeofTy prog.tags (connFieldTy "state")) = false := rfl
  have hskF : scalarKind? (connFieldTy "state") = some (.int .u32) := rfl
  have hsFlat : PCMSt mW (StackSlot prog.tags bid pTy (.ptr b (Int64.ofInt (o : Int))) ∗
      PointsTo prog.tags b (o + foff) q8 (connFieldTy "state") v ∗
      ⌜([.ptr b (Int64.ofInt (o : Int))] : List Val) = [.ptr b (Int64.ofInt (o : Int))] ∧ o + foff < ptrDiffLimit⌝) F :=
    hsW.conseq (psep_mono_right (psep_comm _ _).mp)
  refine WP.eval_arrowPath_rval (rest := []) hlkP hpUnqual hnomodP hnomodF hskF hsFlat hlim hpath (fun hcan => ?_)
  cases hv : v with
  | «int» k bv =>
    simp only [hv, Canon] at hcan; subst hcan
    refine WP.of_det rfl ?_
    have henvE : (("conn", bid, pTy) :: (prog.fnStatics fn.name ++ prog.globalEnv)).lookup enumName = none := by
      simp only [List.lookup, beq_eq_false_iff_ne.mpr hneConn]; exact hgenv
    refine WP.var_enumConst henvE henum ?_
    let bEq : BitVec 32 := if cmpOrd .eq ((BitVec.ofInt 32 (bv.toNat : Int)).toNat : Int)
        ((BitVec.ofInt 32 (BitVec.ofInt 32 ev).toInt).toNat : Int) then 1 else 0
    refine WP.of_exprPure (m' := mW) (mods' := []) (es' := .ret (.rval (.int .i32 bEq) (.int .i32)) []) rfl ?_
    have hnv : fn.retTy.isVoid = false := by rw [hretI32]; rfl
    have hrc : PCMRetCanon fn.retTy (.int .i32 bEq) := by rw [hretI32]; rfl
    have hcv := castVal_self_of_retCanon (m := mW) (Or.inl (by rw [hretI32]; rfl)) hrc
    have hsFree := PCMSt.free_stackSlot hsW
    refine WP.return_val_pcm rfl hnv hcv rfl hsFree (fun hP => ?_)
    refine hk (.int .i32 bEq) _ os (hP.conseq (fun h hp => ?_)) rfl
    obtain ⟨h1, h2, hc, rfl, hPure, hPts⟩ := hp
    exact ⟨h1, h2, hc, rfl, ⟨hrc, by obtain ⟨_, rfl⟩ := hPure; rfl⟩, hPts⟩
  | _ => simp [hv, Canon] at hcan

/-! ### Generic 1-Arg Forwarding Wrapper Runner `run_connFwd1` (handles ALL 23 1-arg wrappers!) -/

theorem run_connFwd1 {gb sb str eb prog env m0 os0 m os args} {c : FnContract Unit}
    {fn fn2 : FnDef} {S2 : PCMFnSpec} {g : S2.ghost} {R : PProp}
    {p1Ty p2Ty : CTy}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (kept : GlobalsKept os0.errnoBlk m0 m)
    (hname : c.fnName = fn.name) (hnotVer : c.fnName ≠ "ngtcp2_version")
    (hretEq : c.retTy = fn.retTy) (hretNv : fn.retTy.isVoid = false)
    (hretScal : fn.retTy.isIntLike = true ∨ fn.retTy.isPtr = true)
    (hvar1 : fn.variadic = false)
    (hf1 : prog.fns fn.name = some fn)
    (hp1 : prog.fnProtos fn.name = some (fn.retTy, [p1Ty], false))
    (hparams1 : fn.params = [⟨"conn", p1Ty⟩])
    (hp1Ptr : p1Ty.isPtr = true)
    (hbody1 : fn.body = .block [.returnStmt (some (.call (.var fn2.name) [.var "conn"]))])
    (hneConn : fn2.name ≠ "conn")
    (hnotGlob : (["errno", "version", "mem_default", "pmtud_default_probes", "null_blk",
                  "server_default_available_versions"] : List String).all (· != fn2.name) = true)
    (hnotEnum : allEnumNames.all (· != fn2.name) = true)
    (hp2 : prog.fnProtos fn2.name = some (S2.retTy, S2.paramTys, false))
    (hS2var : S2.variadic = false)
    (hS2par : S2.paramTys = [p2Ty]) (hp2Ptr : p2Ty.isPtr = true)
    (hpostCan : ∀ g' args' rv h, S2.post g' args' rv h → PCMRetCanon fn.retTy rv)
    (hValid2 : ∀ n, PCMFnValid prog strict noExt n fn2.name S2)
    (hTerm2 : CalleeTerminates prog strict Libc.ExtStep fn2.name)
    (hargPtr : ∃ b o, args = [.ptr b o])
    (hsInit : PCMSt m (S2.pre g args ∗ R) (frameHalfPCM m (writes [])))
    (hpreOS : S2.preOS g args os)
    (hPost : ∀ rv m' os', PCMSt m' (S2.post g args rv ∗ R) (frameHalfPCM m (writes [])) →
      S2.postOS g args os rv os' →
      PCMRetCanon fn.retTy rv ∧
      (FramePreserved m m' (writes []) → c.post prog.tags (LibGlobals os0.errnoBlk m0) () m args rv m' ())) :
    SafetyOblig prog env m0 os0 c m os args := by
  have ⟨htags, _, _, _, _, hstat⟩ := init_prog_fields hi
  obtain ⟨b, o, rfl⟩ := hargPtr
  have hco : coerceCallArgs m (forward1Spec fn S2).paramTys false ([.ptr b o].map (·, .void)) = some [.ptr b o] := by
    simpa [forward1Spec, hparams1] using coerceCallArgs_ptr1 hp1Ptr (valHasCTy_ptr_of_isPtr hp1Ptr)
  have hgenv2 : prog.globalEnv.lookup fn2.name = none := init_globalEnv_lookup_none hi hnotGlob
  have henum2 : enumConst? prog.tags fn2.name = none := htags ▸ enumConst?_baseProg_none hnotEnum
  have hValid1 : ∀ n, PCMFnValid prog strict noExt n fn.name (forward1Spec fn S2) :=
    fnValid_of_body hf1 ⟨rfl, hvar1.symm, rfl⟩ (fun i =>
      forward1_body hparams1 hbody1 hS2var hp1Ptr hS2par hp2Ptr hretNv
        (hretScal.imp id Or.inl) hpostCan hneConn (by rw [hstat fn.name, List.nil_append]; exact hgenv2)
        henum2 hp2 (hValid2 i))
  let ok : String → Bool := fun s => s == fn2.name
  have hlf : stmtOk ok fn.body = true := by
    rw [hbody1]; simp [stmtOk, stmtsOk, exprOk, exprsOk, ok]
  have hparOk : ∀ p ∈ fn.params, ok p.name = false := by
    intro p hp; rw [hparams1] at hp; simp only [List.mem_singleton] at hp; subst hp
    exact beq_eq_false_iff_ne.mpr (Ne.symm hneConn)
  refine run_dag_nonvoid_empty (S := forward1Spec fn S2) ok kept hname hnotVer hretEq hretNv
    (hretScal.imp id Or.inl) hf1 (by simpa [forward1Spec, hparams1] using hp1) rfl rfl hco hlf hparOk
    (hstat fn.name)
    (fun f hf => by have := beq_iff_eq.mp hf; subst this; exact hgenv2)
    (fun f hf => by have := beq_iff_eq.mp hf; subst this; exact henum2)
    (fun f hf => by have heq : f = fn2.name := beq_iff_eq.mp hf; rw [heq]; exact @hTerm2)
    hValid1 hsInit hpreOS hPost

/-- Leaf `CalleeTerminates` helper for any `Conn` function with no internal calls. -/
theorem calleeTerminates_connLeaf {prog : Prog} {fn : FnDef}
    (hf : prog.fns fn.name = some fn) (hlf : stmtOk (fun _ => false) fn.body = true) :
    CalleeTerminates prog strict Libc.ExtStep fn.name :=
  calleeTerminates_internal (fun _ => false) hf hlf (fun _ _ => rfl)
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)

/-! ## 4. Proofs of All 38 Simple `ngtcp2_conn.c` Public APIs -/

private theorem framePreserved_structValid {tags : TypeEnv} {m m' : Mem} {p : Val} {st : String}
    (hv : StructValid tags m p st) (hfr : FramePreserved m m' (writes [])) :
    StructValid tags m' p st := by
  obtain ⟨⟨b, off, blk, rfl, hb, hin, hal, hsub⟩, hrd⟩ := hv
  have hb' : m'.blocks b = some blk := (hfr.1 b (by simp [hb]) (by simp [writes])).trans hb
  have hreadEq : ∀ (o : Int64) (fty : CTy), Sem.readVal tags m' b o fty = Sem.readVal tags m b o fty := by
    intro o fty; unfold Sem.readVal; cases ut : fty.unqual <;> simp [hb, hb', Mem.readBytes]
  refine ⟨⟨b, off, blk, rfl, hb', hin, hal, hsub⟩, ?_⟩
  intro b2 off2 hp2 path' foff' fty' hsp' hscal'
  injection hp2 with h1 h2; subst h1; subst h2
  rw [hreadEq]; exact hrd b off rfl path' foff' fty' hsp' hscal'

/-- Helper for all 7 sub-struct `&conn->...` forwarders (`foo` -> `foo2`). -/
private theorem run_connSubstructFwd {gb sb str eb prog env m0 os0 m os args} {c : FnContract Unit}
    {fn fn2 : FnDef} {p1Ty p2Ty subTy : CTy} {f0 subSt : String} {rest : List String} {foff : Nat}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (kept : GlobalsKept os0.errnoBlk m0 m)
    (hname : c.fnName = fn.name) (hnotVer : c.fnName ≠ "ngtcp2_version")
    (hretEq : c.retTy = fn.retTy) (hretPtr : fn.retTy.isPtr = true)
    (hret2Eq : fn2.retTy = fn.retTy)
    (hvar1 : fn.variadic = false) (hvar2 : fn2.variadic = false)
    (hf1 : prog.fns fn.name = some fn)
    (hp1 : prog.fnProtos fn.name = some (fn.retTy, [p1Ty], false))
    (hparams1 : fn.params = [⟨"conn", p1Ty⟩]) (hp1Ptr : p1Ty.isPtr = true)
    (hbody1 : fn.body = .block [.returnStmt (some (.call (.var fn2.name) [.var "conn"]))])
    (hneConn : fn2.name ≠ "conn")
    (hnotGlob : (["errno", "version", "mem_default", "pmtud_default_probes", "null_blk",
                  "server_default_available_versions"] : List String).all (· != fn2.name) = true)
    (hnotEnum : allEnumNames.all (· != fn2.name) = true)
    (hf2 : prog.fns fn2.name = some fn2)
    (hp2 : prog.fnProtos fn2.name = some (fn2.retTy, [p2Ty], false))
    (hparams2 : fn2.params = [⟨"conn", p2Ty⟩])
    (hp2Unqual : ∃ inner, p2Ty.unqual = .ptr inner ∧ inner.unqual = .structTy "ngtcp2_conn")
    (hbody2 : fn2.body = .block [.returnStmt (some (.addrOf (memberChain (.arrow (.var "conn") f0) rest)))])
    (hpath : structPath? baseProg.tags (.structTy "ngtcp2_conn") (f0 :: rest) = some (foff, subTy))
    (hsubU : subTy.unqual = .structTy subSt)
    (hpre : ∃ p, args = [p] ∧ StructValid prog.tags m p "ngtcp2_conn")
    (hpostEq : ∀ p rv m', StructValid prog.tags m' rv subSt →
      c.post prog.tags (LibGlobals os0.errnoBlk m0) () m [p] rv m' ()) :
    SafetyOblig prog env m0 os0 c m os args := by
  have ⟨htags, _, _, _, _, _⟩ := init_prog_fields hi
  obtain ⟨p, rfl, hv⟩ := hpre
  have hpathP := htags ▸ hpath
  obtain ⟨b, o, rfl, hlim, hvSub⟩ := StructValid_substruct hv hpathP hsubU
  have hp2Ptr : p2Ty.isPtr = true := by obtain ⟨_, hu, _⟩ := hp2Unqual; unfold CTy.isPtr; rw [hu]
  have hret2Ptr : fn2.retTy.isPtr = true := hret2Eq ▸ hretPtr
  have hnv : fn.retTy.isVoid = false := by
    unfold CTy.isPtr at hretPtr; unfold CTy.isVoid; cases hu : fn.retTy.unqual <;> simp [hu] at hretPtr ⊢
  have hValid2 : ∀ n, PCMFnValid prog strict noExt n fn2.name (connAddrPathSpec fn2 foff) :=
    fnValid_of_body hf2 ⟨rfl, hvar2.symm, rfl⟩ (fun _ => connAddrPath_body hparams2 hp2Unqual hret2Ptr hbody2 hpathP)
  have hlf2 : stmtOk (fun _ => false) fn2.body = true := by
    rw [hbody2]
    have hmc : ∀ (e : CExpr) (xs : List String), exprOk (fun _ => false) e = true →
        exprOk (fun _ => false) (memberChain e xs) = true := by
      intro e xs; induction xs generalizing e with
      | nil => intro h; exact h
      | cons _ tl ih => intro h; exact ih _ h
    simp [stmtOk, stmtsOk, exprOk, hmc (.arrow (.var "conn") f0) rest rfl]
  have hsInit : PCMSt m ((connAddrPathSpec fn2 foff).pre (b, o) [.ptr b (Int64.ofInt (o : Int))] ∗ pemp)
      (frameHalfPCM m (writes [])) :=
    (of_frameHalf_emp m (writes [])).conseq ((psep_emp_right _).mpr.trans (psep_mono_left (fun _ he => ⟨⟨rfl, hlim⟩, he⟩)))
  refine run_connFwd1 (S2 := connAddrPathSpec fn2 foff) (g := (b, o)) (R := pemp)
    hi kept hname hnotVer hretEq hnv (Or.inr hretPtr) hvar1 hf1 hp1 hparams1 hp1Ptr hbody1
    hneConn hnotGlob hnotEnum (by simpa [connAddrPathSpec, hparams2] using hp2) rfl
    (by simp [connAddrPathSpec, hparams2]) hp2Ptr
    (fun _ _ rv _ hP => by
      obtain ⟨rfl, _⟩ := hP
      have hskR : scalarKind? fn.retTy = some .ptr := by
        rw [← scalarKind?_unqual]; unfold CTy.isPtr at hretPtr; cases hu : fn.retTy.unqual <;> simp [hu] at hretPtr ⊢; rfl
      exact RetCanon.of_canon hnv hskR trivial)
    hValid2 (calleeTerminates_connLeaf hf2 hlf2) ⟨b, _, rfl⟩ hsInit trivial ?_
  intro rv m' os' hsPost _
  obtain ⟨rfl, _⟩ := (hsPost.drop_right).elim_pure_only
  have hskR : scalarKind? fn.retTy = some .ptr := by
    rw [← scalarKind?_unqual]; unfold CTy.isPtr at hretPtr; cases hu : fn.retTy.unqual <;> simp [hu] at hretPtr ⊢; rfl
  refine ⟨RetCanon.of_canon hnv hskR trivial,
    fun hfr => hpostEq _ _ m' (framePreserved_structValid hvSub hfr)⟩

/-- Helper for all 7 direct field-getter forwarders (`foo` -> `foo2`). -/
private theorem run_connReadFwd {gb sb str eb prog env m0 os0 m os args} {c : FnContract Unit}
    {fn fn2 : FnDef} {p1Ty p2Ty fty : CTy} {f0 : String} {rest : List String} {foff : Nat} {sk : ScalarKind}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (kept : GlobalsKept os0.errnoBlk m0 m)
    (hname : c.fnName = fn.name) (hnotVer : c.fnName ≠ "ngtcp2_version")
    (hretEq : c.retTy = fn.retTy) (hretScal : fn.retTy.isIntLike = true ∨ fn.retTy.isPtr = true)
    (hret2Eq : fn2.retTy = fn.retTy)
    (hftyEq : fty.unqual = fn2.retTy.unqual) (hskF : scalarKind? fty = some sk)
    (hvar1 : fn.variadic = false) (hvar2 : fn2.variadic = false)
    (hf1 : prog.fns fn.name = some fn)
    (hp1 : prog.fnProtos fn.name = some (fn.retTy, [p1Ty], false))
    (hparams1 : fn.params = [⟨"conn", p1Ty⟩]) (hp1Ptr : p1Ty.isPtr = true)
    (hbody1 : fn.body = .block [.returnStmt (some (.call (.var fn2.name) [.var "conn"]))])
    (hneConn : fn2.name ≠ "conn")
    (hnotGlob : (["errno", "version", "mem_default", "pmtud_default_probes", "null_blk",
                  "server_default_available_versions"] : List String).all (· != fn2.name) = true)
    (hnotEnum : allEnumNames.all (· != fn2.name) = true)
    (hf2 : prog.fns fn2.name = some fn2)
    (hp2 : prog.fnProtos fn2.name = some (fn2.retTy, [p2Ty], false))
    (hparams2 : fn2.params = [⟨"conn", p2Ty⟩])
    (hp2Unqual : ∃ inner, p2Ty.unqual = .ptr inner ∧ inner.unqual = .structTy "ngtcp2_conn")
    (hbody2 : fn2.body = .block [.returnStmt (some (memberChain (.arrow (.var "conn") f0) rest))])
    (hpath : structPath? baseProg.tags (.structTy "ngtcp2_conn") (f0 :: rest) = some (foff, fty))
    (hpre : ∃ p, args = [p] ∧ StructValid prog.tags m p "ngtcp2_conn")
    (hpostEq : ∀ (b : BlockId) (o : Nat) (v : Val) (m' : Mem), (m.blocks b).isSome →
      o + foff < ptrDiffLimit →
      Sem.readVal prog.tags m b (Int64.ofInt ((o + foff : Nat) : Int)) fty = some v →
      FramePreserved m m' (writes []) →
      PCMRetCanon fn.retTy v →
      c.post prog.tags (LibGlobals os0.errnoBlk m0) () m [.ptr b (Int64.ofInt (o : Int))] v m' ()) :
    SafetyOblig prog env m0 os0 c m os args := by
  have ⟨htags, _, _, _, _, _⟩ := init_prog_fields hi
  obtain ⟨p, rfl, hv⟩ := hpre
  have hpathP := htags ▸ hpath
  have hret2Scal : fn2.retTy.isIntLike = true ∨ fn2.retTy.isPtr = true := hret2Eq ▸ hretScal
  have hscalF : (fty.isIntLike || fty.isPtr) = true := by
    rcases hret2Scal with hint | hptr
    · have : fty.isIntLike = true := by unfold CTy.isIntLike at hint ⊢; rw [hftyEq]; exact hint
      simp [this]
    · have : fty.isPtr = true := by unfold CTy.isPtr at hptr ⊢; rw [hftyEq]; exact hptr
      simp [this]
  obtain ⟨b, o, blk, v, h1, rfl, hb, hlim, hrd, hpts, hlb⟩ := structValid_field_pointsTo hv hpathP hscalF
  have hp2Ptr : p2Ty.isPtr = true := by obtain ⟨_, hu, _⟩ := hp2Unqual; unfold CTy.isPtr; rw [hu]
  have hnv : fn.retTy.isVoid = false := by
    rcases hretScal with hint | hptr
    · unfold CTy.isIntLike at hint; unfold CTy.isVoid; cases hu : fn.retTy.unqual <;> simp [hu] at hint ⊢
    · unfold CTy.isPtr at hptr; unfold CTy.isVoid; cases hu : fn.retTy.unqual <;> simp [hu] at hptr ⊢
  have hValid2 : ∀ n, PCMFnValid prog strict noExt n fn2.name (connReadPathSpec prog.tags fn2 foff fty) :=
    fnValid_of_body hf2 ⟨rfl, hvar2.symm, rfl⟩
      (fun _ => connReadPath_body hparams2 hp2Unqual hftyEq hskF hret2Scal hbody2 hpathP)
  have hlf2 : stmtOk (fun _ => false) fn2.body = true := by
    rw [hbody2]
    have hmc : ∀ (e : CExpr) (xs : List String), exprOk (fun _ => false) e = true →
        exprOk (fun _ => false) (memberChain e xs) = true := by
      intro e xs; induction xs generalizing e with
      | nil => intro h; exact h
      | cons _ tl ih => intro h; exact ih _ h
    simp [stmtOk, stmtsOk, hmc (.arrow (.var "conn") f0) rest rfl]
  have hsPts : PCMSt m (PointsTo prog.tags b (o + foff) q8 fty v ∗ pemp) (frameHalfPCM m (writes [])) :=
    (liveBounded_to_frameHalf (allowed := writes []) (by decide) (by decide) hpts hlb).conseq (psep_emp_right _).mpr
  have hsInit : PCMSt m ((connReadPathSpec prog.tags fn2 foff fty).pre (b, o, v) [.ptr b (Int64.ofInt (o : Int))] ∗ pemp)
      (frameHalfPCM m (writes [])) :=
    hsPts.conseq (psep_mono_left (psep_pure_intro_left ⟨rfl, hlim⟩ (Entails.refl _)))
  refine run_connFwd1 (S2 := connReadPathSpec prog.tags fn2 foff fty) (g := (b, o, v)) (R := pemp)
    hi kept hname hnotVer hretEq hnv hretScal hvar1 hf1 hp1 hparams1 hp1Ptr hbody1
    hneConn hnotGlob hnotEnum (by simpa [connReadPathSpec, hparams2] using hp2) rfl
    (by simp [connReadPathSpec, hparams2]) hp2Ptr
    (fun _ _ rv _ hP => by obtain ⟨_, _, _, _, ⟨⟨_, hrc⟩, _⟩, _⟩ := hP; exact hret2Eq ▸ hrc)
    hValid2 (calleeTerminates_connLeaf hf2 hlf2) ⟨b, _, rfl⟩ hsInit trivial ?_
  intro rv m' os' hsPost _
  obtain ⟨⟨rfl, hrc⟩, _⟩ := (hsPost.drop_right).elim_pure_left
  exact ⟨hret2Eq ▸ hrc, fun hfr => hpostEq b o rv m' (by simp [hb]) hlim hrd hfr (hret2Eq ▸ hrc)⟩

/-! ### Now Dispatch ALL 38 Simple `ngtcp2_conn.c` APIs in ~5 Lines Each! -/

private theorem conn_substruct_calls {gb sb str eb prog env m0 os0 m os args} {c : FnContract Unit}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (kept : GlobalsKept os0.errnoBlk m0 m)
    (hc : c = Conn.ngtcp2_conn_get_local_transport_params_contract ∨
          c = Conn.ngtcp2_conn_get_local_transport_params2_contract ∨
          c = Conn.ngtcp2_conn_get_dcid_contract ∨
          c = Conn.ngtcp2_conn_get_dcid2_contract ∨
          c = Conn.ngtcp2_conn_get_client_initial_dcid_contract ∨
          c = Conn.ngtcp2_conn_get_client_initial_dcid2_contract ∨
          c = Conn.ngtcp2_conn_get_path_contract ∨
          c = Conn.ngtcp2_conn_get_path2_contract ∨
          c = Conn.ngtcp2_conn_get_crypto_ctx_contract ∨
          c = Conn.ngtcp2_conn_get_crypto_ctx2_contract ∨
          c = Conn.ngtcp2_conn_get_0rtt_crypto_ctx_contract ∨
          c = Conn.ngtcp2_conn_get_0rtt_crypto_ctx2_contract ∨
          c = Conn.ngtcp2_conn_get_ccerr_contract ∨
          c = Conn.ngtcp2_conn_get_ccerr2_contract)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    SafetyOblig prog env m0 os0 c m os args := by
  have ⟨_, hfns, hprotos, _, _, _⟩ := init_prog_fields hi
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- ngtcp2_conn_get_local_transport_params
    obtain ⟨foff, hsp⟩ := sp_local_tp
    exact run_connSubstructFwd (fn := Conn.sourceTU_fn_ngtcp2_conn_get_local_transport_params) (fn2 := Conn.sourceTU_fn_ngtcp2_conn_get_local_transport_params2) hi kept rfl (by decide) rfl rfl rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl rfl (by decide) (by decide) (by decide)
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp rfl
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ h => h)
  · -- ngtcp2_conn_get_local_transport_params2
    obtain ⟨foff, hsp⟩ := sp_local_tp
    exact run_connSubstruct (fn := Conn.sourceTU_fn_ngtcp2_conn_get_local_transport_params2) hi kept rfl (by decide) rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp rfl
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ h => h)
  · -- ngtcp2_conn_get_dcid
    obtain ⟨foff, hsp⟩ := sp_dcid_current_cid
    exact run_connSubstructFwd (fn := Conn.sourceTU_fn_ngtcp2_conn_get_dcid) (fn2 := Conn.sourceTU_fn_ngtcp2_conn_get_dcid2) hi kept rfl (by decide) rfl rfl rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl rfl (by decide) (by decide) (by decide)
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp rfl
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ h => h)
  · -- ngtcp2_conn_get_dcid2
    obtain ⟨foff, hsp⟩ := sp_dcid_current_cid
    exact run_connSubstruct (fn := Conn.sourceTU_fn_ngtcp2_conn_get_dcid2) hi kept rfl (by decide) rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp rfl
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ h => h)
  · -- ngtcp2_conn_get_client_initial_dcid
    obtain ⟨foff, hsp⟩ := sp_rcid
    exact run_connSubstructFwd (fn := Conn.sourceTU_fn_ngtcp2_conn_get_client_initial_dcid) (fn2 := Conn.sourceTU_fn_ngtcp2_conn_get_client_initial_dcid2) hi kept rfl (by decide) rfl rfl rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl rfl (by decide) (by decide) (by decide)
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp rfl
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ h => h)
  · -- ngtcp2_conn_get_client_initial_dcid2
    obtain ⟨foff, hsp⟩ := sp_rcid
    exact run_connSubstruct (fn := Conn.sourceTU_fn_ngtcp2_conn_get_client_initial_dcid2) hi kept rfl (by decide) rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp rfl
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ h => h)
  · -- ngtcp2_conn_get_path
    obtain ⟨foff, hsp⟩ := sp_dcid_current_ps_path
    exact run_connSubstructFwd (fn := Conn.sourceTU_fn_ngtcp2_conn_get_path) (fn2 := Conn.sourceTU_fn_ngtcp2_conn_get_path2) hi kept rfl (by decide) rfl rfl rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl rfl (by decide) (by decide) (by decide)
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp rfl
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ h => h)
  · -- ngtcp2_conn_get_path2
    obtain ⟨foff, hsp⟩ := sp_dcid_current_ps_path
    exact run_connSubstruct (fn := Conn.sourceTU_fn_ngtcp2_conn_get_path2) hi kept rfl (by decide) rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp rfl
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ h => h)
  · -- ngtcp2_conn_get_crypto_ctx
    obtain ⟨foff, hsp⟩ := sp_pktns_crypto_ctx
    exact run_connSubstructFwd (fn := Conn.sourceTU_fn_ngtcp2_conn_get_crypto_ctx) (fn2 := Conn.sourceTU_fn_ngtcp2_conn_get_crypto_ctx2) hi kept rfl (by decide) rfl rfl rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl rfl (by decide) (by decide) (by decide)
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp rfl
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ h => h)
  · -- ngtcp2_conn_get_crypto_ctx2
    obtain ⟨foff, hsp⟩ := sp_pktns_crypto_ctx
    exact run_connSubstruct (fn := Conn.sourceTU_fn_ngtcp2_conn_get_crypto_ctx2) hi kept rfl (by decide) rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp rfl
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ h => h)
  · -- ngtcp2_conn_get_0rtt_crypto_ctx
    obtain ⟨foff, hsp⟩ := sp_early_ctx
    exact run_connSubstructFwd (fn := Conn.sourceTU_fn_ngtcp2_conn_get_0rtt_crypto_ctx) (fn2 := Conn.sourceTU_fn_ngtcp2_conn_get_0rtt_crypto_ctx2) hi kept rfl (by decide) rfl rfl rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl rfl (by decide) (by decide) (by decide)
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp rfl
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ h => h)
  · -- ngtcp2_conn_get_0rtt_crypto_ctx2
    obtain ⟨foff, hsp⟩ := sp_early_ctx
    exact run_connSubstruct (fn := Conn.sourceTU_fn_ngtcp2_conn_get_0rtt_crypto_ctx2) hi kept rfl (by decide) rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp rfl
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ h => h)
  · -- ngtcp2_conn_get_ccerr
    obtain ⟨foff, hsp⟩ := sp_rx_ccerr
    exact run_connSubstructFwd (fn := Conn.sourceTU_fn_ngtcp2_conn_get_ccerr) (fn2 := Conn.sourceTU_fn_ngtcp2_conn_get_ccerr2) hi kept rfl (by decide) rfl rfl rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl rfl (by decide) (by decide) (by decide)
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp rfl
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ h => h)
  · -- ngtcp2_conn_get_ccerr2
    obtain ⟨foff, hsp⟩ := sp_rx_ccerr
    exact run_connSubstruct (fn := Conn.sourceTU_fn_ngtcp2_conn_get_ccerr2) hi kept rfl (by decide) rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp rfl
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ h => h)

private theorem conn_read_calls {gb sb str eb prog env m0 os0 m os args} {c : FnContract Unit}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (kept : GlobalsKept os0.errnoBlk m0 m)
    (hc : c = Conn.ngtcp2_conn_loss_detection_expiry_contract ∨
          c = Conn.ngtcp2_conn_get_client_chosen_version_contract ∨
          c = Conn.ngtcp2_conn_get_client_chosen_version2_contract ∨
          c = Conn.ngtcp2_conn_get_negotiated_version_contract ∨
          c = Conn.ngtcp2_conn_get_negotiated_version2_contract ∨
          c = Conn.ngtcp2_conn_get_max_tx_udp_payload_size_contract ∨
          c = Conn.ngtcp2_conn_get_max_tx_udp_payload_size2_contract ∨
          c = Conn.ngtcp2_conn_get_tls_native_handle_contract ∨
          c = Conn.ngtcp2_conn_get_tls_native_handle2_contract ∨
          c = Conn.ngtcp2_conn_get_tls_error_contract ∨
          c = Conn.ngtcp2_conn_get_tls_error2_contract ∨
          c = Conn.ngtcp2_conn_get_tls_alert_contract ∨
          c = Conn.ngtcp2_conn_get_tls_alert2_contract ∨
          c = Conn.ngtcp2_conn_is_server_contract ∨
          c = Conn.ngtcp2_conn_is_server2_contract ∨
          c = Conn.ngtcp2_conn_get_timestamp_contract)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    SafetyOblig prog env m0 os0 c m os args := by
  have ⟨htags, hfns, hprotos, _, _, _⟩ := init_prog_fields hi
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- ngtcp2_conn_loss_detection_expiry
    obtain ⟨foff, hsp⟩ := sp_cstat_ldt
    exact run_connReadPath (fn := Conn.sourceTU_fn_ngtcp2_conn_loss_detection_expiry) hi kept rfl (by decide) rfl rfl rfl (Or.inl rfl) rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ _ _ _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- ngtcp2_conn_get_client_chosen_version
    obtain ⟨foff, hsp⟩ := sp_client_chosen_version
    exact run_connReadFwd (fn := Conn.sourceTU_fn_ngtcp2_conn_get_client_chosen_version) (fn2 := Conn.sourceTU_fn_ngtcp2_conn_get_client_chosen_version2) hi kept rfl (by decide) rfl (Or.inl rfl) rfl rfl rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl rfl (by decide) (by decide) (by decide)
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ _ _ _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- ngtcp2_conn_get_client_chosen_version2
    obtain ⟨foff, hsp⟩ := sp_client_chosen_version
    exact run_connReadPath (fn := Conn.sourceTU_fn_ngtcp2_conn_get_client_chosen_version2) hi kept rfl (by decide) rfl rfl rfl (Or.inl rfl) rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ _ _ _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- ngtcp2_conn_get_negotiated_version
    obtain ⟨foff, hsp⟩ := sp_negotiated_version
    exact run_connReadFwd (fn := Conn.sourceTU_fn_ngtcp2_conn_get_negotiated_version) (fn2 := Conn.sourceTU_fn_ngtcp2_conn_get_negotiated_version2) hi kept rfl (by decide) rfl (Or.inl rfl) rfl rfl rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl rfl (by decide) (by decide) (by decide)
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ _ _ _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- ngtcp2_conn_get_negotiated_version2
    obtain ⟨foff, hsp⟩ := sp_negotiated_version
    exact run_connReadPath (fn := Conn.sourceTU_fn_ngtcp2_conn_get_negotiated_version2) hi kept rfl (by decide) rfl rfl rfl (Or.inl rfl) rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ _ _ _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- ngtcp2_conn_get_max_tx_udp_payload_size
    obtain ⟨foff, hsp⟩ := sp_local_settings_max_tx
    exact run_connReadFwd (fn := Conn.sourceTU_fn_ngtcp2_conn_get_max_tx_udp_payload_size) (fn2 := Conn.sourceTU_fn_ngtcp2_conn_get_max_tx_udp_payload_size2) hi kept rfl (by decide) rfl (Or.inl rfl) rfl rfl rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl rfl (by decide) (by decide) (by decide)
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ _ _ _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- ngtcp2_conn_get_max_tx_udp_payload_size2
    obtain ⟨foff, hsp⟩ := sp_local_settings_max_tx
    exact run_connReadPath (fn := Conn.sourceTU_fn_ngtcp2_conn_get_max_tx_udp_payload_size2) hi kept rfl (by decide) rfl rfl rfl (Or.inl rfl) rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ _ _ _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- ngtcp2_conn_get_tls_native_handle
    obtain ⟨foff, hsp⟩ := sp_crypto_tls_native_handle
    exact run_connReadFwd (fn := Conn.sourceTU_fn_ngtcp2_conn_get_tls_native_handle) (fn2 := Conn.sourceTU_fn_ngtcp2_conn_get_tls_native_handle2) hi kept rfl (by decide) rfl (Or.inr rfl) rfl rfl rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl rfl (by decide) (by decide) (by decide)
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim)
      (fun b o v m' _ hlim hrd _ _ =>
        ⟨b, Int64.ofInt (o : Int), foff, _, rfl, htags ▸ hsp,
          by have hteq : anonFieldTy (connFieldTy "crypto") "tls_native_handle" = Conn.sourceTU_fn_ngtcp2_conn_get_tls_native_handle2.retTy := rfl; rw [hteq]; simpa [int64_ofNat_toInt (by omega : o < ptrDiffLimit)] using hrd⟩)
  · -- ngtcp2_conn_get_tls_native_handle2
    obtain ⟨foff, hsp⟩ := sp_crypto_tls_native_handle
    exact run_connReadPath (fn := Conn.sourceTU_fn_ngtcp2_conn_get_tls_native_handle2) hi kept rfl (by decide) rfl rfl rfl (Or.inr rfl) rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim)
      (fun b o v m' _ hlim hrd _ _ =>
        ⟨b, Int64.ofInt (o : Int), foff, _, rfl, htags ▸ hsp,
          by have hteq : anonFieldTy (connFieldTy "crypto") "tls_native_handle" = Conn.sourceTU_fn_ngtcp2_conn_get_tls_native_handle2.retTy := rfl; rw [hteq]; simpa [int64_ofNat_toInt (by omega : o < ptrDiffLimit)] using hrd⟩)
  · -- ngtcp2_conn_get_tls_error
    obtain ⟨foff, hsp⟩ := sp_crypto_tls_error
    exact run_connReadFwd (fn := Conn.sourceTU_fn_ngtcp2_conn_get_tls_error) (fn2 := Conn.sourceTU_fn_ngtcp2_conn_get_tls_error2) hi kept rfl (by decide) rfl (Or.inl rfl) rfl rfl rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl rfl (by decide) (by decide) (by decide)
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ _ _ _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- ngtcp2_conn_get_tls_error2
    obtain ⟨foff, hsp⟩ := sp_crypto_tls_error
    exact run_connReadPath (fn := Conn.sourceTU_fn_ngtcp2_conn_get_tls_error2) hi kept rfl (by decide) rfl rfl rfl (Or.inl rfl) rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ _ _ _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- ngtcp2_conn_get_tls_alert
    obtain ⟨foff, hsp⟩ := sp_crypto_tls_alert
    exact run_connReadFwd (fn := Conn.sourceTU_fn_ngtcp2_conn_get_tls_alert) (fn2 := Conn.sourceTU_fn_ngtcp2_conn_get_tls_alert2) hi kept rfl (by decide) rfl (Or.inl rfl) rfl rfl rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl rfl (by decide) (by decide) (by decide)
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ _ _ _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- ngtcp2_conn_get_tls_alert2
    obtain ⟨foff, hsp⟩ := sp_crypto_tls_alert
    exact run_connReadPath (fn := Conn.sourceTU_fn_ngtcp2_conn_get_tls_alert2) hi kept rfl (by decide) rfl rfl rfl (Or.inl rfl) rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ _ _ _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- ngtcp2_conn_is_server
    obtain ⟨foff, hsp⟩ := sp_server
    exact run_connReadFwd (fn := Conn.sourceTU_fn_ngtcp2_conn_is_server) (fn2 := Conn.sourceTU_fn_ngtcp2_conn_is_server2) hi kept rfl (by decide) rfl (Or.inl rfl) rfl rfl rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl rfl (by decide) (by decide) (by decide)
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ _ _ _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- ngtcp2_conn_is_server2
    obtain ⟨foff, hsp⟩ := sp_server
    exact run_connReadPath (fn := Conn.sourceTU_fn_ngtcp2_conn_is_server2) hi kept rfl (by decide) rfl rfl rfl (Or.inl rfl) rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ _ _ _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · -- ngtcp2_conn_get_timestamp
    obtain ⟨foff, hsp⟩ := sp_log_last_ts
    exact run_connReadPath (fn := Conn.sourceTU_fn_ngtcp2_conn_get_timestamp) hi kept rfl (by decide) rfl rfl rfl (Or.inl rfl) rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl ⟨_, rfl, rfl⟩ rfl hsp
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ _ _ _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)

private theorem conn_flag_state_calls {gb sb str eb prog env m0 os0 m os args} {c : FnContract Unit}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (kept : GlobalsKept os0.errnoBlk m0 m)
    (hc : c = Conn.ngtcp2_conn_in_closing_period_contract ∨
          c = Conn.ngtcp2_conn_in_closing_period2_contract ∨
          c = Conn.ngtcp2_conn_in_draining_period_contract ∨
          c = Conn.ngtcp2_conn_in_draining_period2_contract ∨
          c = Conn.ngtcp2_conn_get_tls_early_data_rejected_contract ∨
          c = Conn.ngtcp2_conn_get_tls_early_data_rejected2_contract ∨
          c = Conn.ngtcp2_conn_after_retry_contract ∨
          c = Conn.ngtcp2_conn_after_retry2_contract)
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    SafetyOblig prog env m0 os0 c m os args := by
  have ⟨htags, hfns, hprotos, _, _, hstat⟩ := init_prog_fields hi
  have runState : ∀ {args' : List Val} {fn : FnDef} {enumName : String} {ev : Int},
      c.fnName = fn.name → c.fnName ≠ "ngtcp2_version" → c.retTy = fn.retTy → fn.retTy = .int .i32 →
      fn.variadic = false →
      prog.fns fn.name = some fn →
      prog.fnProtos fn.name = some (fn.retTy, fn.params.map (·.ty), false) →
      fn.params = [⟨"conn", .ptr (.const_ (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn")))⟩] →
      fn.body = .block [.returnStmt (some (.binary .eq (.arrow (.var "conn") "state") (.var enumName)))] →
      enumName ≠ "conn" →
      (["errno", "version", "mem_default", "pmtud_default_probes", "null_blk",
        "server_default_available_versions"] : List String).all (· != enumName) = true →
      enumConst? baseProg.tags enumName = some ev →
      (∃ p, args' = [p] ∧ StructValid prog.tags m p "ngtcp2_conn") →
      (∀ p rv m', PCMRetCanon fn.retTy rv → c.post prog.tags (LibGlobals os0.errnoBlk m0) () m [p] rv m' ()) →
      SafetyOblig prog env m0 os0 c m os args' := by
    intro args' fn enumName ev hnm hnvC hrt hri hvar hf hp hpar hbd hne hng hev hpre' hpst
    obtain ⟨p, rfl, hv⟩ := hpre'
    obtain ⟨foff, hsp⟩ := sp_state
    obtain ⟨b, o, _, v, h1, rfl, _, hlim, _, hpts, hlb⟩ :=
      structValid_field_pointsTo hv (htags ▸ hsp) rfl
    have hco : coerceCallArgs m (connStateSpec prog.tags fn foff).paramTys false
        ([.ptr b (Int64.ofInt (o : Int))].map (·, .void)) = some [.ptr b (Int64.ofInt (o : Int))] := by
      simpa [connStateSpec, hpar] using coerceCallArgs_ptr1 (t := .ptr (.const_ (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn")))) rfl (valHasCTy_ptr_of_isPtr rfl)
    have hlf : stmtOk (fun _ => false) fn.body = true := by rw [hbd]; rfl
    have hValid : ∀ n, PCMFnValid prog strict noExt n fn.name (connStateSpec prog.tags fn foff) :=
      fnValid_of_body hf ⟨rfl, hvar.symm, rfl⟩ (fun _ => connStateEqEnum_body hpar ⟨_, rfl, rfl⟩ hri hbd hne
        (by rw [hstat fn.name, List.nil_append]; exact init_globalEnv_lookup_none hi hng)
        (htags ▸ hev) (htags ▸ hsp))
    have hsPts : PCMSt m (PointsTo prog.tags b (o + foff) q8 (connFieldTy "state") v ∗ pemp) (frameHalfPCM m (writes [])) :=
      (liveBounded_to_frameHalf (allowed := writes []) (by decide) (by decide) hpts hlb).conseq (psep_emp_right _).mpr
    have hsInit : PCMSt m ((connStateSpec prog.tags fn foff).pre (b, o, v) [.ptr b (Int64.ofInt (o : Int))] ∗ pemp)
        (frameHalfPCM m (writes [])) :=
      hsPts.conseq (psep_mono_left (psep_pure_intro_left ⟨rfl, hlim⟩ (Entails.refl _)))
    refine run_leaf_nonvoid_empty kept hnm hnvC hrt (by rw [hri]; rfl) (Or.inl (by rw [hri]; rfl))
      hf hp rfl rfl hco hlf hValid hsInit trivial ?_
    intro rv m' os' hsPost _
    obtain ⟨hrc, _⟩ := (hsPost.drop_right).elim_pure_left
    exact ⟨hrc, fun _ => hpst _ rv m' hrc⟩
  have runStateFwd : ∀ {args' : List Val} {fn fn2 : FnDef} {enumName : String} {ev : Int},
      c.fnName = fn.name → c.fnName ≠ "ngtcp2_version" → c.retTy = fn.retTy → fn.retTy = .int .i32 →
      fn2.retTy = .int .i32 → fn.variadic = false → fn2.variadic = false →
      prog.fns fn.name = some fn →
      prog.fnProtos fn.name = some (fn.retTy, [.ptr (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn"))], false) →
      fn.params = [⟨"conn", .ptr (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn"))⟩] →
      fn.body = .block [.returnStmt (some (.call (.var fn2.name) [.var "conn"]))] →
      fn2.name ≠ "conn" →
      (["errno", "version", "mem_default", "pmtud_default_probes", "null_blk",
        "server_default_available_versions"] : List String).all (· != fn2.name) = true →
      allEnumNames.all (· != fn2.name) = true →
      prog.fns fn2.name = some fn2 →
      prog.fnProtos fn2.name = some (fn2.retTy, [.ptr (.const_ (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn")))], false) →
      fn2.params = [⟨"conn", .ptr (.const_ (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn")))⟩] →
      fn2.body = .block [.returnStmt (some (.binary .eq (.arrow (.var "conn") "state") (.var enumName)))] →
      enumName ≠ "conn" →
      (["errno", "version", "mem_default", "pmtud_default_probes", "null_blk",
        "server_default_available_versions"] : List String).all (· != enumName) = true →
      enumConst? baseProg.tags enumName = some ev →
      (∃ p, args' = [p] ∧ StructValid prog.tags m p "ngtcp2_conn") →
      (∀ p rv m', PCMRetCanon fn.retTy rv → c.post prog.tags (LibGlobals os0.errnoBlk m0) () m [p] rv m' ()) →
      SafetyOblig prog env m0 os0 c m os args' := by
    intro args' fn fn2 enumName ev hnm hnvC hrt hri hri2 hvar1 hvar2 hf1 hp1 hpar1 hbd1 hne1 hng1 hne1e
      hf2 hp2 hpar2 hbd2 hneE hngE hev hpre' hpst
    obtain ⟨p, rfl, hv⟩ := hpre'
    obtain ⟨foff, hsp⟩ := sp_state
    obtain ⟨b, o, _, v, h1, rfl, _, hlim, _, hpts, hlb⟩ :=
      structValid_field_pointsTo hv (htags ▸ hsp) rfl
    have hValid2 : ∀ n, PCMFnValid prog strict noExt n fn2.name (connStateSpec prog.tags fn2 foff) :=
      fnValid_of_body hf2 ⟨rfl, hvar2.symm, rfl⟩ (fun _ => connStateEqEnum_body hpar2 ⟨_, rfl, rfl⟩ hri2 hbd2 hneE
        (by rw [hstat fn2.name, List.nil_append]; exact init_globalEnv_lookup_none hi hngE)
        (htags ▸ hev) (htags ▸ hsp))
    have hlf2 : stmtOk (fun _ => false) fn2.body = true := by rw [hbd2]; rfl
    have hsPts : PCMSt m (PointsTo prog.tags b (o + foff) q8 (connFieldTy "state") v ∗ pemp) (frameHalfPCM m (writes [])) :=
      (liveBounded_to_frameHalf (allowed := writes []) (by decide) (by decide) hpts hlb).conseq (psep_emp_right _).mpr
    have hsInit : PCMSt m ((connStateSpec prog.tags fn2 foff).pre (b, o, v) [.ptr b (Int64.ofInt (o : Int))] ∗ pemp)
        (frameHalfPCM m (writes [])) :=
      hsPts.conseq (psep_mono_left (psep_pure_intro_left ⟨rfl, hlim⟩ (Entails.refl _)))
    refine run_connFwd1 (S2 := connStateSpec prog.tags fn2 foff) (p2Ty := .ptr (.const_ (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn")))) (g := (b, o, v)) (R := pemp)
      hi kept hnm hnvC hrt (by rw [hri]; rfl) (Or.inl (by rw [hri]; rfl)) hvar1 hf1 hp1 hpar1 rfl hbd1
      hne1 hng1 hne1e (by simpa [connStateSpec, hpar2] using hp2) rfl
      (by simp [connStateSpec, hpar2]) rfl
      (fun _ _ rv _ hP => by obtain ⟨_, _, _, _, ⟨hrc, _⟩, _⟩ := hP; exact (by rw [hri, ← hri2]; exact hrc))
      hValid2 (calleeTerminates_connLeaf hf2 hlf2) ⟨b, _, rfl⟩ hsInit trivial ?_
    intro rv m' os' hsPost _
    obtain ⟨hrc, _⟩ := (hsPost.drop_right).elim_pure_left
    exact ⟨by rw [hri, ← hri2]; exact hrc, fun _ => hpst _ rv m' (by rw [hri, ← hri2]; exact hrc)⟩
  have runFlag : ∀ {args' : List Val} {fn : FnDef} {mVal : Int} {hm1 hz1 : LitSuffix} {hm2 hz2 : LitRadix} {hm3 hz3 : Option String},
      c.fnName = fn.name → c.fnName ≠ "ngtcp2_version" → c.retTy = fn.retTy → fn.retTy = .int .i32 →
      fn.variadic = false →
      prog.fns fn.name = some fn →
      prog.fnProtos fn.name = some (fn.retTy, fn.params.map (·.ty), false) →
      fn.params = [⟨"conn", .ptr (.const_ (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn")))⟩] →
      fn.body = .block [.returnStmt (some (.binary .ne
        (.paren (.binary .bitAnd (.arrow (.var "conn") "flags") (.lit mVal .u32 hm1 hm2 hm3)))
        (.lit 0 .i32 hz1 hz2 hz3)))] →
      (∃ p, args' = [p] ∧ StructValid prog.tags m p "ngtcp2_conn") →
      (∀ p rv m', PCMRetCanon fn.retTy rv → c.post prog.tags (LibGlobals os0.errnoBlk m0) () m [p] rv m' ()) →
      SafetyOblig prog env m0 os0 c m os args' := by
    intro args' fn mVal hm1 hz1 hm2 hz2 hm3 hz3 hnm hnvC hrt hri hvar hf hp hpar hbd hpre' hpst
    obtain ⟨p, rfl, hv⟩ := hpre'
    obtain ⟨foff, hsp⟩ := sp_flags
    obtain ⟨b, o, _, v, h1, rfl, _, hlim, _, hpts, hlb⟩ :=
      structValid_field_pointsTo hv (htags ▸ hsp) rfl
    have hco : coerceCallArgs m (connFlagSpec prog.tags fn foff).paramTys false
        ([.ptr b (Int64.ofInt (o : Int))].map (·, .void)) = some [.ptr b (Int64.ofInt (o : Int))] := by
      simpa [connFlagSpec, hpar] using coerceCallArgs_ptr1 (t := .ptr (.const_ (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn")))) rfl (valHasCTy_ptr_of_isPtr rfl)
    have hlf : stmtOk (fun _ => false) fn.body = true := by rw [hbd]; rfl
    have hValid : ∀ n, PCMFnValid prog strict noExt n fn.name (connFlagSpec prog.tags fn foff) :=
      fnValid_of_body hf ⟨rfl, hvar.symm, rfl⟩ (fun _ => connFlagMaskNe0_body hpar ⟨_, rfl, rfl⟩ hri hbd (htags ▸ hsp))
    have hsPts : PCMSt m (PointsTo prog.tags b (o + foff) q8 (connFieldTy "flags") v ∗ pemp) (frameHalfPCM m (writes [])) :=
      (liveBounded_to_frameHalf (allowed := writes []) (by decide) (by decide) hpts hlb).conseq (psep_emp_right _).mpr
    have hsInit : PCMSt m ((connFlagSpec prog.tags fn foff).pre (b, o, v) [.ptr b (Int64.ofInt (o : Int))] ∗ pemp)
        (frameHalfPCM m (writes [])) :=
      hsPts.conseq (psep_mono_left (psep_pure_intro_left ⟨rfl, hlim⟩ (Entails.refl _)))
    refine run_leaf_nonvoid_empty kept hnm hnvC hrt (by rw [hri]; rfl) (Or.inl (by rw [hri]; rfl))
      hf hp rfl rfl hco hlf hValid hsInit trivial ?_
    intro rv m' os' hsPost _
    obtain ⟨hrc, _⟩ := (hsPost.drop_right).elim_pure_left
    exact ⟨hrc, fun _ => hpst _ rv m' hrc⟩
  have runFlagFwd : ∀ {args' : List Val} {fn fn2 : FnDef} {mVal : Int} {hm1 hz1 : LitSuffix} {hm2 hz2 : LitRadix} {hm3 hz3 : Option String},
      c.fnName = fn.name → c.fnName ≠ "ngtcp2_version" → c.retTy = fn.retTy → fn.retTy = .int .i32 →
      fn2.retTy = .int .i32 → fn.variadic = false → fn2.variadic = false →
      prog.fns fn.name = some fn →
      prog.fnProtos fn.name = some (fn.retTy, [.ptr (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn"))], false) →
      fn.params = [⟨"conn", .ptr (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn"))⟩] →
      fn.body = .block [.returnStmt (some (.call (.var fn2.name) [.var "conn"]))] →
      fn2.name ≠ "conn" →
      (["errno", "version", "mem_default", "pmtud_default_probes", "null_blk",
        "server_default_available_versions"] : List String).all (· != fn2.name) = true →
      allEnumNames.all (· != fn2.name) = true →
      prog.fns fn2.name = some fn2 →
      prog.fnProtos fn2.name = some (fn2.retTy, [.ptr (.const_ (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn")))], false) →
      fn2.params = [⟨"conn", .ptr (.const_ (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn")))⟩] →
      fn2.body = .block [.returnStmt (some (.binary .ne
        (.paren (.binary .bitAnd (.arrow (.var "conn") "flags") (.lit mVal .u32 hm1 hm2 hm3)))
        (.lit 0 .i32 hz1 hz2 hz3)))] →
      (∃ p, args' = [p] ∧ StructValid prog.tags m p "ngtcp2_conn") →
      (∀ p rv m', PCMRetCanon fn.retTy rv → c.post prog.tags (LibGlobals os0.errnoBlk m0) () m [p] rv m' ()) →
      SafetyOblig prog env m0 os0 c m os args' := by
    intro args' fn fn2 mVal hm1 hz1 hm2 hz2 hm3 hz3 hnm hnvC hrt hri hri2 hvar1 hvar2 hf1 hp1 hpar1 hbd1 hne1 hng1 hne1e
      hf2 hp2 hpar2 hbd2 hpre' hpst
    obtain ⟨p, rfl, hv⟩ := hpre'
    obtain ⟨foff, hsp⟩ := sp_flags
    obtain ⟨b, o, _, v, h1, rfl, _, hlim, _, hpts, hlb⟩ :=
      structValid_field_pointsTo hv (htags ▸ hsp) rfl
    have hValid2 : ∀ n, PCMFnValid prog strict noExt n fn2.name (connFlagSpec prog.tags fn2 foff) :=
      fnValid_of_body hf2 ⟨rfl, hvar2.symm, rfl⟩ (fun _ => connFlagMaskNe0_body hpar2 ⟨_, rfl, rfl⟩ hri2 hbd2 (htags ▸ hsp))
    have hlf2 : stmtOk (fun _ => false) fn2.body = true := by rw [hbd2]; rfl
    have hsPts : PCMSt m (PointsTo prog.tags b (o + foff) q8 (connFieldTy "flags") v ∗ pemp) (frameHalfPCM m (writes [])) :=
      (liveBounded_to_frameHalf (allowed := writes []) (by decide) (by decide) hpts hlb).conseq (psep_emp_right _).mpr
    have hsInit : PCMSt m ((connFlagSpec prog.tags fn2 foff).pre (b, o, v) [.ptr b (Int64.ofInt (o : Int))] ∗ pemp)
        (frameHalfPCM m (writes [])) :=
      hsPts.conseq (psep_mono_left (psep_pure_intro_left ⟨rfl, hlim⟩ (Entails.refl _)))
    refine run_connFwd1 (S2 := connFlagSpec prog.tags fn2 foff) (p2Ty := .ptr (.const_ (.typedef "ngtcp2_conn" (.structTy "ngtcp2_conn")))) (g := (b, o, v)) (R := pemp)
      hi kept hnm hnvC hrt (by rw [hri]; rfl) (Or.inl (by rw [hri]; rfl)) hvar1 hf1 hp1 hpar1 rfl hbd1
      hne1 hng1 hne1e (by simpa [connFlagSpec, hpar2] using hp2) rfl
      (by simp [connFlagSpec, hpar2]) rfl
      (fun _ _ rv _ hP => by obtain ⟨_, _, _, _, ⟨hrc, _⟩, _⟩ := hP; exact (by rw [hri, ← hri2]; exact hrc))
      hValid2 (calleeTerminates_connLeaf hf2 hlf2) ⟨b, _, rfl⟩ hsInit trivial ?_
    intro rv m' os' hsPost _
    obtain ⟨hrc, _⟩ := (hsPost.drop_right).elim_pure_left
    exact ⟨by rw [hri, ← hri2]; exact hrc, fun _ => hpst _ rv m' (by rw [hri, ← hri2]; exact hrc)⟩
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact runStateFwd (fn := Conn.sourceTU_fn_ngtcp2_conn_in_closing_period) (fn2 := Conn.sourceTU_fn_ngtcp2_conn_in_closing_period2)
      rfl (by decide) rfl rfl rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl (by decide) (by decide) (by decide)
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl (by decide) (by decide) enumConst?_baseProg_closing
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · exact runState (fn := Conn.sourceTU_fn_ngtcp2_conn_in_closing_period2)
      rfl (by decide) rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl (by decide) (by decide) enumConst?_baseProg_closing
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · exact runStateFwd (fn := Conn.sourceTU_fn_ngtcp2_conn_in_draining_period) (fn2 := Conn.sourceTU_fn_ngtcp2_conn_in_draining_period2)
      rfl (by decide) rfl rfl rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl (by decide) (by decide) (by decide)
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl (by decide) (by decide) enumConst?_baseProg_draining
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · exact runState (fn := Conn.sourceTU_fn_ngtcp2_conn_in_draining_period2)
      rfl (by decide) rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl (by decide) (by decide) enumConst?_baseProg_draining
      (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · exact runFlagFwd (fn := Conn.sourceTU_fn_ngtcp2_conn_get_tls_early_data_rejected) (fn2 := Conn.sourceTU_fn_ngtcp2_conn_get_tls_early_data_rejected2)
      rfl (by decide) rfl rfl rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl (by decide) (by decide) (by decide)
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · exact runFlag (fn := Conn.sourceTU_fn_ngtcp2_conn_get_tls_early_data_rejected2)
      rfl (by decide) rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · exact runFlagFwd (fn := Conn.sourceTU_fn_ngtcp2_conn_after_retry) (fn2 := Conn.sourceTU_fn_ngtcp2_conn_after_retry2)
      rfl (by decide) rfl rfl rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl (by decide) (by decide) (by decide)
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)
  · exact runFlag (fn := Conn.sourceTU_fn_ngtcp2_conn_after_retry2)
      rfl (by decide) rfl rfl rfl
      (hfns ▸ lookup_conn_fn (by decide) rfl) (hprotos ▸ lookup_conn_proto (by decide) rfl)
      rfl rfl (by rcases args with _ | ⟨p, _ | _⟩; exact hpre.elim; exact ⟨p, rfl, hpre⟩; exact hpre.elim) (fun _ _ _ hrc => by obtain ⟨_, rfl⟩ := valHasCTy_of_retCanon (Or.inr rfl) hrc; trivial)

/-- Combined dispatcher for all 38 simple `ngtcp2_conn.c` APIs. -/
theorem connSimple_calls {gb sb str eb prog env m0 os0 m os args} {c : FnContract Unit}
    (hi : initProg Ngtcp2.contractedFiles gb sb str eb = some (prog, env, m0, os0))
    (kept : GlobalsKept os0.errnoBlk m0 m)
    (hc : (c = Conn.ngtcp2_conn_get_local_transport_params_contract ∨
           c = Conn.ngtcp2_conn_get_local_transport_params2_contract ∨
           c = Conn.ngtcp2_conn_get_dcid_contract ∨
           c = Conn.ngtcp2_conn_get_dcid2_contract ∨
           c = Conn.ngtcp2_conn_get_client_initial_dcid_contract ∨
           c = Conn.ngtcp2_conn_get_client_initial_dcid2_contract ∨
           c = Conn.ngtcp2_conn_get_path_contract ∨
           c = Conn.ngtcp2_conn_get_path2_contract ∨
           c = Conn.ngtcp2_conn_get_crypto_ctx_contract ∨
           c = Conn.ngtcp2_conn_get_crypto_ctx2_contract ∨
           c = Conn.ngtcp2_conn_get_0rtt_crypto_ctx_contract ∨
           c = Conn.ngtcp2_conn_get_0rtt_crypto_ctx2_contract ∨
           c = Conn.ngtcp2_conn_get_ccerr_contract ∨
           c = Conn.ngtcp2_conn_get_ccerr2_contract) ∨
          (c = Conn.ngtcp2_conn_loss_detection_expiry_contract ∨
           c = Conn.ngtcp2_conn_get_client_chosen_version_contract ∨
           c = Conn.ngtcp2_conn_get_client_chosen_version2_contract ∨
           c = Conn.ngtcp2_conn_get_negotiated_version_contract ∨
           c = Conn.ngtcp2_conn_get_negotiated_version2_contract ∨
           c = Conn.ngtcp2_conn_get_max_tx_udp_payload_size_contract ∨
           c = Conn.ngtcp2_conn_get_max_tx_udp_payload_size2_contract ∨
           c = Conn.ngtcp2_conn_get_tls_native_handle_contract ∨
           c = Conn.ngtcp2_conn_get_tls_native_handle2_contract ∨
           c = Conn.ngtcp2_conn_get_tls_error_contract ∨
           c = Conn.ngtcp2_conn_get_tls_error2_contract ∨
           c = Conn.ngtcp2_conn_get_tls_alert_contract ∨
           c = Conn.ngtcp2_conn_get_tls_alert2_contract ∨
           c = Conn.ngtcp2_conn_is_server_contract ∨
           c = Conn.ngtcp2_conn_is_server2_contract ∨
           c = Conn.ngtcp2_conn_get_timestamp_contract) ∨
          (c = Conn.ngtcp2_conn_in_closing_period_contract ∨
           c = Conn.ngtcp2_conn_in_closing_period2_contract ∨
           c = Conn.ngtcp2_conn_in_draining_period_contract ∨
           c = Conn.ngtcp2_conn_in_draining_period2_contract ∨
           c = Conn.ngtcp2_conn_get_tls_early_data_rejected_contract ∨
           c = Conn.ngtcp2_conn_get_tls_early_data_rejected2_contract ∨
           c = Conn.ngtcp2_conn_after_retry_contract ∨
           c = Conn.ngtcp2_conn_after_retry2_contract))
    (hpre : c.pre prog.tags (LibGlobals os0.errnoBlk m0) () m args) :
    SafetyOblig prog env m0 os0 c m os args := by
  rcases hc with h1 | h2 | h3
  · exact conn_substruct_calls hi kept h1 hpre
  · exact conn_read_calls hi kept h2 hpre
  · exact conn_flag_state_calls hi kept h3 hpre

end Ngtcp2.Proof
