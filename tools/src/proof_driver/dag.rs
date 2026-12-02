//! Deduplicated call graph, iterative Tarjan SCC decomposition, and bottom-up proving waves.

use std::collections::BTreeMap;

use super::classify::{FnAnalysis, Tier};
use super::dedup::DedupLibrary;
use super::json::JsonValue;

#[derive(Debug, Clone)]
pub struct RecursiveSccInfo {
    pub scc_id: usize,
    pub wave: usize,
    pub members: Vec<usize>,
    pub member_names: Vec<String>,
    pub is_mutual: bool,
}

#[derive(Debug, Clone)]
pub struct WaveSummary {
    pub wave: usize,
    pub total_fns: usize,
    pub recursive_fns: usize,
    pub tier_counts: [usize; 6],
}

#[derive(Debug, Clone)]
pub struct CallGraphResult {
    pub node_count: usize,
    pub edge_count: usize,
    /// SCCs in bottom-up topological order (callees before callers).
    pub sccs: Vec<Vec<usize>>,
    pub recursive_sccs: Vec<RecursiveSccInfo>,
    pub max_wave: usize,
}

/// Build the deduplicated call graph, run iterative Tarjan's SCC algorithm, and compute
/// bottom-up topological proving waves (`Wave 0`: zero internal callees, `Wave k`: depends only
/// on `< k`, plus recursive SCC tracking).
pub fn build_call_graph_and_waves(
    lib: &DedupLibrary,
    analyses: &mut [FnAnalysis],
) -> CallGraphResult {
    let n = lib.canonical_fns.len();
    let mut edge_count = 0usize;
    for a in analyses.iter() {
        edge_count += a.internal_call_ids.len();
    }

    // Deterministic DFS order by canonical name
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|&a, &b| lib.canonical_fns[a].canonical_name.cmp(&lib.canonical_fns[b].canonical_name));

    let mut index_counter = 0usize;
    let mut indices = vec![usize::MAX; n];
    let mut lowlink = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack: Vec<usize> = Vec::new();
    let mut sccs: Vec<Vec<usize>> = Vec::new();

    // Iterative Tarjan (handles graphs with 20,000+ nodes without stack overflow)
    for &root in &order {
        if indices[root] != usize::MAX {
            continue;
        }
        let mut call_stack: Vec<(usize, usize)> = vec![(root, 0)];
        indices[root] = index_counter;
        lowlink[root] = index_counter;
        index_counter += 1;
        tarjan_stack.push(root);
        on_stack[root] = true;

        while let Some((v, ci)) = call_stack.last_mut() {
            let v_id = *v;
            let cur_ci = *ci;
            let callees = &analyses[v_id].internal_call_ids;
            if cur_ci < callees.len() {
                *ci += 1;
                let w = callees[cur_ci];
                if indices[w] == usize::MAX {
                    indices[w] = index_counter;
                    lowlink[w] = index_counter;
                    index_counter += 1;
                    tarjan_stack.push(w);
                    on_stack[w] = true;
                    call_stack.push((w, 0));
                } else if on_stack[w] {
                    lowlink[v_id] = lowlink[v_id].min(indices[w]);
                }
            } else {
                call_stack.pop();
                if let Some(&(parent, _)) = call_stack.last() {
                    lowlink[parent] = lowlink[parent].min(lowlink[v_id]);
                }
                if lowlink[v_id] == indices[v_id] {
                    let mut comp = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == v_id {
                            break;
                        }
                    }
                    comp.sort_by(|&a, &b| {
                        lib.canonical_fns[a]
                            .canonical_name
                            .cmp(&lib.canonical_fns[b].canonical_name)
                    });
                    sccs.push(comp);
                }
            }
        }
    }

    // Assign scc_id, is_recursive, and bottom-up topological wave
    let mut recursive_sccs = Vec::new();
    let mut max_wave = 0usize;

    for (sid, comp) in sccs.iter().enumerate() {
        let is_rec = comp.len() > 1
            || comp
                .iter()
                .any(|&u| analyses[u].internal_call_ids.contains(&u));
        for &u in comp {
            analyses[u].scc_id = sid;
            analyses[u].is_recursive = is_rec;
        }
    }

    // Tarjan produces SCCs in reverse topological order (callees before callers!)
    for (sid, comp) in sccs.iter().enumerate() {
        let mut wave = 0usize;
        for &u in comp {
            for &callee in &analyses[u].internal_call_ids {
                if analyses[callee].scc_id != sid {
                    wave = wave.max(analyses[callee].wave + 1);
                }
            }
        }
        for &u in comp {
            analyses[u].wave = wave;
        }
        max_wave = max_wave.max(wave);

        let is_rec = analyses[comp[0]].is_recursive;
        if is_rec {
            recursive_sccs.push(RecursiveSccInfo {
                scc_id: sid,
                wave,
                members: comp.clone(),
                member_names: comp
                    .iter()
                    .map(|&u| lib.canonical_fns[u].canonical_name.clone())
                    .collect(),
                is_mutual: comp.len() > 1,
            });
        }
    }

    CallGraphResult {
        node_count: n,
        edge_count,
        sccs,
        recursive_sccs,
        max_wave,
    }
}

pub fn summarize_waves(analyses: &[FnAnalysis]) -> Vec<WaveSummary> {
    let mut by_wave: BTreeMap<usize, WaveSummary> = BTreeMap::new();
    for a in analyses {
        let entry = by_wave.entry(a.wave).or_insert(WaveSummary {
            wave: a.wave,
            total_fns: 0,
            recursive_fns: 0,
            tier_counts: [0; 6],
        });
        entry.total_fns += 1;
        if a.is_recursive {
            entry.recursive_fns += 1;
        }
        entry.tier_counts[a.tier as usize] += 1;
    }
    by_wave.into_values().collect()
}

pub fn dag_library_to_json(
    lib: &DedupLibrary,
    dag: &CallGraphResult,
    analyses: &[FnAnalysis],
) -> JsonValue {
    let waves = summarize_waves(analyses);
    let self_rec = dag.recursive_sccs.iter().filter(|r| !r.is_mutual).count();
    let mutual_rec = dag.recursive_sccs.iter().filter(|r| r.is_mutual).count();
    let max_scc_size = dag.sccs.iter().map(Vec::len).max().unwrap_or(0);

    let waves_json: Vec<JsonValue> = waves
        .iter()
        .map(|w| {
            let mut tier_map = BTreeMap::new();
            for t in Tier::ALL {
                tier_map.insert(t.short_name().to_string(), JsonValue::usize(w.tier_counts[t as usize]));
            }
            JsonValue::obj([
                ("wave", JsonValue::usize(w.wave)),
                ("total_fns", JsonValue::usize(w.total_fns)),
                ("non_recursive_fns", JsonValue::usize(w.total_fns - w.recursive_fns)),
                ("recursive_fns", JsonValue::usize(w.recursive_fns)),
                ("tiers", JsonValue::Object(tier_map)),
            ])
        })
        .collect();

    let rec_json: Vec<JsonValue> = dag
        .recursive_sccs
        .iter()
        .take(50)
        .map(|r| {
            JsonValue::obj([
                ("scc_id", JsonValue::usize(r.scc_id)),
                ("wave", JsonValue::usize(r.wave)),
                ("size", JsonValue::usize(r.members.len())),
                ("is_mutual", JsonValue::Bool(r.is_mutual)),
                (
                    "members",
                    JsonValue::arr(r.member_names.iter().map(JsonValue::str)),
                ),
            ])
        })
        .collect();

    let wave0_count = waves.first().filter(|w| w.wave == 0).map(|w| w.total_fns).unwrap_or(0);

    JsonValue::obj([
        ("library", JsonValue::str(&lib.library)),
        ("nodes", JsonValue::usize(dag.node_count)),
        ("edges", JsonValue::usize(dag.edge_count)),
        ("scc_count", JsonValue::usize(dag.sccs.len())),
        ("recursive_scc_count", JsonValue::usize(dag.recursive_sccs.len())),
        ("self_recursive_sccs", JsonValue::usize(self_rec)),
        ("mutual_recursive_sccs", JsonValue::usize(mutual_rec)),
        ("max_scc_size", JsonValue::usize(max_scc_size)),
        ("max_wave_depth", JsonValue::usize(dag.max_wave)),
        ("wave_count", JsonValue::usize(waves.len())),
        ("wave0_leaf_fns", JsonValue::usize(wave0_count)),
        ("waves", JsonValue::Array(waves_json)),
        ("recursive_sccs_sample", JsonValue::Array(rec_json)),
    ])
}
