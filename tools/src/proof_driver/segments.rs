//! Ledger of `pcm_big` / `pcm_seg` runs.
//!
//! The Lean tactics of `SepLogic.PCM.AutoSegment` report each run on lines of the form
//!
//! ```text
//! PCM_STUCK decl=<theorem> at=<where the goal stands>
//! PCM_JOIN_SKIPPED decl=<theorem> reason=<why paths were not merged>
//! PCM_STATS decl=<theorem> steps=N branches=N joined=N single=N unjoins=N assists=N stuck=N step_ms=N join_ms=N
//! ```
//!
//! (a run that closes every goal reports only under `set_option pcm.big.trace true`). This
//! module reads those lines out of Lean's output, whatever surrounds them, and prints one row
//! per theorem: which bodies are closed, which are not, and where the open goals stand.

use std::collections::BTreeMap;
use std::fs;
use std::io::Read;
use std::path::PathBuf;
use std::process::ExitCode;

use super::json::{to_pretty_string, JsonValue};

/// Everything reported about one theorem, summed over its runs (a proof may call the tactics
/// several times: once per segment it cuts, once for the rest).
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct DeclLedger {
    pub decl: String,
    pub runs: u64,
    pub steps: u64,
    pub branches: u64,
    pub joined: u64,
    pub single: u64,
    pub unjoins: u64,
    pub assists: u64,
    pub stuck: u64,
    pub step_ms: u64,
    pub join_ms: u64,
    pub stuck_at: Vec<String>,
    pub skipped: Vec<String>,
}

impl DeclLedger {
    /// `if`/`switch` statements whose paths reached the end but were not merged.
    pub fn kept_apart(&self) -> u64 {
        self.branches.saturating_sub(self.joined + self.single)
    }

    pub fn closed(&self) -> bool {
        self.stuck == 0
    }
}

/// The value of ` key=` on a report line: up to the next space.
fn word<'a>(line: &'a str, key: &str) -> Option<&'a str> {
    let pat = format!(" {}=", key);
    let start = line.find(&pat)? + pat.len();
    let rest = &line[start..];
    Some(rest.split(' ').next().unwrap_or(rest))
}

/// The value of ` key=` on a report line: everything after it.
fn tail<'a>(line: &'a str, key: &str) -> Option<&'a str> {
    let pat = format!(" {}=", key);
    let start = line.find(&pat)? + pat.len();
    Some(line[start..].trim_end())
}

fn num(line: &str, key: &str) -> u64 {
    word(line, key).and_then(|v| v.parse().ok()).unwrap_or(0)
}

/// Read every report line of `text`. Theorems come back in order of first appearance.
pub fn parse_ledger(text: &str) -> Vec<DeclLedger> {
    let mut order: Vec<String> = Vec::new();
    let mut by_decl: BTreeMap<String, DeclLedger> = BTreeMap::new();
    for raw in text.lines() {
        let (kind, line) = if let Some(i) = raw.find("PCM_STATS ") {
            ("stats", &raw[i + "PCM_STATS".len()..])
        } else if let Some(i) = raw.find("PCM_STUCK ") {
            ("stuck", &raw[i + "PCM_STUCK".len()..])
        } else if let Some(i) = raw.find("PCM_JOIN_SKIPPED ") {
            ("skipped", &raw[i + "PCM_JOIN_SKIPPED".len()..])
        } else {
            continue;
        };
        let Some(decl) = word(line, "decl") else { continue };
        let entry = by_decl.entry(decl.to_string()).or_insert_with(|| {
            order.push(decl.to_string());
            DeclLedger { decl: decl.to_string(), ..DeclLedger::default() }
        });
        match kind {
            "stats" => {
                entry.runs += 1;
                entry.steps += num(line, "steps");
                entry.branches += num(line, "branches");
                entry.joined += num(line, "joined");
                entry.single += num(line, "single");
                entry.unjoins += num(line, "unjoins");
                entry.assists += num(line, "assists");
                entry.stuck += num(line, "stuck");
                entry.step_ms += num(line, "step_ms");
                entry.join_ms += num(line, "join_ms");
            }
            "stuck" => {
                if let Some(at) = tail(line, "at") {
                    entry.stuck_at.push(at.to_string());
                }
            }
            _ => {
                if let Some(reason) = tail(line, "reason") {
                    entry.skipped.push(reason.to_string());
                }
            }
        }
    }
    order.into_iter().filter_map(|d| by_decl.remove(&d)).collect()
}

/// The ledger as a table, open goals and skipped joins listed under their theorem.
pub fn render_ledger(ledger: &[DeclLedger]) -> String {
    let width = ledger.iter().map(|d| d.decl.len()).max().unwrap_or(4).max(4);
    let mut out = String::new();
    out.push_str(&format!(
        "{:<width$}  {:<8}  {:>6}  {:>8}  {:>6}  {:>5}  {:>7}  {:>8}\n",
        "decl", "status", "steps", "branches", "joined", "apart", "unjoins", "ms",
        width = width
    ));
    for d in ledger {
        let status = if d.closed() { "closed".to_string() } else { format!("open {}", d.stuck) };
        out.push_str(&format!(
            "{:<width$}  {:<8}  {:>6}  {:>8}  {:>6}  {:>5}  {:>7}  {:>8}\n",
            d.decl,
            status,
            d.steps,
            d.branches,
            d.joined,
            d.kept_apart(),
            d.unjoins,
            d.step_ms + d.join_ms,
            width = width
        ));
        for at in &d.stuck_at {
            out.push_str(&format!("    open goal at: {}\n", at));
        }
        for reason in &d.skipped {
            out.push_str(&format!("    paths kept apart: {}\n", reason));
        }
    }
    let closed = ledger.iter().filter(|d| d.closed()).count();
    let open: u64 = ledger.iter().map(|d| d.stuck).sum();
    out.push_str(&format!(
        "{} of {} bodies closed; {} goal(s) left open\n",
        closed,
        ledger.len(),
        open
    ));
    out
}

pub fn ledger_to_json(ledger: &[DeclLedger]) -> JsonValue {
    let rows = ledger.iter().map(|d| {
        JsonValue::obj([
            ("decl", JsonValue::str(d.decl.clone())),
            ("closed", JsonValue::Bool(d.closed())),
            ("runs", JsonValue::UInt(d.runs)),
            ("steps", JsonValue::UInt(d.steps)),
            ("branches", JsonValue::UInt(d.branches)),
            ("joined", JsonValue::UInt(d.joined)),
            ("single", JsonValue::UInt(d.single)),
            ("kept_apart", JsonValue::UInt(d.kept_apart())),
            ("unjoins", JsonValue::UInt(d.unjoins)),
            ("assists", JsonValue::UInt(d.assists)),
            ("stuck", JsonValue::UInt(d.stuck)),
            ("step_ms", JsonValue::UInt(d.step_ms)),
            ("join_ms", JsonValue::UInt(d.join_ms)),
            ("stuck_at", JsonValue::arr(d.stuck_at.iter().map(|s| JsonValue::str(s.clone())))),
            ("skipped", JsonValue::arr(d.skipped.iter().map(|s| JsonValue::str(s.clone())))),
        ])
    });
    JsonValue::obj([
        ("bodies", JsonValue::usize(ledger.len())),
        ("closed", JsonValue::usize(ledger.iter().filter(|d| d.closed()).count())),
        ("open_goals", JsonValue::UInt(ledger.iter().map(|d| d.stuck).sum())),
        ("decls", JsonValue::arr(rows)),
    ])
}

/// `proof-driver segments <log|->... [--json <out>] [--strict]`
pub fn cmd_segments(args: &[String]) -> Result<ExitCode, String> {
    let mut inputs: Vec<String> = Vec::new();
    let mut json_out: Option<PathBuf> = None;
    let mut strict = false;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--json" => {
                i += 1;
                let v = args.get(i).ok_or("--json requires a path")?;
                json_out = Some(PathBuf::from(v));
            }
            "--strict" => strict = true,
            other if other.starts_with("--") => {
                return Err(format!("unknown option `{}` for segments", other));
            }
            other => inputs.push(other.to_string()),
        }
        i += 1;
    }
    if inputs.is_empty() {
        return Err("segments: give at least one Lean output file, or `-` for stdin".into());
    }
    let mut text = String::new();
    for input in &inputs {
        if input == "-" {
            std::io::stdin()
                .read_to_string(&mut text)
                .map_err(|e| format!("cannot read stdin: {}", e))?;
        } else {
            let part = fs::read_to_string(input)
                .map_err(|e| format!("cannot read {}: {}", input, e))?;
            text.push_str(&part);
        }
        text.push('\n');
    }
    let ledger = parse_ledger(&text);
    print!("{}", render_ledger(&ledger));
    if let Some(path) = json_out {
        fs::write(&path, to_pretty_string(&ledger_to_json(&ledger)))
            .map_err(|e| format!("cannot write {}: {}", path.display(), e))?;
    }
    let all_closed = ledger.iter().all(|d| d.closed());
    Ok(if strict && !all_closed { ExitCode::from(1) } else { ExitCode::SUCCESS })
}

#[cfg(test)]
mod tests {
    use super::*;

    const LOG: &str = "\
Foo.lean:10:2: info: PCM_STATS decl=Foo.valid_a steps=146 branches=8 joined=8 single=0 unjoins=0 stuck=0 step_ms=2600 join_ms=40
Foo.lean:30:2: info: PCM_STUCK decl=Foo.valid_b at=expr ret under derefF
PCM_JOIN_SKIPPED decl=Foo.valid_b reason=join: the paths own different numbers of atoms
PCM_STATS decl=Foo.valid_b steps=33 branches=3 joined=1 single=1 unjoins=1 stuck=1 step_ms=400 join_ms=20
unrelated line
PCM_STATS decl=Foo.valid_b steps=4 branches=0 joined=0 single=0 unjoins=0 stuck=0 step_ms=100 join_ms=0
";

    #[test]
    fn parses_and_sums_runs_per_theorem() {
        let ledger = parse_ledger(LOG);
        assert_eq!(ledger.len(), 2);
        assert_eq!(ledger[0].decl, "Foo.valid_a");
        assert!(ledger[0].closed());
        assert_eq!(ledger[0].joined, 8);
        let b = &ledger[1];
        assert_eq!(b.runs, 2);
        assert_eq!(b.steps, 37);
        assert_eq!(b.stuck, 1);
        assert_eq!(b.kept_apart(), 1);
        assert_eq!(b.stuck_at, vec!["expr ret under derefF".to_string()]);
        assert_eq!(b.skipped, vec!["join: the paths own different numbers of atoms".to_string()]);
        assert!(!b.closed());
    }

    #[test]
    fn renders_a_summary_line() {
        let text = render_ledger(&parse_ledger(LOG));
        assert!(text.contains("1 of 2 bodies closed; 1 goal(s) left open"));
        assert!(text.contains("open goal at: expr ret under derefF"));
        assert!(text.contains("paths kept apart: join: the paths own different numbers of atoms"));
    }

    #[test]
    fn json_has_one_row_per_theorem() {
        let json = ledger_to_json(&parse_ledger(LOG));
        let obj = json.as_object().unwrap();
        assert_eq!(obj["bodies"].as_usize(), Some(2));
        assert_eq!(obj["decls"].as_array().unwrap().len(), 2);
    }

    #[test]
    fn ignores_text_without_reports() {
        assert!(parse_ledger("nothing here\n").is_empty());
    }
}
