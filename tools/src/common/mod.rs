//! Shared pure-`std` utilities for `oss-proof` subcommands.

pub mod sha256;
pub mod shlex;
pub mod toml;

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

pub const LAKEFILE_REL: &str = "lakefile.toml";
pub const LIBC_MODEL_REL: &str = "lean/framework/Machine/Libc.lean";

pub fn find_repo_root_from(start: &Path) -> Option<PathBuf> {
    let mut cur = Some(start);
    while let Some(dir) = cur {
        if dir.join(LAKEFILE_REL).is_file() && dir.join(LIBC_MODEL_REL).is_file() {
            return Some(dir.to_path_buf());
        }
        cur = dir.parent();
    }
    None
}

pub fn detect_repo_root(explicit: Option<&Path>) -> Result<PathBuf, String> {
    if let Some(p) = explicit {
        return p
            .canonicalize()
            .map_err(|e| format!("invalid --root {}: {}", p.display(), e));
    }
    if let Ok(cwd) = env::current_dir() {
        if let Some(root) = find_repo_root_from(&cwd) {
            return Ok(root);
        }
    }
    if let Ok(exe) = env::current_exe() {
        if let Some(root) = find_repo_root_from(&exe) {
            return Ok(root);
        }
    }
    if let Some(manifest_dir) = option_env!("CARGO_MANIFEST_DIR") {
        if let Some(root) = find_repo_root_from(Path::new(manifest_dir)) {
            return Ok(root);
        }
    }
    Err(format!(
        "could not auto-detect oss-proof repository root (expected {})",
        LAKEFILE_REL
    ))
}

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// RAII temporary directory removed automatically on drop.
pub struct TempDirGuard {
    pub path: PathBuf,
}

impl TempDirGuard {
    pub fn new(prefix: &str) -> Result<Self, String> {
        let pid = std::process::id();
        let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let base = env::temp_dir();
        for attempt in 0..32u32 {
            let candidate = base.join(format!("{prefix}-{pid}-{nanos}-{seq}-{attempt}"));
            match fs::create_dir(&candidate) {
                Ok(()) => return Ok(Self { path: candidate }),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => {
                    return Err(format!(
                        "failed to create temp dir {}: {}",
                        candidate.display(),
                        e
                    ));
                }
            }
        }
        Err(format!("failed to create unique temp dir for prefix `{prefix}`"))
    }

    pub fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}
