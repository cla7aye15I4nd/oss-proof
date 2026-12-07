SHELL := /bin/bash
export LEAN_NUM_THREADS ?= 3
export PATH := $(HOME)/.elan/bin:$(HOME)/.cargo/bin:$(PATH)
LAKE ?= $(shell command -v lake 2>/dev/null || echo $(HOME)/.elan/bin/lake)
CARGO ?= $(shell command -v cargo 2>/dev/null || echo $(HOME)/.cargo/bin/cargo)
MEMGUARD ?= scripts/memguard.sh

PROJECTS := DemoCli Curl
P ?= $(PROJECTS)

.PHONY: framework tools test-tools build check-arch test-sem diff-test check binary-equal-curl clean

framework:
	$(MEMGUARD) $(LAKE) build --wfail Core Semantics Spec Logic.Interface Logic.Soundness Tool cproof

tools:
	$(MEMGUARD) $(CARGO) build --release --manifest-path tools/Cargo.toml

test-tools:
	$(MEMGUARD) $(CARGO) test --manifest-path tools/Cargo.toml

build: framework $(addprefix build-,$(P))
build-%: framework
	$(MEMGUARD) $(LAKE) build --wfail $*

check-arch: framework
	$(MEMGUARD) $(LAKE) exe cproof check-arch $(P)

test-sem: framework
	$(MEMGUARD) $(LAKE) exe cproof test-sem

diff-test: framework
	$(MEMGUARD) $(LAKE) exe cproof diff-test

check: build check-arch test-sem diff-test
	@for proj in $(P); do \
	  $(MEMGUARD) $(LAKE) exe cproof check-tcb "$$proj"; \
	done

binary-equal-curl: build-Curl
	@$(MEMGUARD) $(CARGO) build --manifest-path tools/Cargo.toml
	@CLI=tools/target/debug/oss-proof; \
	FM_SRC=build/curl-profile0/src/CMakeFiles/curl.dir/flags.make; \
	FM_LIB=build/curl-profile0/lib/CMakeFiles/libcurl_static.dir/flags.make; \
	OBJ_SRC=build/curl-profile0/src/CMakeFiles/curl.dir; \
	OBJ_LIB=build/curl-profile0/lib/CMakeFiles/libcurl_static.dir; \
	for spec in \
	  "ToolMain:tool_main.c:$$OBJ_SRC/tool_main.c.o:$$FM_SRC" \
	  "ToolStderr:tool_stderr.c:$$OBJ_SRC/tool_stderr.c.o:$$FM_SRC" \
	  "SlistWc:slist_wc.c:$$OBJ_SRC/slist_wc.c.o:$$FM_SRC" \
	  "Terminal:terminal.c:$$OBJ_SRC/terminal.c.o:$$FM_SRC" \
	  "ToolUtil:tool_util.c:$$OBJ_SRC/tool_util.c.o:$$FM_SRC" \
	  "ToolDoswin:tool_doswin.c:$$OBJ_SRC/tool_doswin.c.o:$$FM_SRC" \
	  "ToolVms:tool_vms.c:$$OBJ_SRC/tool_vms.c.o:$$FM_SRC" \
	  "ToolCbSee:tool_cb_see.c:$$OBJ_SRC/tool_cb_see.c.o:$$FM_SRC" \
	  "ToolCbSoc:tool_cb_soc.c:$$OBJ_SRC/tool_cb_soc.c.o:$$FM_SRC" \
	  "ToolFiletime:tool_filetime.c:$$OBJ_SRC/tool_filetime.c.o:$$FM_SRC" \
	  "ToolTime:tool_time.c:$$OBJ_SRC/toolx/tool_time.c.o:$$FM_SRC" \
	  "LibLlist:llist.c:$$OBJ_LIB/llist.c.o:$$FM_LIB" \
	  "CurlxStrcopy:strcopy.c:$$OBJ_LIB/curlx/strcopy.c.o:$$FM_LIB" \
	  "CurlxTimediff:timediff.c:$$OBJ_LIB/curlx/timediff.c.o:$$FM_LIB" \
	  "CurlxNonblock:nonblock.c:$$OBJ_LIB/curlx/nonblock.c.o:$$FM_LIB" \
	  "CurlxWait:wait.c:$$OBJ_LIB/curlx/wait.c.o:$$FM_LIB" \
	  "CurlxStrdup:strdup.c:$$OBJ_LIB/curlx/strdup.c.o:$$FM_LIB" \
	; do \
	  IFS=: read -r mod cname obj fm <<< "$$spec"; \
	  "$$CLI" binary-equal --module "Curl.Code.$$mod" --tu tu --c-name "$$cname" \
	    --upstream-o "$$obj" --flags-make "$$fm" || exit 1; \
	done

clean:
	rm -rf .lake/build
