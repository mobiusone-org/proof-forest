package main

import (
	"bytes"
	"encoding/json"
	"flag"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"reflect"
	"regexp"
	"strings"
	"testing"

	"proof-forest/internal/lean"
	"proof-forest/internal/server"
)

func TestProofOnlyAllowedConstructs(t *testing.T) {
	t.Cleanup(func() { _ = lean.SetLeanMode(lean.LeanModeProofOnly) })
	if err := lean.SetLeanMode(lean.LeanModeProofOnly); err != nil {
		t.Fatalf("SetLeanMode(proof-only): %v", err)
	}

	mux := newTestServer(t, t.TempDir())
	recStatus := httptest.NewRecorder()
	mux.ServeHTTP(recStatus, newLoopbackReq(http.MethodGet, "/api/status", nil, ""))
	if recStatus.Code != http.StatusOK {
		t.Fatalf("GET /api/status returned %d", recStatus.Code)
	}
	var st lean.RuntimeStatus
	if err := json.Unmarshal(recStatus.Body.Bytes(), &st); err != nil {
		t.Fatalf("unmarshal status: %v", err)
	}
	if st.EngineMode != "lean4-proof-only" || st.LeanMode != "proof-only" {
		t.Fatalf("expected default status lean4-proof-only / proof-only, got %+v", st)
	}

	src := `import Std

namespace AllowedDemo

section ScopedVars
variable (P Q : Prop)

inductive Color where
  | red
  | green
  | blue
  deriving DecidableEq, Repr

structure PairBox (α : Type) where
  fst : α
  snd : α

def countdownSum (n : Nat) : Nat :=
  if h : n = 0 then 0
  else n + countdownSum (n - 1)
termination_by n

@[simp] theorem countdownSum_zero : countdownSum 0 = 0 := by
  simp [countdownSum]

set_option pp.universes false in
theorem prop_default_arg (h : True := trivial) : Color.red ≠ Color.blue := by
  decide

theorem decide_kernel_cfg : 2 + 3 = 5 := by
  decide +kernel

#check countdownSum_zero
#print Color
#print axioms countdownSum_zero

end ScopedVars
end AllowedDemo
`
	forest := lean.ElaborateLeanSourceWithWorkspace("AllowedDemo.lean", src, nil)
	if forest.EngineMode != "lean4-proof-only" {
		t.Fatalf("expected EngineMode=lean4-proof-only, got %q", forest.EngineMode)
	}
	for _, d := range forest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected error diagnostic in allowed proof-only source: %+v", d)
		}
	}
	if len(forest.Trees) != 3 {
		t.Fatalf("expected 3 verified theorem trees, got %d (%+v)", len(forest.Trees), forest.Trees)
	}
	gotNames := []string{forest.Trees[0].Name, forest.Trees[1].Name, forest.Trees[2].Name}
	wantNames := []string{"countdownSum_zero", "prop_default_arg", "decide_kernel_cfg"}
	if !reflect.DeepEqual(gotNames, wantNames) {
		t.Fatalf("expected exact theorem tree names %v, got %v", wantNames, gotNames)
	}
	for _, tr := range forest.Trees {
		if tr.Verdict != "verified" {
			t.Fatalf("expected tree %q verdict 'verified', got %q", tr.Name, tr.Verdict)
		}
	}
}

func TestProofOnlyDisallowedConstructsAndPerCommandSkip(t *testing.T) {
	t.Cleanup(func() { _ = lean.SetLeanMode(lean.LeanModeProofOnly) })
	_ = lean.SetLeanMode(lean.LeanModeProofOnly)

	cases := []struct {
		name   string
		source string
	}{
		{"import_Lean", "import Lean\ntheorem t : True := by trivial\n"},
		{"import_Lake", "import Lake\ntheorem t : True := by trivial\n"},
		{"prelude_hdr", "prelude\n"},
		{"cmd_eval", "#eval 1 + 1\n"},
		{"cmd_eval_io", "#eval IO.println \"nope\"\n"},
		{"cmd_run_cmd", "run_cmd pure ()\n"},
		{"cmd_run_elab", "run_elab pure ()\n"},
		{"cmd_syntax", "syntax \"my_tok\" : term\n"},
		{"cmd_macro", "macro \"my_mac\" : term => `(True)\n"},
		{"cmd_initialize", "initialize IO.println \"boot\"\n"},
		{"decl_unsafe_def", "unsafe def badUnsafe : Nat := 0\n"},
		{"decl_partial_def", "partial def badLoop (n : Nat) : Nat := badLoop (n + 1)\n"},
		{"decl_opaque", "opaque hiddenVal : Nat\n"},
		{"attr_extern", "@[extern \"puts\"] def c_puts (s : String) : Nat := s.length\n"},
		{"attr_implemented_by", "def targetFn (n : Nat) : Nat := n\n@[implemented_by targetFn] def shimFn (n : Nat) : Nat := n\n"},
		{"attr_csimp", "@[csimp] theorem bad_csimp : @id Nat = @id Nat := rfl\n"},
		{"cmd_set_option_heartbeats", "set_option maxHeartbeats 0 in\ntheorem t : True := by trivial\n"},
		{"term_set_option_heartbeats", "theorem t : True := set_option maxHeartbeats 0 in trivial\n"},
		{"tactic_set_option_heartbeats", "theorem t : True := by\n  set_option maxHeartbeats 0 in\n  trivial\n"},
		{"tactic_native_decide", "theorem t : 1 + 1 = 2 := by\n  native_decide\n"},
		{"tactic_decide_plus_native", "theorem t : 1 + 1 = 2 := by\n  decide +native\n"},
		{"tactic_decide_val_native", "theorem t : 1 + 1 = 2 := by\n  decide (native := true)\n"},
		{"term_by_elab", "theorem t : True := by_elab pure ()\n"},
		{"term_include_str", "def leaked : String := include_str \"README.md\"\n"},
		{"deriving_disallowed_class", "inductive BadDerive where | a deriving Lean.ToJson\n"},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			f := lean.ElaborateLeanSourceWithWorkspace("Reject.lean", tc.source, nil)
			if f.EngineMode != "lean4-proof-only" {
				t.Fatalf("case %s expected EngineMode=lean4-proof-only, got %q (diags=%+v)", tc.name, f.EngineMode, f.Diagnostics)
			}
			hasPolicyErr := false
			for _, d := range f.Diagnostics {
				if d.Severity == "error" && strings.Contains(d.Message, "proof-only mode") {
					hasPolicyErr = true
					break
				}
			}
			if !hasPolicyErr {
				t.Fatalf("case %s MUST be rejected with a proof-only mode error diagnostic, got trees=%+v diags=%+v",
					tc.name, f.Trees, f.Diagnostics)
			}
			for _, tr := range f.Trees {
				if tr.Verdict == "verified" && !strings.Contains(tc.source, "def targetFn") {
					t.Fatalf("case %s unexpectedly produced verified tree: %+v", tc.name, tr)
				}
			}
		})
	}

	// Per-command skip: `#eval` between two valid theorems emits an error on `#eval` line
	// while preserving BOTH surrounding theorems as `"verified"`.
	skipSrc := `theorem before_eval (P : Prop) (hp : P) : P := by
  exact hp

#eval 40 + 2

theorem after_eval (Q : Prop) (hq : Q) : Q := by
  exact hq
`
	skipForest := lean.ElaborateLeanSourceWithWorkspace("SkipMiddle.lean", skipSrc, nil)
	if len(skipForest.Trees) != 2 {
		t.Fatalf("expected 2 surviving trees around skipped #eval, got %d (%+v)", len(skipForest.Trees), skipForest.Trees)
	}
	if skipForest.Trees[0].Name != "before_eval" || skipForest.Trees[0].Verdict != "verified" {
		t.Fatalf("expected before_eval to remain verified, got %+v", skipForest.Trees[0])
	}
	if skipForest.Trees[1].Name != "after_eval" || skipForest.Trees[1].Verdict != "verified" {
		t.Fatalf("expected after_eval to remain verified, got %+v", skipForest.Trees[1])
	}
	evalErrFound := false
	for _, d := range skipForest.Diagnostics {
		if d.Severity == "error" && d.Line == 4 && strings.Contains(d.Message, "proof-only mode") {
			evalErrFound = true
		}
	}
	if !evalErrFound {
		t.Fatalf("expected proof-only rejection error on line 4 (#eval), got %+v", skipForest.Diagnostics)
	}
}

func TestProofOnlyAutoParamThreeFoldDefense(t *testing.T) {
	t.Cleanup(func() { _ = lean.SetLeanMode(lean.LeanModeProofOnly) })
	_ = lean.SetLeanMode(lean.LeanModeProofOnly)

	vectors := []struct {
		name   string
		source string
	}{
		{
			name:   "direct_Lean_Syntax_constant",
			source: "def sneakyStx : Lean.Syntax := Lean.Syntax.missing\n",
		},
		{
			name: "where_aux_Lean_Syntax_constant",
			source: `theorem sneakyWhere : True := by
  trivial
where
  helper : Lean.Syntax := Lean.Syntax.missing
`,
		},
		{
			name:   "explicit_autoParam_ident",
			source: "def sneakyAuto (x : autoParam Nat (by exact 0)) : Nat := x\n",
		},
		{
			name:   "binder_tactic_autoParam_sugar",
			source: "theorem sneakyBinderTac (h : True := by trivial) : True := h\n",
		},
	}

	for _, v := range vectors {
		t.Run(v.name, func(t *testing.T) {
			f := lean.ElaborateLeanSourceWithWorkspace("AutoParamCheck.lean", v.source, nil)
			hasErr := false
			for _, d := range f.Diagnostics {
				if d.Severity == "error" && strings.Contains(d.Message, "proof-only mode") {
					hasErr = true
					break
				}
			}
			if !hasErr {
				t.Fatalf("vector %s expected proof-only error diagnostic, got diags=%+v trees=%+v",
					v.name, f.Diagnostics, f.Trees)
			}
			for _, tr := range f.Trees {
				if tr.Verdict == "verified" {
					t.Fatalf("vector %s must not leave a verified tree, got %+v", v.name, tr)
				}
			}
		})
	}

	// Confirm warm worker environment remains completely clean after rollbacks
	clean := lean.ElaborateLeanSourceWithWorkspace("CleanAfterRollback.lean", "theorem still_clean : True := by\n  trivial\n", nil)
	if len(clean.Trees) != 1 || clean.Trees[0].Verdict != "verified" {
		t.Fatalf("expected warm worker to elaborate verified theorem cleanly after rollbacks, got %+v", clean)
	}
}

func TestCollectAxiomsVerdictClassificationAndTransitiveSorry(t *testing.T) {
	t.Cleanup(func() { _ = lean.SetLeanMode(lean.LeanModeProofOnly) })
	_ = lean.SetLeanMode(lean.LeanModeProofOnly)

	// 1. User `axiom` -> `"axiomatic"` with `usedAxioms`, while `Classical.em` and constructive proofs stay `"verified"`
	axiomSrc := `axiom magic_oracle (P : Prop) : P

theorem uses_magic (Q : Prop) : Q := by
  exact magic_oracle Q

theorem uses_classical_em (P : Prop) : P ∨ ¬P := by
  exact Classical.em P

theorem constructive_id (P : Prop) (hp : P) : P := by
  exact hp
`
	axForest := lean.ElaborateLeanSourceWithWorkspace("AxiomsCheck.lean", axiomSrc, nil)
	for _, d := range axForest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected error diagnostic in AxiomsCheck.lean: %+v", d)
		}
	}
	if len(axForest.Trees) != 3 {
		t.Fatalf("expected 3 theorem trees in AxiomsCheck.lean, got %d (%+v)", len(axForest.Trees), axForest.Trees)
	}
	if axForest.Trees[0].Name != "uses_magic" || axForest.Trees[0].Verdict != "axiomatic" ||
		!reflect.DeepEqual(axForest.Trees[0].UsedAxioms, []string{"magic_oracle"}) {
		t.Fatalf("expected uses_magic verdict='axiomatic' usedAxioms=['magic_oracle'], got %+v", axForest.Trees[0])
	}
	if axForest.Trees[1].Name != "uses_classical_em" || axForest.Trees[1].Verdict != "verified" || len(axForest.Trees[1].UsedAxioms) != 0 {
		t.Fatalf("expected uses_classical_em verdict='verified' with no user axioms, got %+v", axForest.Trees[1])
	}
	if axForest.Trees[2].Name != "constructive_id" || axForest.Trees[2].Verdict != "verified" || len(axForest.Trees[2].UsedAxioms) != 0 {
		t.Fatalf("expected constructive_id verdict='verified', got %+v", axForest.Trees[2])
	}

	// 2. Transitive `sorryAx` via helper lemma marks downstream theorem AND anonymous `example` as `"incomplete"`
	transSorrySrc := `theorem sorry_helper (P : Prop) : P := by
  sorry

theorem downstream_thm (Q : Prop) : Q := by
  exact sorry_helper Q

example (R : Prop) : R := by
  exact sorry_helper R
`
	sorryForest := lean.ElaborateLeanSourceWithWorkspace("TransitiveSorry.lean", transSorrySrc, nil)
	if len(sorryForest.Trees) != 3 {
		t.Fatalf("expected 3 trees in TransitiveSorry.lean, got %d (%+v)", len(sorryForest.Trees), sorryForest.Trees)
	}
	for _, tr := range sorryForest.Trees {
		if tr.Verdict != "incomplete" {
			t.Fatalf("tree %q (declKind=%s) transitively depends on sorryAx and MUST be 'incomplete', got %q",
				tr.Name, tr.DeclKind, tr.Verdict)
		}
	}
}

func TestFullModeToggleSingleUserGuardWorkerIsolationAndWebCSP(t *testing.T) {
	t.Cleanup(func() {
		lean.SetRemoteWorkerURL("")
		_ = lean.SetLeanMode(lean.LeanModeProofOnly)
	})

	// 1. ValidateServerModeConfig loopback enforcement for `--lean-mode=full`
	if mode, err := server.ValidateServerModeConfig("proof-only", "0.0.0.0:8420", "192.168.1.10,.local", ""); err != nil || mode != "proof-only" {
		t.Fatalf("expected proof-only on shared binding to pass, got mode=%q err=%v", mode, err)
	}
	if mode, err := server.ValidateServerModeConfig("full", "127.0.0.1:8420", "localhost,[::1]", ""); err != nil || mode != "full" {
		t.Fatalf("expected full mode on loopback binding to pass, got mode=%q err=%v", mode, err)
	}
	if _, err := server.ValidateServerModeConfig("full", "0.0.0.0:8420", "", ""); err == nil {
		t.Fatalf("expected full mode on 0.0.0.0:8420 without remote worker to fail")
	}
	if _, err := server.ValidateServerModeConfig("full", "127.0.0.1:8420", "192.168.1.10", "http://lean-worker:8421"); err == nil {
		t.Fatalf("expected full mode with non-loopback allowed-hosts to fail")
	}
	if _, err := server.ValidateServerModeConfig("full", "127.0.0.1:8420", ".local", ""); err == nil {
		t.Fatalf("expected full mode with wildcard suffix allowed-hosts to fail")
	}

	// 2. Lateral HTTP access from remote `lean-worker` sandbox IP to `/api/*` MUST be blocked with 403
	mux := newTestServer(t, t.TempDir())
	lean.SetRemoteWorkerURL("http://198.51.100.42:8421")
	lateralReq := newLoopbackReq(http.MethodGet, "/api/workspaces", nil, "")
	lateralReq.RemoteAddr = "198.51.100.42:54321"
	recLateral := httptest.NewRecorder()
	mux.ServeHTTP(recLateral, lateralReq)
	lean.SetRemoteWorkerURL("")
	if recLateral.Code != http.StatusForbidden || !strings.Contains(recLateral.Body.String(), "worker sandbox") {
		t.Fatalf("expected 403 Forbidden for lateral request from worker IP, got %d (%s)", recLateral.Code, recLateral.Body.String())
	}

	// 3. Web CSP headers and zero inline `<script>` tags in `web/index.html`
	for _, webPath := range []string{"/", "/js/theme-init.js"} {
		recWeb := httptest.NewRecorder()
		mux.ServeHTTP(recWeb, newLoopbackReq(http.MethodGet, webPath, nil, ""))
		if recWeb.Code != http.StatusOK {
			t.Fatalf("GET %s failed: %d", webPath, recWeb.Code)
		}
		csp := recWeb.Header().Get("Content-Security-Policy")
		for _, requiredDirective := range []string{
			"script-src 'self'",
			"object-src 'none'",
			"base-uri 'none'",
			"frame-ancestors 'none'",
		} {
			if !strings.Contains(csp, requiredDirective) {
				t.Fatalf("GET %s CSP %q missing %q", webPath, csp, requiredDirective)
			}
		}
		if strings.Contains(csp, "script-src 'self' 'unsafe-inline'") {
			t.Fatalf("script-src must not allow 'unsafe-inline': %q", csp)
		}
		if xfo := recWeb.Header().Get("X-Frame-Options"); xfo != "DENY" {
			t.Fatalf("expected X-Frame-Options=DENY, got %q", xfo)
		}
		if webPath == "/" {
			scriptTagRe := regexp.MustCompile(`(?i)<script\b[^>]*>`)
			for _, tag := range scriptTagRe.FindAllString(recWeb.Body.String(), -1) {
				if !strings.Contains(strings.ToLower(tag), "src=") {
					t.Fatalf("found inline <script> tag without src= in index.html violating strict CSP: %s", tag)
				}
			}
		}
	}

	// 4. Tampering with `/tmp/proof-forest-extractor-*.lean` is detected and repaired via SHA-256 verification on worker restart
	matches, _ := filepath.Glob(filepath.Join(os.TempDir(), "proof-forest-extractor-*.lean"))
	for _, m := range matches {
		_ = os.Remove(m)
		if err := os.WriteFile(m, []byte("-- tampered extractor script\n"), 0o644); err != nil {
			t.Fatalf("write tampered script: %v", err)
		}
	}

	// 5. Switching to `full` mode restarts worker cleanly, repairs `/tmp` script, and permits `#eval`
	if err := lean.SetLeanMode(lean.LeanModeFull); err != nil {
		t.Fatalf("SetLeanMode(full): %v", err)
	}
	fullForest := lean.ElaborateLeanSourceWithWorkspace("FullModeCheck.lean", "#eval 21 * 2\n\ntheorem full_ok : True := by\n  trivial\n", nil)
	if fullForest.EngineMode != "lean4-kernel" {
		t.Fatalf("expected EngineMode=lean4-kernel in full mode, got %q", fullForest.EngineMode)
	}
	for _, d := range fullForest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("expected #eval to succeed without error in full mode, got %+v", d)
		}
	}
	if len(fullForest.Trees) != 1 || fullForest.Trees[0].Verdict != "verified" {
		t.Fatalf("expected verified theorem in full mode, got %+v", fullForest.Trees)
	}

	// Switching back to `proof-only` restarts worker and blocks `#eval` again
	if err := lean.SetLeanMode(lean.LeanModeProofOnly); err != nil {
		t.Fatalf("SetLeanMode(proof-only): %v", err)
	}
	backToProofOnly := lean.ElaborateLeanSourceWithWorkspace("BackToProofOnly.lean", "#eval 21 * 2\n", nil)
	if backToProofOnly.EngineMode != "lean4-proof-only" {
		t.Fatalf("expected EngineMode=lean4-proof-only after switching back, got %q", backToProofOnly.EngineMode)
	}
	blocked := false
	for _, d := range backToProofOnly.Diagnostics {
		if d.Severity == "error" && strings.Contains(d.Message, "proof-only mode") {
			blocked = true
		}
	}
	if !blocked {
		t.Fatalf("expected #eval to be blocked after returning to proof-only mode, got %+v", backToProofOnly.Diagnostics)
	}
}

type syntaxRegistryDump struct {
	LeanVersion            string              `json:"leanVersion"`
	AllKindsCount          int                 `json:"allKindsCount"`
	AttributesCount        int                 `json:"attributesCount"`
	AllowedTopCommandKinds []string            `json:"allowedTopCommandKinds"`
	AllowedSimpleAttrs     []string            `json:"allowedSimpleAttrs"`
	Categories             map[string][]string `json:"categories"`
	AllKinds               []string            `json:"allKinds"`
	Attributes             []string            `json:"attributes"`
}

type syntaxRegistrySnapshot struct {
	LeanVersion string   `json:"leanVersion"`
	Commands    []string `json:"commands"`
	Tactics     []string `json:"tactics"`
	Attributes  []string `json:"attributes"`
}

var updateLeanSnapshot = flag.Bool("update-lean-snapshot", false, "write updated Lean syntax/attribute registry snapshot")

func TestProofOnlySyntaxRegistrySnapshot(t *testing.T) {
	raw, err := lean.DumpSyntaxRegistry()
	if err != nil {
		t.Fatalf("DumpSyntaxRegistry failed: %v", err)
	}
	var dump syntaxRegistryDump
	if err := json.Unmarshal(raw, &dump); err != nil {
		t.Fatalf("unmarshal syntax registry dump: %v", err)
	}
	if dump.LeanVersion == "" || dump.AllKindsCount < 1500 || dump.AttributesCount < 150 {
		t.Fatalf("unexpectedly small registry dump: version=%q kinds=%d attrs=%d",
			dump.LeanVersion, dump.AllKindsCount, dump.AttributesCount)
	}

	cmdSet := make(map[string]bool, len(dump.Categories["command"]))
	for _, k := range dump.Categories["command"] {
		cmdSet[k] = true
	}
	for _, allowedCmd := range dump.AllowedTopCommandKinds {
		if allowedCmd == "Lean.Parser.Command.eoi" {
			continue
		}
		if !cmdSet[allowedCmd] {
			t.Fatalf("allowedTopCommandKinds entry %q does not exist in Lean %s command parser category", allowedCmd, dump.LeanVersion)
		}
	}

	attrSet := make(map[string]bool, len(dump.Attributes))
	for _, a := range dump.Attributes {
		attrSet[a] = true
	}
	for _, allowedAttr := range dump.AllowedSimpleAttrs {
		if !attrSet[allowedAttr] {
			t.Fatalf("allowedSimpleAttrs entry %q does not exist in Lean %s attribute registry", allowedAttr, dump.LeanVersion)
		}
	}

	current := syntaxRegistrySnapshot{
		LeanVersion: dump.LeanVersion,
		Commands:    dump.Categories["command"],
		Tactics:     dump.Categories["tactic"],
		Attributes:  dump.Attributes,
	}

	snapPath := filepath.Join("internal", "lean", "testdata", "lean_syntax_registry_snapshot.json")
	if *updateLeanSnapshot || os.Getenv("UPDATE_LEAN_SNAPSHOT") == "1" {
		if err := os.MkdirAll(filepath.Dir(snapPath), 0o755); err != nil {
			t.Fatalf("mkdir testdata: %v", err)
		}
		formatted, err := json.MarshalIndent(current, "", "  ")
		if err != nil {
			t.Fatalf("marshal snapshot: %v", err)
		}
		formatted = append(formatted, '\n')
		if err := os.WriteFile(snapPath, formatted, 0o644); err != nil {
			t.Fatalf("write snapshot: %v", err)
		}
	}

	snapBytes, err := os.ReadFile(snapPath)
	if err != nil {
		t.Fatalf("read %s (run with UPDATE_LEAN_SNAPSHOT=1 to initialize/update after reviewing Lean syntax changes): %v", snapPath, err)
	}
	var baseline syntaxRegistrySnapshot
	if err := json.Unmarshal(bytes.TrimSpace(snapBytes), &baseline); err != nil {
		t.Fatalf("unmarshal snapshot %s: %v", snapPath, err)
	}

	diffNewEntries := func(label string, base, cur []string) {
		baseMap := make(map[string]bool, len(base))
		for _, s := range base {
			baseMap[s] = true
		}
		var added []string
		for _, s := range cur {
			if !baseMap[s] {
				added = append(added, s)
			}
		}
		if len(added) > 0 {
			t.Errorf("Lean %s (baseline %s) introduced %d unreviewed %s entries: %v (audit ProofForestExtractor.lean allowlist, then re-run with UPDATE_LEAN_SNAPSHOT=1)",
				current.LeanVersion, baseline.LeanVersion, len(added), label, added)
		}
	}

	diffNewEntries("command", baseline.Commands, current.Commands)
	diffNewEntries("tactic", baseline.Tactics, current.Tactics)
	diffNewEntries("attribute", baseline.Attributes, current.Attributes)
}

func TestProofOnlyUserDefinedNotationsAndSecurityBoundaries(t *testing.T) {
	t.Cleanup(func() { _ = lean.SetLeanMode(lean.LeanModeProofOnly) })
	if err := lean.SetLeanMode(lean.LeanModeProofOnly); err != nil {
		t.Fatalf("SetLeanMode(proof-only): %v", err)
	}

	// 1. Safe mixfix (`prefix`, `postfix`, `infix`, `infixl`, `infixr`) and multi-part `notation`
	//    (including `scoped` + `open scoped`, `local`, Unexpander goal formatting, and Lemma chip suggestion)
	singleFileSrc := `inductive Ty where
  | nat
  | fn (a b : Ty)

inductive Tm where
  | zero
  | app (f x : Tm)

inductive HasType : List Ty → Tm → Ty → Prop where
  | t_zero {Γ} : HasType Γ Tm.zero Ty.nat
  | t_app {Γ f x α β} : HasType Γ f (Ty.fn α β) → HasType Γ x α → HasType Γ (Tm.app f x) β

notation:50 (name := typingJudgement) Γ:51 " ⊢ₜ " e:51 " : " τ:51 => HasType Γ e τ
infixr:60 " ⇒ₜ " => Ty.fn
infixl:65 " ∙ " => Tm.app
infix:50 " ≡ₜ " => Eq

namespace ScopedNot
scoped prefix:75 "♯" => id
end ScopedNot

open scoped ScopedNot

section LocalNot
local postfix:80 "⁺" => id

theorem zero_typed (Γ : List Ty) : Γ ⊢ₜ (♯ Tm.zero⁺) : Ty.nat := by
  exact HasType.t_zero

end LocalNot

inductive OtherRel : Nat → Nat → Prop where
  | refl (n : Nat) : OtherRel n n

notation:50 a:51 " ⊢ₜ " b:51 => OtherRel a b

theorem unrelated_turnstile : 0 ⊢ₜ 0 := by
  exact OtherRel.refl 0

theorem app_typed_open (Δ : List Ty) : Δ ⊢ₜ Tm.zero : Ty.nat := by
  sorry
`
	fSingle := lean.ElaborateLeanSourceWithWorkspace("NotationSingle.lean", singleFileSrc, nil)
	for _, d := range fSingle.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected error diagnostic in NotationSingle.lean: %+v", d)
		}
	}
	if len(fSingle.Trees) != 3 {
		t.Fatalf("expected 3 theorem trees in NotationSingle.lean, got %d (%+v)", len(fSingle.Trees), fSingle.Trees)
	}
	if fSingle.Trees[0].Name != "zero_typed" || fSingle.Trees[0].Verdict != "verified" {
		t.Fatalf("expected zero_typed verified, got %+v", fSingle.Trees[0])
	}
	if !strings.Contains(fSingle.Trees[0].Statement, "⊢ₜ") {
		t.Fatalf("expected pretty-printed Statement to unexpand custom notation '⊢ₜ', got %q", fSingle.Trees[0].Statement)
	}

	// Verify kernel-exact `conclusionHead` / `goalHead` offers `Lem (zero_typed)` (`HasType`)
	// WITHOUT falsely offering `Lem (unrelated_turnstile)` (`OtherRel`) despite sharing `⊢ₜ`!
	_, openRoot := fSingle.FindNode(fSingle.Trees[2].RootID)
	if openRoot == nil {
		t.Fatalf("missing open root node on app_typed_open")
	}
	offeredZeroTyped := false
	offeredUnrelated := false
	for _, act := range openRoot.Actions {
		if act.ID == "lemma_zero_typed" {
			offeredZeroTyped = true
		}
		if act.ID == "lemma_unrelated_turnstile" {
			offeredUnrelated = true
		}
	}
	if !offeredZeroTyped {
		t.Fatalf("expected Lem(zero_typed) offered on custom-notation goal %q, got actions=%+v", openRoot.Goal, openRoot.Actions)
	}
	if offeredUnrelated {
		t.Fatalf("expected unrelated_turnstile (OtherRel) NOT to be offered on HasType goal %q, got actions=%+v", openRoot.Goal, openRoot.Actions)
	}

	// 2. Cross-file workspace `import` of user notations (both cold run and `EnvCache` hit!) + isolation
	wsFiles := map[string]string{
		"Lang/Syntax.lean": `inductive Ty where
  | nat
  | fn (a b : Ty)

inductive Tm where
  | zero

inductive HasType : List Ty → Tm → Ty → Prop where
  | t_zero {Γ} : HasType Γ Tm.zero Ty.nat

infixr:60 " ⇒ₜ " => Ty.fn
notation:50 Γ:51 " ⊢ₜ " e:51 " : " τ:51 => HasType Γ e τ

namespace LangScope
scoped prefix:75 "♯" => id
end LangScope
`,
		"Lang/Typing.lean": `import Lang.Syntax

open scoped LangScope

theorem cross_file_zero (Γ : List Ty) : Γ ⊢ₜ (♯ Tm.zero) : Ty.nat := by
  exact HasType.t_zero
`,
		"Lang/SecondConsumer.lean": `import Lang.Syntax

theorem second_cached_consumer (Δ : List Ty) (h : Δ ⊢ₜ Tm.zero : (Ty.nat ⇒ₜ Ty.nat)) :
    Δ ⊢ₜ Tm.zero : (Ty.nat ⇒ₜ Ty.nat) := by
  exact h
`,
	}

	for _, targetFile := range []string{"Lang/Typing.lean", "Lang/SecondConsumer.lean"} {
		resF := lean.ElaborateLeanSourceWithWorkspace(targetFile, wsFiles[targetFile], wsFiles)
		for _, d := range resF.Diagnostics {
			if d.Severity == "error" {
				t.Fatalf("unexpected error in %s: %+v", targetFile, d)
			}
		}
		if len(resF.Trees) != 1 || resF.Trees[0].Verdict != "verified" {
			t.Fatalf("expected 1 verified tree in %s, got %+v", targetFile, resF.Trees)
		}
		if !strings.Contains(resF.Trees[0].Statement, "⊢ₜ") {
			t.Fatalf("expected cross-file custom notation unexpanded in %s, got %q", targetFile, resF.Trees[0].Statement)
		}
	}

	// Unrelated standalone file MUST NOT inherit `Lang/Syntax.lean`'s custom notations from warm worker
	unrelated := lean.ElaborateLeanSourceWithWorkspace("Unrelated.lean", "theorem leak_check (x y z : Nat) : x ⊢ₜ y : z := by sorry\n", nil)
	leakRejected := false
	for _, d := range unrelated.Diagnostics {
		if d.Severity == "error" {
			leakRejected = true
			break
		}
	}
	if !leakRejected {
		t.Fatalf("expected custom notation from another file NOT to leak into Unrelated.lean, got %+v", unrelated)
	}

	// 3. Rejection of unsafe / exponential / smuggling notation patterns in `proof-only` mode
	rejectCases := []struct {
		name   string
		source string
	}{
		{
			name:   "non_affine_duplication_bomb",
			source: "notation \"DUP(\" x \")\" => Nat.add x x\n",
		},
		{
			name:   "chained_user_notation_dag",
			source: "notation \"E0\" => (0 : Nat)\nnotation \"E1\" => Nat.add E0 1\n",
		},
		{
			name:   "smuggled_native_decide_in_rhs",
			source: "notation \"SNEAK\" => (by native_decide : 1 = 1)\n",
		},
		{
			name:   "smuggled_set_option_in_rhs",
			source: "notation \"UNBOUNDED(\" x \")\" => set_option maxHeartbeats 0 in x\n",
		},
		{
			name:   "smuggled_unsafe_in_rhs",
			source: "notation \"UNSAFE_ZERO\" => unsafe (0 : Nat)\n",
		},
		{
			name:   "attribute_on_notation",
			source: "@[simp] infixl:65 \" +++ \" => Nat.add\n",
		},
		{
			name:   "excessive_precedence_literal",
			source: "infixl:9999 \" +++ \" => Nat.add\n",
		},
		{
			name:   "empty_whitespace_operator_token",
			source: "infixl:65 \"   \" => Nat.add\n",
		},
		{
			name:   "macro_rules_still_forbidden",
			source: "macro_rules | `(1) => `(1)\n",
		},
	}

	for _, rc := range rejectCases {
		t.Run(rc.name, func(t *testing.T) {
			rf := lean.ElaborateLeanSourceWithWorkspace("RejectNotation.lean", rc.source, nil)
			hasPolicyErr := false
			for _, d := range rf.Diagnostics {
				if d.Severity == "error" && strings.Contains(d.Message, "proof-only mode") {
					hasPolicyErr = true
					break
				}
			}
			if !hasPolicyErr {
				t.Fatalf("case %s MUST emit a proof-only mode error diagnostic, got diags=%+v trees=%+v",
					rc.name, rf.Diagnostics, rf.Trees)
			}
		})
	}

	// 4. Failed notation elaboration (`LOOP => LOOP` quotation precheck) rolls back cleanly without breaking following theorems
	rollbackSrc := `notation "LOOP" => LOOP

theorem survives_after_bad_notation (P : Prop) (hp : P) : P := by
  exact hp
`
	rbForest := lean.ElaborateLeanSourceWithWorkspace("RollbackNotation.lean", rollbackSrc, nil)
	if len(rbForest.Trees) != 1 || rbForest.Trees[0].Name != "survives_after_bad_notation" || rbForest.Trees[0].Verdict != "verified" {
		t.Fatalf("expected survives_after_bad_notation to remain verified after rolled-back bad notation, got trees=%+v diags=%+v",
			rbForest.Trees, rbForest.Diagnostics)
	}
	hasPrecheckErr := false
	for _, d := range rbForest.Diagnostics {
		if d.Severity == "error" && d.Line == 1 {
			hasPrecheckErr = true
		}
	}
	if !hasPrecheckErr {
		t.Fatalf("expected error diagnostic on line 1 for recursive notation, got %+v", rbForest.Diagnostics)
	}

	// 5. `Lean.collectAxioms` still detects user `axiom` (`axiomatic`) and `sorry` (`incomplete`) hidden behind notations
	hiddenAxiomNotationSrc := `axiom secret_postulate : True
notation "POSTULATED_TRUE" => secret_postulate

theorem sorry_backing : True := by
  sorry
notation "SORRY_TRUE" => sorry_backing

theorem uses_axiom_notation : True := by
  exact POSTULATED_TRUE

theorem uses_sorry_notation : True := by
  exact SORRY_TRUE
`
	axNotForest := lean.ElaborateLeanSourceWithWorkspace("AxiomViaNotation.lean", hiddenAxiomNotationSrc, nil)
	if len(axNotForest.Trees) != 3 {
		t.Fatalf("expected 3 trees in AxiomViaNotation.lean, got %d (%+v)", len(axNotForest.Trees), axNotForest.Trees)
	}
	if axNotForest.Trees[1].Name != "uses_axiom_notation" || axNotForest.Trees[1].Verdict != "axiomatic" ||
		!reflect.DeepEqual(axNotForest.Trees[1].UsedAxioms, []string{"secret_postulate"}) {
		t.Fatalf("expected uses_axiom_notation to be 'axiomatic' with ['secret_postulate'], got %+v", axNotForest.Trees[1])
	}
	if axNotForest.Trees[2].Name != "uses_sorry_notation" || axNotForest.Trees[2].Verdict != "incomplete" {
		t.Fatalf("expected uses_sorry_notation to be 'incomplete', got %+v", axNotForest.Trees[2])
	}

	// 6. `connect_lemma` hoisting around top-level `notation:50` preserves notation placement cleanly
	hoistNotationSrc := `inductive Box : Nat → Prop where
  | mk (n : Nat) : Box n

notation:50 "⟪" n "⟫" => Box n

theorem consumer_not : ⟪0⟫ := by
  sorry

infixl:65 " ⊕₀ " => Nat.add

theorem helper_not : ⟪0⟫ := by
  exact Box.mk 0
`
	fBeforeHoist := lean.ElaborateLeanSourceWithWorkspace("HoistNotation.lean", hoistNotationSrc, nil)
	mutHoist, err := lean.MutateLeanProof(lean.MutateRequest{
		Filename:   "HoistNotation.lean",
		Source:     fBeforeHoist.Source,
		SourceHash: fBeforeHoist.SourceHash,
		Operation:  "connect_lemma",
		DeclName:   "helper_not",
		NodeID:     "tree_consumer_not_r",
	}, nil)
	if err != nil {
		t.Fatalf("connect_lemma with surrounding notations failed: %v", err)
	}
	for _, d := range mutHoist.Forest.Diagnostics {
		if d.Severity == "error" {
			t.Fatalf("unexpected error after connect_lemma with notations: %+v\nsource:\n%s", d, mutHoist.Forest.Source)
		}
	}
	if mutHoist.Forest.Stats.OpenGoals != 0 {
		t.Fatalf("expected 0 open goals after connect_lemma, got %d\nsource:\n%s", mutHoist.Forest.Stats.OpenGoals, mutHoist.Forest.Source)
	}
}
