"""Run with python3 scripts/test-observer.py on a trusted checkout with Lean installed."""
from pathlib import Path
import os
import subprocess
import tempfile
import unittest


class Observer(unittest.TestCase):
    def check_registry(self, imports, kinds, cases=""):
        source = Path("scripts/ObserveCompilation.lean").read_text()
        check = """
run_cmd do
  let env ← getEnv
  for k in ObserveCompilation.KINDS do
    unless Lean.Parser.isValidSyntaxNodeKind env k do
      throwError "Unregistered syntax kind {k}"
"""
        with tempfile.TemporaryDirectory(dir=".") as tmp:
            path = Path(tmp, "Registry.lean")
            path.write_text(imports + source + check.replace("KINDS", kinds) + cases)
            subprocess.run(["lean", "-j2", "-DElab.async=false", path], check=True, timeout=120)

    def test_lean_kinds(self):
        self.check_registry("", "coreKinds")

    @unittest.skipUnless(os.environ.get("OBSERVER_DEPS"), "use OBSERVER_DEPS=1 lake env python3 scripts/test-observer.py")
    def test_all_kinds(self):
        self.check_registry("""import Mathlib
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Arithmetic
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Transfer
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Syntax
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Eventually
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Basic
""", "allowed", """
open scoped OAI.AlgebraicGeometry.ZilberPink.Nonstandard
run_cmd do
  let env ← getEnv
  for (src, ok) in [("eventually M => transfer +merge [h]", true), ("transfer +keep", false),
      ("transfer +contextual", false), ("transfer +merge [by trace 1; trivial]", false)] do
    let .ok stx := Lean.Parser.runParserCategory env `tactic src | throwError "Cannot parse {src}"
    let result := ObserveCompilation.inspect ObserveCompilation.allowed stx false
    unless result.reports.isEmpty == ok do throwError "Unexpected decision for {src}"
""")

    def test_survey(self):
        with tempfile.TemporaryDirectory(dir=".") as tmp:
            path = Path(tmp, "Survey.lean")
            source = """import Lean
local notation "MyN" => Nat
example : Array MyN := #[1]
example : Option MyN := do return 1
"""
            def survey(extra):
                path.write_text(source + extra)
                return subprocess.run(["lean", "-j2", "-DElab.async=false", "--run",
                                       "scripts/ObserveCompilation.lean", "--survey", path],
                                      text=True, capture_output=True, timeout=90)

            result = survey("example : True := trivial")
            self.assertEqual(result.returncode, 10, result)
            self.assertIn("review syntax «term#[_,]» at line 3", result.stdout)
            self.assertIn("review syntax Lean.Parser.Term.do at line 4", result.stdout)
            self.assertNotIn("ObserveCompilation complete", result.stdout)
            self.assertNotIn("after an unlisted tactic", result.stdout)
            marked = survey('example : True := by trace "note"; trivial\nexample : Array Nat := #[2]')
            self.assertEqual(marked.returncode, 10, marked)
            self.assertLess(marked.stdout.index("after an unlisted tactic at line 5"),
                            marked.stdout.index("review syntax «term#[_,]» at line 6"))
            self.assertEqual(survey("example : False := True.intro").returncode, 12)
            stop = survey("set_option pp.all true\nexample : False := True.intro")
            self.assertEqual(stop.returncode, 10, stop)
            self.assertIn("review option pp.all at line 5", stop.stdout)

    def test_forms(self):
        # One file per process, as in the manual sample. Only the Lean distribution is needed.
        good = """import Lean
@[reducible] def myNat := Nat
local notation "MyN" => myNat
local infix:60 " ⊞ " => Nat.add
@[simp] theorem my_sum : (1 ⊞ 2 : MyN) = 3 := by
  set_option maxHeartbeats 300000 in rfl
attribute [local simp] my_sum
universe u
variable {α : Sort (u+1)}
example (p : Nat × Nat) : p.1 = p.1 := rfl
example : 1 = 1 := calc 1 = 1 := rfl
example (p : Prop) (hp : p) : p := ‹p›
example : False → Nat := nofun
example : ∀ x ≠ (0 : Nat), True := by
  intro x hx
  have ⟨_, h⟩ := And.intro hx hx
  try (replace h : x ≠ 0 := h; skip)
  show True
  repeat trivial
example : True := by simp +contextual (disch := assumption)
example : True := open Nat in trivial
example : True := by open Nat in exact True.intro
class Plain where n : Nat
@[instance 100] def plain : Plain := ⟨0⟩
example : True := by sorry
"""
        cases = [
            (good, 0, "complete"),
            ("module\npublic import Init", 0, "complete"),
            ('local notation "MyN" => Nat\nexample : Array MyN := #[1]', 10, "review syntax «term#[_,]»"),
            ("example : True := by simp +singlePass", 10, "review tactic configuration"),
            ("example : True := by simp +merge", 10, "review tactic configuration"),
            ("@[instance high] def priority : Inhabited Nat := ⟨0⟩", 10, "review attribute"),
            ("example : Array Nat := #[1]\nexample : False := True.intro", 10, "review syntax"),
            ("example : True := by decide +kernel", 10, "review tactic configuration"),
            ("prelude", 10, "review prelude"),
            ("import Other", 10, "review import name"),
            ("module\nmeta import Init", 10, "review import modifier"),
            ("module\nimport all Init", 10, "review import modifier"),
            ("import Init.AbsentExample", 13, "error"),
            ("example : False := True.intro", 12, "error"),
            ("example : := trivial", 11, "error"),
            ("initialize a : Nat ← pure 7", 10, "review command"),
            ("structure S where\n  n : Nat\n  deriving Repr", 10, "review deriving"),
            ("@[inline] def hello : Nat := 3", 10, "review attribute"),
            ("@[simp 900] theorem ok : True := trivial", 10, "review attribute"),
            ("attribute [-simp] Nat.add_zero", 10, "review remove attribute"),
            ("set_option allowUnsafeReducibility true", 10, "review option allowUnsafeReducibility"),
            ("example : True := by set_option pp.all false in trivial", 10, "review option pp.all"),
            ("example : True := set_option pp.all false in trivial", 10, "review option pp.all"),
            ("example : True := by trace \"example\"; trivial", 10, "review syntax"),
            ("example : Option Nat := do return 1", 10, "review syntax"),
            ('local notation "MyN" => fun n => $n', 10, "review notation antiquotation"),
            ('local notation "MyN" => by trace "example"; exact Nat', 10, "review syntax"),
            ('local notation "My--N" => Nat', 10, "review notation token"),
        ]
        with tempfile.TemporaryDirectory(dir=".") as tmp:
            path = Path(tmp, "Example.lean")
            for source, code, marker in cases:
                with self.subTest(source=source):
                    path.write_text(source + "\n")
                    result = subprocess.run(["lean", "-j2", "-DElab.async=false", "--run",
                                             "scripts/ObserveCompilation.lean", path], text=True,
                                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90)
                    self.assertEqual(result.returncode, code, result.stdout)
                    self.assertIn(marker, result.stdout)
                    if code == 0:
                        for phase in ("imports", "inspection", "commands"):
                            self.assertRegex(result.stdout, rf"ObserveCompilation {phase} [0-9]+ ms")


if __name__ == "__main__":
    unittest.main()
