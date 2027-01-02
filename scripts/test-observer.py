"""Run with python3 scripts/test-observer.py on a trusted checkout with Lean installed."""
from pathlib import Path
import subprocess
import tempfile
import unittest


class Observer(unittest.TestCase):
    def test_forms(self):
        # One file per process, as in the manual sample. Only the Lean distribution is needed.
        good = """import Lean
@[reducible] def myNat := Nat
local notation "MyN" => myNat
local infix:60 " ⊞ " => Nat.add
@[simp] theorem my_sum : (1 ⊞ 2 : MyN) = 3 := by
  set_option maxHeartbeats 300000 in rfl
attribute [local simp] my_sum
"""
        cases = [
            (good, 0, "complete"),
            ("module\npublic import Init", 0, "complete"),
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


if __name__ == "__main__":
    unittest.main()
