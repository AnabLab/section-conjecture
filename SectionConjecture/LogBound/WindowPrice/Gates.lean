import SectionConjecture.LogBound.WindowPrice.Strike
import SectionConjecture.LogBound.Gain.Restore

/-!
# Restore the gates on the two operands of a scored family

Equations (22.1) `eq:sign5` and (22.3) `eq:actionmatrix`.
We compare [S] lattice images with the same four inputs on each side.
The intertwining identities are imposed on the individual projectors,
before taking a volume or a difference.
-/

open Matrix

namespace SectionConjecture.LogBound.WindowPrice

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open OAI.Analysis Filter Topology
open scoped Classical

open Output Output.Family Scored

variable {ι α : Type} {W : Env ι} {R : Reg ι} {u v : Term α}

variable {Y Z A B : Presentation.Frame ι}

/-- The two invertible last gates on each full register. -/
abbrev Gates (R : Reg ι) := ∀ i, Bool → (Matrix (R i) (R i) ℂ)ˣ

/-- Underlying row operation, retaining the chosen side. -/
def gate (L : Gates R) (b : Bool) : Mats R.toFrame R.toFrame :=
  fun i => (L i b).val

/-- Surjectivity required for the image in the presentation lattice. -/
theorem gate_surj (L : Gates R) (b : Bool) (i : ι) : Surj (gate L b i) :=
  Matrix.mulVec_surjective_iff_isUnit.mpr (L i b).isUnit

variable (S : Family W R u v) (L : Gates R)
  (c : Gain.Cut R.toFrame Y A) (e : Gain.Cut R.toFrame Z B)

/-- The last gates take the given fill maps to the required projections
on the output. Only the first future and second nonpast occur. -/
def Aligned : Prop :=
  ∀ᶠ i in W.U, c.future i * gate L false i = gate L false i * (S.T i).P false ∧
    e.nonpast i * gate L true i = gate L true i * (S.T i).P true

/-- The same intertwinings work at every threshold. -/
theorem aligned_strike (q : ℝ) :
    Aligned (strike S q) L c e ↔ Aligned S L c e := Iff.rfl

variable [Presentation.Sound]

/-- The actual operand after the last gate, before reading any window. -/
def operand (b : Bool) (a : Term α) : Lat W (pair R).bulk R :=
  (S.series.nested a).lat.push R.toFrame (gate L b) (gate_surj L b)

/-- The independently generated bound on the corresponding side. -/
def bound (b : Bool) : Lat W (pair R).bulk R :=
  (S.base b).lat.push R.toFrame (gate L b) (gate_surj L b)

/-- Price of the independent image in terms of the two restored inputs
and the two fills, for an arbitrary off-diagonal block. -/
theorem volume (h : Aligned S L c e) (D : Mats R.toFrame R.toFrame) :
    vol (S.independent L D).lat =
      vol (c.pair e (operand S L false u) (bound S L false)
        (operand S L true v) (bound S L true) D) := by
  rw [S.formula]
  refine c.volume_image e _ _ _ _ D (gate L false) (gate L true)
    (gate_surj L false) (gate_surj L true)
    (fun i => (Equiv.boolProdEquivSum (R i)).symm) _ _ ?_
  filter_upwards [h] with i hi
  rw [c.restored_eq e D (gate L false) (gate L true)
    (fun j => (S.T j).P false) (fun j => (S.T j).P true) i hi.1 hi.2]
  rfl

/-- The direct image at strike `q` shifts only the second operand
and its bound. All four lattices on the right precede the strike. -/
theorem volume_strike (h : Aligned S L c e) (q : ℝ) (D : Mats R.toFrame R.toFrame) :
    vol ((strike S q).independent L D).lat =
      vol (c.pair e (operand S L false u) (bound S L false)
        (shift (operand S L true v) (-q)) (shift (bound S L true) (-q)) D) := by
  rw [volume (strike S q) L c e ((aligned_strike S L c e q).mpr h)]
  unfold operand bound
  rw [strike_operand, strike_first, strike_second, strike_series, Lat.push_shift, Lat.push_shift]

/-- An upper bound before a last gate is also an upper bound after it. -/
theorem operand_le {b : Bool} {a : Term α} (h : (S.series.nested a).lat ≤ (S.base b).lat) :
    operand S L b a ≤ bound S L b :=
  Lat.push_mono h ..

end
end SectionConjecture.LogBound.WindowPrice
