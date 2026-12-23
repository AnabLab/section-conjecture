import SectionConjecture.LogBound.RowLaws.Reports

/-!
# Reading both signed trials directly from the original list

Lemmas 22.4 and 23.2, §23.8. A mesh point specifies an
entry on the finite list of reports. The block is evaluated
at the original retained rotation, with no choice of units.
-/

namespace SectionConjecture.LogBound.OperandTests

noncomputable section

open Filter Topology Flags Volume Sampling Construction Planning JointPlan RowLaws
open scoped Classical

variable {B : Model} {h d q N n b m j : ℕ} {v : RowLaws.Batch B h N q}
  {r : Reports v} {sel : ℕ → ℕ} {a : Test}
  {u : (v.stage.T.retain sel).experiment.Outcome}
  {I : Type} {A : I → Decay} {σ Rp Rc W : ℝ} {t : Thresholds A σ}

/-- One position with the required number of samples. -/
abbrev Position (r : Reports v) (m b n : ℕ) :=
  {k : r.I m b // r.length m b k = n}

/-- The original report in the requested size. -/
def probe (z : Position r m b n) : Probe v.stage.setup m b n :=
  z.property ▸ (r.report m b z.val).probe

/-- The dependent cast does not change the position in
the original catalogue. -/
theorem registered (z : Position r m b n) :
    ⟨n, probe z⟩ ∈ r.book.entries m b := by
  obtain ⟨k, rfl⟩ := z
  exact ⟨k, rfl⟩

/-- The ledger addresses are required on a tail of the
successful rotations. The same mesh is used at every index. -/
structure Lookup (r : Reports v) (sel : ℕ → ℕ)
    (u : (v.stage.T.retain sel).experiment.Outcome) (m j : ℕ)
    (a : Test) (n : ℕ) (Rp Rc W : ℝ) (t : Thresholds A σ) where
  active : ℕ → Prop
  covered : ∀ᶠ i in u.cloud, u.ok m i j → active i
  key : ∀ i, active i → t.mesh.Q → Position r m (sel (u.index i)) n
  same : ∀ i h q,
    let z := probe (key i h q)
    z.a = a ∧ z.q = q.val ∧ z.Rp = Rp ∧ z.Rc = Rc ∧ z.weight = W ∧ z.allowance ≤ t.allowance

namespace Lookup

variable (f : Lookup r sel u m j a n Rp Rc W t)

/-- Outside the required tail the value is unused. A chosen
receiver tuple will force activity on the common ultrafilter. -/
def block (q : t.mesh.Q) (i : ℕ) : Signed.Block n :=
  if h : f.active i then
    (probe (f.key i h q)).read (JointPlan.sample v.stage.setup sel u i j)
  else ⟨⟨0, 0⟩, ⟨0, 0⟩, 0, 0, 0⟩

/-- Compute all trial entries at their own thresholds. -/
def trials (hW : 0 < W) : Signed.Trials n t :=
  ⟨fun _ => W, fun _ => hW, f.block⟩

/-- A lookup gives the registration required by the joint
plan, including the exact arithmetic block equality. -/
theorem uses (hW : 0 < W) : Uses r.book sel u m j a Rp Rc (f.trials hW) := by
  filter_upwards [f.covered] with i hi ho q
  have hk := hi ho
  obtain ⟨ha, hq, hp, hc, hw, ht⟩ := f.same i hk q
  refine ⟨probe (f.key i hk q), registered _, ha, hq, hp, hc, hw, ht, ?_⟩
  simp [trials, block, hk]

/-- The same trial value is exactly this report on the
filter used for the actual receiver evaluations. -/
theorem read (h : ∀ᶠ i in u.cloud, u.ok m i j) :
    ∀ᶠ i in u.cloud, ∃ hi : f.active i, ∀ q,
      f.block q i = (probe (f.key i hi q)).read (JointPlan.sample v.stage.setup sel u i j) := by
  filter_upwards [f.covered, h] with i hi ho
  exact ⟨hi ho, fun _ => dite_eq_left (hi ho)⟩

end Lookup

/-- Use two sets of addresses on the same catalogue,
mesh, price scales, phase and restoring factor. -/
def pair (hW : 0 < W) (x y : Lookup r sel u m j a n Rp Rc W t) :
    Pair r.book sel u m j a n σ :=
  ⟨I, A, t, Rp, Rc, x.trials hW, y.trials hW, x.uses hW, y.uses hW⟩

end
end SectionConjecture.LogBound.OperandTests
