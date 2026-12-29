import SectionConjecture.LogBound.PlaneAnchor.BranchLabels
import SectionConjecture.LogBound.PlaneAnchor.FamilyAxes

/-!
# The branch parameters on the full inverse image of the singular locus

In trperiod, Lemma `lem:gen`, C2.12–16, the two sides of each node
are numbered by their incidences. Transfer those same coordinates to
the punctures on the normalization before choosing the radii of the
exterior paths and the boundary circles.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry CategoryTheory Smoothing
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems

private theorem reindex_parameters {D T : Type} [TopologicalSpace D] [Plots D] {V : Set D}
    (l : T ≃ ↥V) {z : T → D} (atPoint : ∀ i, (l i).val = z i)
    (m : ∀ i, BranchParam (z i)) :
    ∃ a : ∀ j : V, BranchParam j.val, ∀ i, (a (l i)).map = (m i).map := by
  have eq (j : V) : z (l.symm j) = j.val := by rw [← atPoint, l.apply_symm_apply]
  refine ⟨fun j => ⟨(m (l.symm j)).map, (m (l.symm j)).center.trans (eq j),
    (m (l.symm j)).iso, (m (l.symm j)).disk⟩, fun i => ?_⟩
  change (m (l.symm (l i))).map = _
  rw [l.symm_apply_apply]

namespace Relative.PlaneSpread.Source.FamilyAxes

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} {r : W.Restriction J} {x : J.Pt}
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {e : B → J.A →+* ℂ} {p : B} {b : PlaneEquation.Terms d → J.A}
    (D : FamilyAxes r x e p b)

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "pt" => J.seat x

/-- Cover both sets of punctures exactly. On the curve there are two
points for every self-node, on the line one for every attachment and P. -/
theorem branch_domains :
    let curve := (r.I.c ≫ r.I.π).an pt ⁻¹' Set.range (r.I.i.an pt)
    let line := (r.I.l ≫ r.I.π).an pt ⁻¹' Set.range (r.I.i.an pt)
    ∃ (a : (Option G ⊕ {i // pencilSigns S i ≠ 1}) ≃ ↥curve)
      (l : Option {i // pencilSigns S i = 1} ≃ ↥line)
      (c : ∀ j : curve, BranchParam j.val) (k : ∀ j : line, BranchParam j.val),
      (∀ i, (a (.inl i)).val = upperEnd r x i ∧ (c (a (.inl i))).map = (D.high i).map) ∧
      (∀ i, (a (.inr i)).val = selfEnd r x i ∧
        (c (a (.inr i))).map = (D.self i).lower.map) ∧
      (∀ i, (l i).val = lineEnd r x i ∧ (k (l i)).map = (D.line i).lower.map) := by
  intro curve line
  obtain ⟨F⟩ := cut_labels r x
  obtain ⟨a, l, up, low, j⟩ := r.I.branch_labels pt (fun i => pencilSigns S i = 1)
    F.nodes (upperEnd r x) (selfEnd r x) (lineEnd r x)
    (F.upper r x) (F.lower_self r x) (F.lower_line r x)
  let z := Sum.elim (upperEnd r x) (selfEnd r x)
  have point (i) : (a i).val = z i := by
    cases i with
    | inl e => exact up e
    | inr e => exact low e
  let u : ∀ i, BranchParam (z i)
    | .inl i => D.high i
    | .inr i => (D.self i).lower
  obtain ⟨c, hc⟩ := reindex_parameters a point u
  obtain ⟨k, hk⟩ := reindex_parameters l j (fun i => (D.line i).lower)
  exact ⟨a, l, c, k, fun i => ⟨up i, hc (.inl i)⟩, fun i => ⟨low i, hc (.inr i)⟩,
    fun i => ⟨j i, hk i⟩⟩

end Relative.PlaneSpread.Source.FamilyAxes
end SectionConjecture.LogBound.PlaneAnchor
