import SectionConjecture.LogBound.SeedEstimates.FiniteDeskMarks
import SectionConjecture.LogBound.AbelianPanel.ShiftedGrowth

/-!
# Finite regular origins on the chosen spread

Select actual marks above one point of the fibre. The common
exponential on that fibre makes the logarithm at the selected mark
a reference for every point, including those on the other sheets.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open AlgebraicGeometry OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open AGp AbelianPanel

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {K : IntermediateField ℚ ℂ} {D : Desk K}
    [StronglyLocallyContractibleSpace D.Pt] [ConnectedSpace D.Pt]
    {H : Hall} {G : AGp (Sp H.E)} {E : G.VecExt}
    {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))} [ExpTheory]

set_option maxHeartbeats 400000 in
omit [ExpTheory] in
/-- Specialize `common` using the torsion and covering clauses of
`spread_reference_origins`. Only one fixed fibre point is used to
choose the marks, irrespective of the number of other lifts. -/
theorem regular_origin_marks
    (L : C(H.Mark, E.total.Lie (AbelianPanel.base H)))
    (hL : ∀ o, E.total.exp (AbelianPanel.base H) (L o) = atMark E.total Z o)
    (r : Pass D H) (x : D.A) {I : Type} (v : I → D.A →+* k) (i₀ : I)
    (reg : v i₀ x ≠ 0) (valid : (k →+* ℂ) → Prop) (existsPlace : ∃ ψ, valid ψ)
    (n : ℕ)
    (common : ∀ ψ, valid ψ → ∃ z : E.total.Lie (AbelianPanel.base H),
      n • E.total.exp (AbelianPanel.base H) z = 0 ∧ (∀ i, OverGround D (ψ.comp (v i))) ∧
      ∀ (i : I) (o : D.Mark), D.eval o = ψ.comp (v i) →
        E.total.exp (AbelianPanel.base H) z = atMark E.total Z (r.lift o)) :
    ∃ (J : Type) (_ : Finite J) (_ : Nonempty J) (o : J → D.Mark),
      (∀ j, D.eval (o j) x ≠ 0 ∧ n • E.total.exp (AbelianPanel.base H) (L (r.lift (o j))) = 0 ∧
        ∃ ψ, valid ψ ∧ OverGround D (ψ.comp (v i₀)) ∧ D.eval (o j) = ψ.comp (v i₀)) ∧
      ∀ ψ, valid ψ → ∃ j, D.eval (o j) = ψ.comp (v i₀) ∧
        (∀ i, OverGround D (ψ.comp (v i))) ∧
        ∀ (i : I) (y : D.Mark), D.eval y = ψ.comp (v i) →
          E.total.exp (AbelianPanel.base H) (L (r.lift (o j))) = atMark E.total Z (r.lift y) := by
  obtain ⟨ψ₀, hψ₀⟩ := existsPlace
  obtain ⟨_, _, ground, _⟩ := common ψ₀ hψ₀
  obtain ⟨J, fin, _, y, hx, _, hit⟩ := finite_desk_marks (D := D)
    (fun _ : Unit => v i₀) x x (fun _ => reg) (fun _ => reg) ⟨(), ψ₀, ground i₀⟩
  let : Finite J := fin
  let S := {j : J | ∃ ψ, valid ψ ∧ D.eval (y j) = ψ.comp (v i₀)}
  obtain ⟨j₀, eq₀⟩ := hit ψ₀ () (ground i₀)
  refine ⟨S, inferInstance, ⟨⟨j₀, ψ₀, hψ₀, eq₀⟩⟩, fun j => y j.val, ?_, ?_⟩
  · intro j
    obtain ⟨ψ, hψ, eq⟩ := j.property
    obtain ⟨z, torsion, lift, same⟩ := common ψ hψ
    refine ⟨hx j.val, ?_, ψ, hψ, lift i₀, eq⟩
    rw [hL, ← same i₀ (y j.val) eq]
    exact torsion
  · intro ψ hψ
    obtain ⟨z, _, lift, same⟩ := common ψ hψ
    obtain ⟨j, eq⟩ := hit ψ () (lift i₀)
    refine ⟨⟨j, ψ, hψ, eq⟩, eq, lift, ?_⟩
    intro i o ho
    rw [hL, ← same i₀ (y j) eq]
    exact same i o ho

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
