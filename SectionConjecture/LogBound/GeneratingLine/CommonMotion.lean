import SectionConjecture.LogBound.TraceCharts.LeftBranch
import SectionConjecture.LogBound.MarkedCharts.ReturnLift

/-!
# One base motion for all the ordered detectors

For #2098 and #3672, doubt 1, trmark 155–220. Choose the closed
chart and continuation through a given mark on the original spread.
Each detector then uses its own ordering over this same family.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open Metric MvPolynomial Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {k E : Type} [Field k] [CommRing E] {g : ℕ}

/-- The motion itself is fixed on the large ball. A finite list of smaller
radii, from the different ordered windows, does not change its marks. -/
theorem common_motion (f : MvPolynomial (Fin g) k →+* E) (hf : f.Etale)
    (z : E →+* ℂ) (σ : k →+* ℂ) (hz : ∀ a, z (f (C a)) = σ a) :
    ∃ (u : (Fin g → ℂ) → E →+* ℂ) (ε : ℝ) (_ : 0 < ε),
      u 0 = z ∧
      (∀ t a, u t (f (C a)) = σ a) ∧
      (∀ t ∈ closedBall 0 ε, ∀ j, u t (f (X j)) = z (f (X j)) + t j) ∧
      (∀ b, ContinuousOn (fun t => u t b) (closedBall 0 ε)) ∧
      ∀ (H : Hall) (i : H.A →+* E) (y₀ : H.Mark), H.eval y₀ = z.comp i →
        ∃! y : C(↥(closedBall (0 : Fin g → ℂ) ε), H.Mark),
          (∀ h, y ⟨0, h⟩ = y₀) ∧ (∀ t, H.eval (y t) = (u t.val).comp i) ∧
            IsCompact (Set.range y) := by
  let : Algebra k ℂ := σ.toAlgebra
  let : Algebra k E := (f.comp C).toAlgebra
  let a (j : Fin g) := f (X j)
  have eq : (aeval (R := k) a).toRingHom = f := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C]
      rfl
    · exact fun j => aeval_X _ _
  let point : E →ₐ[k] ℂ := { z with commutes' := hz }
  obtain ⟨v, start, near⟩ := TraceCharts.EtaleLift.exists_branch a (eq.symm ▸ hf) point
  obtain ⟨ε, pos, sub⟩ := nhds_basis_closedBall.mem_iff.mp near
  have cont (b) : ContinuousOn (fun t => v t b) (closedBall 0 ε) :=
    fun t ht => ((sub ht).2 b).continuousAt.continuousWithinAt
  refine ⟨fun t => (v t).toRingHom, ε, pos, congrArg AlgHom.toRingHom start,
    fun t a => (v t).commutes a, fun t ht => (sub ht).1, cont, ?_⟩
  intro H i y₀ h
  let T := ↥(closedBall (0 : Fin g → ℂ) ε)
  let t₀ : T := ⟨0, mem_closedBall_self pos.le⟩
  have convex := convex_closedBall (0 : Fin g → ℂ) ε
  let : ContractibleSpace T := convex.contractibleSpace ⟨0, t₀.2⟩
  let : LocallyPathConnectedSpace T := convex.locallyPathConnectedSpace
  let : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have initial : H.eval y₀ = (v 0).toRingHom.comp i := by rw [start]; exact h
  obtain ⟨y, ⟨hy, ev⟩, uniq⟩ := MarkedCharts.return_lift H i (fun t : T => (v t.val).toRingHom)
    (fun b => continuousOn_iff_continuous_domRestrict.mp (cont b)) t₀ y₀ initial
  exact ⟨y, ⟨fun _ => hy, ev, isCompact_range y.continuous⟩,
    fun y' h' => uniq y' ⟨h'.1 t₀.2, h'.2.1⟩⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
