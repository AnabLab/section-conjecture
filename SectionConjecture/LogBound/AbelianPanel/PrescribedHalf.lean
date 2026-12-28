import SectionConjecture.LogBound.AbelianPanel.IntegralHalf
import SectionConjecture.LogBound.AbelianPanel.RebasedStandard

/-!
# A prescribed Lie basis for the two logarithmic panels

The last half of the rational basis need only project to zero. The
dimension of the universal extension then ensures that precisely the
first half supports the pullbacks of holomorphic forms.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink
open PeriodBounds MarkedSystems GeometricFamilies FlagInterpolation
open AGp Cell Module Matrix Groups

namespace SectionConjecture.LogBound.AbelianPanel

open JointPlan.Centres.PeriodMarking

variable {H : Hall} {G : AGp (Sp H.E)} {h : ℕ}

set_option maxHeartbeats 400000 in
theorem adapted_of_vertical (E : G.VecExt) (hg : G.AbVar) (hu : E.Universal)
    (e : Even h) (b : Basis (Fin h) H.E E.total.ratLie)
    (vertical : ∀ j : Fin h, h / 2 ≤ j.val → E.p.d (Sp.pt (.id H.E)) (b j) = 0) :
    ∀ x : Fin h → ℂ, (∃ φ : Dual ℂ (G.Lie (base H)), ∀ j,
      x j = φ (E.p.d (base H) (extendBasis (base H) b j))) ↔
        ∀ j ∉ ({i : Fin h | i.val < h / 2} : Set (Fin h)), x j = 0 := by
  have := UVETheory.assembled
  have := AGp.ExpTheory.assembled
  let B := extendBasis (base H) b
  let p := E.p.d (base H)
  have zero (j : Fin h) (hj : ¬j.val < h / 2) : p (B j) = 0 := by
    unfold p B
    rw [extendBasis_apply, d_extend, vertical j (Nat.le_of_not_gt hj), map_zero]
  let t : Dual ℂ (G.Lie (base H)) →ₗ[ℂ] (Fin (h / 2) → ℂ) :=
    { toFun := fun φ j => φ (p (B (holomorphic e j)))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective t := by
    intro φ ψ eq
    have same : φ.comp p = ψ.comp p := by
      apply B.ext
      intro j
      change φ (p (B j)) = ψ (p (B j))
      by_cases hj : j.val < h / 2
      · obtain ⟨i, rfl⟩ := (holomorphic_iff e j).mp hj
        exact congrFun eq i
      · rw [zero j hj, map_zero, map_zero]
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := E.seq.surj_d (base H) w
    exact DFunLike.congr_fun same v
  have dim : finrank ℂ (Dual ℂ (G.Lie (base H))) = finrank ℂ (Fin (h / 2) → ℂ) := by
    rw [Subspace.dual_finrank_eq, finrank_lie_eq, finrank_fintype_fun_eq_card, Fintype.card_fin]
    have rank : E.total.dim = h := (finrank_eq_card_basis b).trans (Fintype.card_fin h)
    have hd := hu.dim_av hg (base H)
    omega
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim (f := t)).mp inj
  intro x
  constructor
  · rintro ⟨φ, hφ⟩ j hj
    change ¬j.val < h / 2 at hj
    change x j = 0
    exact (hφ j).trans ((congrArg φ (zero j hj)).trans (map_zero φ))
  · intro hx
    obtain ⟨φ, hφ⟩ := onto (fun i => x (holomorphic e i))
    refine ⟨φ, fun j => ?_⟩
    by_cases hj : j.val < h / 2
    · obtain ⟨i, rfl⟩ := (holomorphic_iff e j).mp hj
      exact (congrFun hφ i).symm
    · exact (hx j hj).trans ((congrArg φ (zero j hj)).trans (map_zero φ)).symm

set_option maxHeartbeats 400000 in
/-- Construct the global and integral panels with the specified Lie basis. -/
theorem shifted_standard_half_basis (E : G.VecExt) (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    (hg : G.AbVar) (hu : E.Universal) (m : G.Mark (base H) (Fin h)) (hm : m.Integral)
    (L : C(H.Mark, E.total.Lie (base H)))
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v) (e : Even h)
    (L₀ : E.total.Lie (base H)) (h₀ : L₀ ∈ E.total.latticeQ (base H))
    (b : Basis (Fin h) H.E E.total.ratLie)
    (vertical : ∀ j : Fin h, h / 2 ≤ j.val → E.p.d (Sp.pt (.id H.E)) (b j) = 0) :
    letI := ExpTheory.assembled
    letI := hg.toGood.connected (base H)
    ∃ (A : Standard E Z m.betti (subtractOrigin E L L₀))
      (B : Standard E Z m.betti L) (u : A.F.P.Map B.F.P),
      A.support = {i : Fin h | i.val < h / 2} ∧ B.support = A.support ∧
      A.b = B.b ∧ B.b = b ∧ A.d = B.d ∧ A.Ω = B.Ω ∧
      B.F.m.Lattice ∧ B.F.P.toArithmeticSystem.Integral ∧
      (∀ v j, logRead E Z v (L v) (hL v) ℚ (B.F.m.b v (.inr j)) = 0) ∧
      A.F.c = B.F.c ∧ u.dR = 1 ∧ u.β = bettiTranslation (bettiOffset E hg m.betti L₀ h₀) ∧
      (∀ j, pullN 1 (extensionMap E Z) (B.F.c (.inr j)) = relativeInvariant (B.b.coord j) Z) ∧
      ∃ π : G.Lie (base H) ≃ₗ[ℂ] (Fin (h / 2) → ℂ), ∀ w j,
        (extendBasis (base H) A.b).repr w (holomorphic e j) = π (E.p.d (base H) w) j := by
  have := UVETheory.assembled
  letI := ExpTheory.assembled
  letI := hg.toGood.connected (base H)
  obtain ⟨B, eq, support, lat, ha, read, hc, π, adapt⟩ :=
    integral_standard_half_basis E Z hg hu m hm L hL e b (adapted_of_vertical E hg hu e b vertical)
  obtain ⟨A, u, eb, ed, eΩ, es, ec, dr, bt⟩ := B.rebase hg hL L₀ h₀
  refine ⟨A, B, u, es.trans support, es.symm, eb, eq, ed, eΩ, lat, ha, read, ec, dr, bt, hc, π, ?_⟩
  rw [eb]
  exact adapt

end SectionConjecture.LogBound.AbelianPanel
