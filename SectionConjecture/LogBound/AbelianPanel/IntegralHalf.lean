import SectionConjecture.LogBound.AbelianPanel.HalfDrape
import SectionConjecture.LogBound.AbelianPanel.LogLatticeExistence
import SectionConjecture.LogBound.JointPlan.Centres.ConjugatePeriods
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The integral abelian panel with holomorphic coordinates first

The coordinate forms of the first half descend through the differential
of the abelian projection. They give coordinates on the quotient in the
same order as the holomorphic columns of the calibrated period matrix.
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
/-- Descend the actual coordinate functionals through the projection.
The resulting complex basis is determined by the rational Lie basis. -/
theorem holomorphic_projection (E : G.VecExt) (hg : G.AbVar) (hu : E.Universal)
    (e : Even h) (b : Basis (Fin h) H.E E.total.ratLie)
    (hb : ∀ x : Fin h → ℂ, (∃ φ : Dual ℂ (G.Lie (base H)), ∀ j,
      x j = φ (E.p.d (base H) (extendBasis (base H) b j))) ↔
        ∀ j ∉ ({i : Fin h | i.val < h / 2} : Set (Fin h)), x j = 0) :
    ∃ π : G.Lie (base H) ≃ₗ[ℂ] (Fin (h / 2) → ℂ), ∀ w j,
      (extendBasis (base H) b).repr w (holomorphic e j) = π (E.p.d (base H) w) j := by
  have := UVETheory.assembled
  have := AGp.ExpTheory.assembled
  let B := extendBasis (base H) b
  have each (i : Fin (h / 2)) : ∃ φ : Dual ℂ (G.Lie (base H)),
      ∀ w, B.repr w (holomorphic e i) = φ (E.p.d (base H) w) := by
    obtain ⟨φ, hφ⟩ := (hb (fun j => B.repr (B j) (holomorphic e i))).mpr (by
      intro j hj
      have ne : j ≠ holomorphic e i := fun eq =>
        hj ((holomorphic_iff e j).mpr ⟨i, eq.symm⟩)
      rw [Basis.repr_self_apply, if_neg ne])
    have he : B.coord (holomorphic e i) = φ.comp (E.p.d (base H)) := by
      apply B.ext
      intro j
      exact hφ j
    exact ⟨φ, fun w => DFunLike.congr_fun he w⟩
  choose φ hφ using each
  let q : G.Lie (base H) →ₗ[ℂ] (Fin (h / 2) → ℂ) := LinearMap.pi φ
  have adapt (w : E.total.Lie (base H)) (j : Fin (h / 2)) :
      B.repr w (holomorphic e j) = q (E.p.d (base H) w) j := hφ j w
  have inj : Function.Injective (holomorphic e) := by
    intro i j hij
    simpa only [holomorphic, Equiv.apply_eq_iff_eq, Sum.inl.injEq] using hij
  have onto : Function.Surjective q := by
    intro y
    let x : Fin h → ℂ := Function.extend (holomorphic e) y 0
    refine ⟨E.p.d (base H) (B.equivFun.symm x), ?_⟩
    funext j
    rw [← adapt]
    change B.equivFun (B.equivFun.symm x) (holomorphic e j) = y j
    rw [LinearEquiv.apply_symm_apply]
    exact inj.extend_apply y 0 j
  have dim : finrank ℂ (G.Lie (base H)) = finrank ℂ (Fin (h / 2) → ℂ) := by
    rw [finrank_lie_eq, finrank_fintype_fun_eq_card, Fintype.card_fin]
    have rank : E.total.dim = h := (finrank_eq_card_basis b).trans (Fintype.card_fin h)
    have hd := hu.dim_av hg (base H)
    omega
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim (f := q)).mpr onto
  exact ⟨LinearEquiv.ofBijective q ⟨hi, onto⟩, adapt⟩

set_option maxHeartbeats 400000 in
/-- The integral frame can use any prescribed rational basis with the
first-half support property. -/
theorem integral_standard_half_basis (E : G.VecExt) (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    (hg : G.AbVar) (hu : E.Universal) (m : G.Mark (base H) (Fin h)) (hm : m.Integral)
    (L : C(H.Mark, E.total.Lie (base H)))
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v) (e : Even h)
    (b : Basis (Fin h) H.E E.total.ratLie)
    (hb : ∀ x : Fin h → ℂ, (∃ φ : Dual ℂ (G.Lie (base H)), ∀ j,
      x j = φ (E.p.d (base H) (extendBasis (base H) b j))) ↔
        ∀ j ∉ ({i : Fin h | i.val < h / 2} : Set (Fin h)), x j = 0) :
    letI := ExpTheory.assembled
    letI := hg.toGood.connected (base H)
    ∃ A : Standard E Z m.betti L, A.b = b ∧ A.support = {i : Fin h | i.val < h / 2} ∧
      A.F.m.Lattice ∧ A.F.P.toArithmeticSystem.Integral ∧
      (∀ v j, logRead E Z v (L v) (hL v) ℚ (A.F.m.b v (.inr j)) = 0) ∧
      (∀ j, pullN 1 (extensionMap E Z) (A.F.c (.inr j)) = relativeInvariant (A.b.coord j) Z) ∧
      ∃ π : G.Lie (base H) ≃ₗ[ℂ] (Fin (h / 2) → ℂ), ∀ w j,
        (extendBasis (base H) A.b).repr w (holomorphic e j) = π (E.p.d (base H) w) j := by
  have := UVETheory.assembled
  letI := ExpTheory.assembled
  letI := hg.toGood.connected (base H)
  obtain ⟨π, adapt⟩ := holomorphic_projection E hg hu e b hb
  obtain ⟨d, hd⟩ := exists_matching_d E hg hu b
  obtain ⟨F, lat, ha, read, hc, hp⟩ :=
    integral_logarithmic_frame E Z hg hu m hm d b.coord hd L hL
  obtain ⟨Ω, ho⟩ := ground_period hg m.betti d
  have row : ∀ v, (F.P.P v).val = Matrix.fromBlocks 1
      (Matrix.of fun _ j => (extendBasis (base H) b).repr (L v) j) 0 Ω.val := by
    intro v
    simpa only [extend_coord, Basis.coord_apply] using hp Ω ho v
  have reg : Coefficients.Moderate F.P.P := moderate E Z hg L hL (extendBasis (base H) b) Ω F.P.P row
  obtain ⟨N, hn, hs⟩ := F.exists_steps hg
  have absF := absolute_F_one hg ho hn (cotangent E b) (fun φ => cotangent_absolute E b φ hg hd)
  let I : Set (Fin h) := {i | i.val < h / 2}
  obtain ⟨weight, filtration, floor⟩ := standard_shapes F.P I (fun v => (hs v).weight) (by
    intro v p x
    have he := (hs v).mem_filtration (hp Ω ho v)
      (fun φ j => algebraMap H.E ℂ (cotangent E b φ j)) absF
      (cotangent_mem E Z F b hd hc hg (hu.balanced hg.semi _) v (L v) (hL v)) p x
    simp only [mem_cotangent_span] at he
    rw [he, hb (fun j => x (.inr j))])
  let A : Standard E Z m.betti L :=
    ⟨b, d, hd, F, Ω, ho, row, reg, I, weight, filtration, floor⟩
  exact ⟨A, rfl, rfl, lat, ha, read, hc, π, adapt⟩

set_option maxHeartbeats 400000 in
/-- One integral frame carries the division readings, the relative forms,
the first-half filtration, and the quotient coordinates for path comparison. -/
theorem integral_standard_half (E : G.VecExt) (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    (hg : G.AbVar) (hu : E.Universal) (m : G.Mark (base H) (Fin h)) (hm : m.Integral)
    (L : C(H.Mark, E.total.Lie (base H)))
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v) (e : Even h) :
    letI := ExpTheory.assembled
    letI := hg.toGood.connected (base H)
    ∃ A : Standard E Z m.betti L, A.support = {i : Fin h | i.val < h / 2} ∧
      A.F.m.Lattice ∧ A.F.P.toArithmeticSystem.Integral ∧
      (∀ v j, logRead E Z v (L v) (hL v) ℚ (A.F.m.b v (.inr j)) = 0) ∧
      (∀ j, pullN 1 (extensionMap E Z) (A.F.c (.inr j)) = relativeInvariant (A.b.coord j) Z) ∧
      ∃ π : G.Lie (base H) ≃ₗ[ℂ] (Fin (h / 2) → ℂ), ∀ w j,
        (extendBasis (base H) A.b).repr w (holomorphic e j) = π (E.p.d (base H) w) j := by
  have := UVETheory.assembled
  letI := ExpTheory.assembled
  letI := hg.toGood.connected (base H)
  obtain ⟨b, hb⟩ := adapted_lie_half E hg hu m.betti
  obtain ⟨A, _, ha⟩ := integral_standard_half_basis E Z hg hu m hm L hL e b hb
  exact ⟨A, ha⟩

end SectionConjecture.LogBound.AbelianPanel
