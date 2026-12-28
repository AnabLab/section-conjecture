import SectionConjecture.LogBound.AbelianPanel.IntegralHalf
import SectionConjecture.LogBound.AbelianPanel.ShiftedLogarithm
import SectionConjecture.LogBound.AbelianPanel.ShiftedGrowth

/-!
# The relative panel in the rational splitting through torsion

The integral frame retains the division labels of the full logarithm.
The second frame uses the same de Rham classes. Its row reads the
increment from the prescribed origin and has the same Hodge support.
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
theorem shifted_standard_half (E : G.VecExt) (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    (hg : G.AbVar) (hu : E.Universal) (m : G.Mark (base H) (Fin h)) (hm : m.Integral)
    (L : C(H.Mark, E.total.Lie (base H)))
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v) (e : Even h)
    (L₀ : E.total.Lie (base H)) (h₀ : L₀ ∈ E.total.latticeQ (base H)) :
    letI := ExpTheory.assembled
    letI := hg.toGood.connected (base H)
    ∃ (A : Standard E Z m.betti (subtractOrigin E L L₀))
      (B : Standard E Z m.betti L) (u : A.F.P.Map B.F.P),
      A.support = {i : Fin h | i.val < h / 2} ∧ B.support = A.support ∧
      A.b = B.b ∧ A.d = B.d ∧ A.Ω = B.Ω ∧
      B.F.m.Lattice ∧ B.F.P.toArithmeticSystem.Integral ∧
      (∀ v j, logRead E Z v (L v) (hL v) ℚ (B.F.m.b v (.inr j)) = 0) ∧
      A.F.c = B.F.c ∧ u.dR = 1 ∧ u.β = bettiTranslation (bettiOffset E hg m.betti L₀ h₀) ∧
      (∀ j, pullN 1 (extensionMap E Z) (B.F.c (.inr j)) = relativeInvariant (B.b.coord j) Z) ∧
      ∃ π : G.Lie (base H) ≃ₗ[ℂ] (Fin (h / 2) → ℂ), ∀ w j,
        (extendBasis (base H) A.b).repr w (holomorphic e j) = π (E.p.d (base H) w) j := by
  have := UVETheory.assembled
  letI := ExpTheory.assembled
  letI := hg.toGood.connected (base H)
  obtain ⟨b, hb⟩ := adapted_lie_half E hg hu m.betti
  obtain ⟨π, adapt⟩ := holomorphic_projection E hg hu e b hb
  obtain ⟨d, hd⟩ := exists_matching_d E hg hu b
  obtain ⟨F, lat, ha, read, hc, hp⟩ :=
    integral_logarithmic_frame E Z hg hu m hm d b.coord hd L hL
  obtain ⟨T, u, same, dr, bt, ht⟩ := F.shifted_logarithm E Z hg b.coord hd L hp L₀ h₀
  have hT (j) : pullN 1 (extensionMap E Z) (T.c (.inr j)) =
      relativeInvariant (b.coord j) Z := by rw [same]; exact hc j
  obtain ⟨Ω, ho⟩ := ground_period hg m.betti d
  have row (v) : (T.P.P v).val = Matrix.fromBlocks 1
      (Matrix.of fun _ j => (extendBasis (base H) b).repr (subtractOrigin E L L₀ v) j)
      0 Ω.val := by
    simpa only [subtractOrigin_apply, extend_coord, Basis.coord_apply] using ht Ω ho v
  have reg : Coefficients.Moderate T.P.P := shifted_moderate E Z L hg hL L₀ (extendBasis (base H) b) Ω T.P.P row
  have full (v) : (F.P.P v).val = Matrix.fromBlocks 1
      (Matrix.of fun _ j => (extendBasis (base H) b).repr (L v) j) 0 Ω.val := by
    simpa only [extend_coord, Basis.coord_apply] using hp Ω ho v
  have reg₀ : Coefficients.Moderate F.P.P := moderate E Z hg L hL (extendBasis (base H) b) Ω F.P.P full
  let I : Set (Fin h) := {i | i.val < h / 2}
  have shapes (C : Framed (E.p.pt _ Z) m.betti d)
      (hc' : ∀ j, pullN 1 (extensionMap E Z) (C.c (.inr j)) = relativeInvariant (b.coord j) Z)
      (r : H.Mark → Unit → Fin h → ℂ)
      (hr : ∀ v, (C.P.P v).val = Matrix.fromBlocks 1 (Matrix.of (r v)) 0 Ω.val) :
      (∀ v p, (C.P.fiber v).W p = std (-relativeWeight) (-p)) ∧
      (∀ v, (C.P.fiber v).F = push (C.P.P v).val (std (relativeGrade I))) ∧
      ∀ v, (C.P.fiber v).F 0 = ⊤ := by
    obtain ⟨N, hn, hs⟩ := C.exists_steps hg
    have absF := absolute_F_one hg ho hn (cotangent E b)
      (fun φ => cotangent_absolute E b φ hg hd)
    refine standard_shapes C.P I (fun v => (hs v).weight) ?_
    intro v p x
    have he := (hs v).mem_filtration (hr v)
      (fun φ j => algebraMap H.E ℂ (cotangent E b φ j)) absF
      (cotangent_mem E Z C b hd hc' hg (hu.balanced hg.semi _) v (L v) (hL v)) p x
    simp only [mem_cotangent_span] at he
    rw [he, hb (fun j => x (.inr j))]
  obtain ⟨wt, ft, bt'⟩ := shapes T hT (fun v _ j =>
    (extendBasis (base H) b).repr (subtractOrigin E L L₀ v) j) row
  obtain ⟨wf, ff, bf⟩ := shapes F hc (fun v _ j =>
    (extendBasis (base H) b).repr (L v) j) full
  let A : Standard E Z m.betti (subtractOrigin E L L₀) :=
    ⟨b, d, hd, T, Ω, ho, row, reg, I, wt, ft, bt'⟩
  let B : Standard E Z m.betti L := ⟨b, d, hd, F, Ω, ho, full, reg₀, I, wf, ff, bf⟩
  exact ⟨A, B, u, rfl, rfl, rfl, rfl, rfl, lat, ha, read, same, dr, bt, hc, π, adapt⟩

end SectionConjecture.LogBound.AbelianPanel
