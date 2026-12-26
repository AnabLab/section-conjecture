import SectionConjecture.LogBound.TorusCharts.MarkedVertices

/-!
# Fixed endpoint sections on the translated marking cover

Trmark 175–186. An endpoint such as a cusp can already be a section of
the cover. We keep that function exactly, including its expansion away
from the centre. Only the intermediate vertices require interpolation.
One principal open on the original base separates all the requested
pairs, and the whole translated chart maps into it.
-/

set_option autoImplicit false

open SAV OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.TorusCharts.Centre.Paths

noncomputable section

open Vertical AV MvPolynomial

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} (D : B.Paths J I H)

/-- Literal endpoint sections and a common denominator on the original
base. Every required difference divides its image upstairs. -/
theorem translate_fixed [IsAlgClosed k] [CharZero k] [Finite J] [Fintype I] [Fintype H]
    (σ : k →+* ℂ) {O : OriginChart G} (s : V.family.Normalized O) {ι : Type} (z : ι → O.R)
    (hz : Algebra.adjoin k (Set.range z) = ⊤) (w₀ : J → B.ring)
    (h₀ : ∀ x : B.Fibre, ∀ j ∉ D.move, x (w₀ j) = D.fixed x j) :
    ∃ (R : D.OnCover s z σ) (b : Localization.Away B.chart.h),
      (∀ j ∉ D.move, R.w j = w₀ j) ∧ B.chart.centre b ≠ 0 ∧ IsUnit (R.P.ψ b) ∧
      (∀ i, R.w (D.edge i).1 - R.w (D.edge i).2 ∣ algebraMap _ B.ring b) ∧
      ∀ h, R.w (D.puncture h).1 - (D.puncture h).2 ∣ algebraMap _ B.ring b := by
  classical
  choose v hv hg ha hp using D.choose σ
  have choice (j : J) : ∃ w : B.ring, (j ∉ D.move → w = w₀ j) ∧
      ∀ x : B.Fibre, x w = v x j := by
    by_cases h : j ∈ D.move
    · obtain ⟨w, hw⟩ := CentreFibre.interpolate (u := B.chart.centre)
        (E := B.ring) (fun x => v x j)
      exact ⟨w, fun hj => (hj h).elim, hw⟩
    exact ⟨w₀ j, fun _ => rfl, fun x => (h₀ x j h).trans (hv x j h).symm⟩
  choose w fixed hw using choice
  let g : I ⊕ H → B.ring := Sum.elim (fun i => w (D.edge i).1 - w (D.edge i).2)
    (fun h => w (D.puncture h).1 - (D.puncture h).2)
  have good (x : B.Fibre) (i) : x (g i) ≠ 0 := by
    cases i with
    | inl i => simpa [g, hw] using sub_ne_zero.mpr (ha x i)
    | inr h => simpa [g, hw] using sub_ne_zero.mpr (hp x h)
  have hker : (RingHom.ker B.chart.centre).IsPrime := RingHom.ker_isPrime _
  obtain ⟨b, hb, hdiv⟩ := avoid_list (RingHom.ker B.chart.centre) g
    ((CentreFibre.avoid_iff B.chart.centre g).mpr good)
  obtain ⟨P, hP⟩ := B.chart.restrict s b hb
  have unit (i) : IsUnit (P.fromSpread B.ring (g i)) := by
    have hu : IsUnit (P.fromSpread B.ring (algebraMap _ B.ring b)) := by
      rw [P.fromSpread_apply]
      exact hP.map _
    obtain ⟨c, hc⟩ := hdiv i
    rw [hc, map_mul] at hu
    exact isUnit_of_mul_isUnit_left hu
  obtain ⟨pres⟩ := P.values.presentation hz
  refine ⟨⟨w, P, pres, ?_, ?_, fun i => unit (.inl i), fun h => unit (.inr h)⟩,
    b, fixed, hb, hP, fun i => hdiv (.inl i), fun h => hdiv (.inr h)⟩
  · intro x j hj
    exact (hw j (P.fibreEquiv B.ring x)).trans (hv _ j hj)
  · intro x j hj
    rw [← P.fibreEquiv_apply, hw]
    exact hg _ j hj

/-- The translated open still has the original degree over every
geometric point, including those away from the centre. -/
theorem OnCover.card_at {D : B.Paths J I H} {σ : k →+* ℂ} {O : OriginChart G}
    {s : V.family.Normalized O} {ι : Type} {z : ι → O.R} (R : D.OnCover s z σ)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (χ : Localization.Away R.P.d →+* Ω) :
    Nat.card (Sol χ (R.P.Cover B.ring)) = Module.finrank K L := by
  letI := R.P.ψ.toRingHom.toAlgebra
  refine (Nat.card_congr Sol.tensorEquiv).trans ?_
  exact B.M.card (χ.comp R.P.ψ.toRingHom)

end
end SectionConjecture.LogBound.TorusCharts.Centre.Paths
