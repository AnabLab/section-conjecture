import SectionConjecture.LogBound.TraceCharts.SeedLine

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts Polynomial

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

/-- For a zero cusp, the seed model reads the same centres as any
table of lifted constants with the given spread map. -/
theorem SeedLine.spread_eq_of_lifts (R : SeedLine C p q P Q 0)
    {Γ : Type} [Group Γ] [Finite Γ] (F₀ : Torsor R.M.line.B Γ)
    (X : OverSpread (R.M.D.bottom R.M.line R.M.cusp F₀)
      (R.M.D.coords R.M.line R.M.cusp F₀) C)
    (base : X.toSpread = R.M.D.toSpread)
    (lift : ∀ j, ∃ v : R.M.A.R, X.centre j = R.M.D.ψ (Polynomial.C v)) :
    X = R.spread F₀ := by
  have hc : R.M.cusp = 0 := R.M.D.inj (by rw [R.M.cusp_eq, map_zero])
  have hcentre : X.centre = R.M.centre := by
    funext j
    obtain ⟨v, hv⟩ := lift j
    have hw : R.M.A.incl v = C.w j := by
      have h := X.centre_eq j
      rw [hv, base] at h
      have h' := R.M.D.toSpread_ψ (Polynomial.C v)
      rw [eval_C] at h'
      exact h'.symm.trans h
    rw [hv]
    unfold LineModel.centre
    split_ifs with h
    · have hv0 : v = 0 := R.M.A.inj (by rw [hw, h, map_zero, map_zero])
      rw [hv0, hc, map_zero, map_zero]
    · rw [R.M.A.inj (hw.trans (R.M.lift_eq j).symm)]
  rcases X with ⟨toSpread, sigma, centre, centre_eq, vertex, avoid⟩
  obtain rfl : toSpread = R.M.D.toSpread := base
  obtain rfl : centre = R.M.centre := hcentre
  rfl

end SectionConjecture.LogBound.TraceCharts
