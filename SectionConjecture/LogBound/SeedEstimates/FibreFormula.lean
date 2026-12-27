import SectionConjecture.LogBound.SeedEstimates.ProjectedLoops
import SectionConjecture.LogBound.GeneratingLine.Shadows
import SectionConjecture.LogBound.GeneratingLine.RegularLine

/-!
Paired rational lines. Approximate all pairs of the chosen loops at once.
Half the clearance is left for changing the coefficients to split the
punctures. The span applies to any final formula with the full clearance.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open OAI.AlgebraicGeometry.ZilberPink Transport FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems
open SectionConjecture.LogBound.LegendreBlock
open Polynomial

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Fintype ι] {B : BoundaryPair E ι}
    {n : Type} [DecidableEq n] [Fintype n] {J : Type}
    {F : Type} [Field F] [Algebra F ℂ] {c v : Option ι ⊕ Option ι → F}

/-- A loop in both detector charts, with prescribed auxiliary value over F. -/
def pairedLoops (B : BoundaryPair E ι) {p : B.U.Pt}
    (hc : algebraMap F ℂ ∘ c = Sum.elim (B.open.coord p) (B.open.coord p))
    (γ : J → Path p p) (j : J × J) :
    Path (algebraMap F ℂ ∘ c) (algebraMap F ℂ ∘ c) where
  toFun t := Sum.elim (B.open.coord (γ j.1 t)) (B.open.coord ((γ j.2).symm t))
  continuous_toFun := by
    apply continuous_pi
    rintro (i | i)
    · exact (continuous_apply i).comp (B.open.continuous_coord.comp (γ j.1).continuous)
    · exact (continuous_apply i).comp (B.open.continuous_coord.comp (γ j.2).symm.continuous)
  source' := by simp [hc]
  target' := by simp [hc]

/-- Choose the preliminary formula over the prescribed dense coefficient
field, before the horizontal input, the marks and the charts. -/
theorem prescribe_pairs (V : ArithmeticSystem 2 B.U n) (G : VariationBase B)
    (h : G.Generates V) (dense : DenseRange (algebraMap F ℂ))
    (hc : algebraMap F ℂ ∘ c = Sum.elim (B.open.coord (B.U.loc G.cp))
      (B.open.coord (B.U.loc G.cp))) (v : Option ι ⊕ Option ι → F)
    (K : Set (Option ι ⊕ Option ι → ℂ)) (hK : IsCompact K) :
    ∃ (γ : n × n → Path (B.U.loc G.cp) (B.U.loc G.cp)) (δ : ℝ) (Q : Formula c v),
      0 < δ ∧ Spanning V γ ∧ Spanning V.dual (fun j => (γ j).symm) ∧
      ClearLoops B γ δ ∧ Shadows Q K (pairedLoops B hc γ) (δ / 2) := by
  obtain ⟨γ, δ, hd, s, t, clear⟩ := choose_loops V G h
  obtain ⟨Q, hQ⟩ := exists_formula dense c v K hK (pairedLoops B hc γ) (δ / 2) (by positivity)
  exact ⟨γ, δ, Q, hd, s, t, clear, hQ⟩

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T} {H : Hall}

/-- Use the final formula, after any perturbations, on the line over b.
The domain may exclude all poles and all preimages of the complement of
the two charts. The two projected functions must be the actual Pass maps. -/
theorem Formula.full_of_shadows (Q : Formula c v)
    (a : Marking P H) (x : P.Y) (hx : P.z x = 1)
    (V : ArithmeticSystem 2 B.U n) (f g : Pass H B.U) {p : B.U.Pt}
    (hc : algebraMap F ℂ ∘ c = Sum.elim (B.open.coord p) (B.open.coord p))
    (γ : J → Path p p) (h : Spanning V γ) (d : Spanning V.dual (fun j => (γ j).symm))
    {δ : ℝ} (clear : ClearLoops B γ δ)
    {K : Set (Option ι ⊕ Option ι → ℂ)} (shadow : Shadows Q K (pairedLoops B hc γ) δ)
    {b : Option ι ⊕ Option ι → ℂ} (hb : b ∈ K)
    (inside : ∀ w : ℂ, 1 ≤ ‖w‖ → aeval w Q.D ≠ 0 →
      Q.atPoint b w ∘ Sum.inl ∈ B.open.good → Q.atPoint b w ∘ Sum.inr ∈ B.open.good →
      (P.base x, w) ∈ P.dom)
    (lf : ∀ z : ↥P.dom, z.val.1 = P.base x →
      B.open.coord (f.pt (a.base z)) = Q.atPoint b z.val.2 ∘ Sum.inl)
    (rg : ∀ z : ↥P.dom, z.val.1 = P.base x →
      B.open.coord (g.pt (a.base z)) = Q.atPoint b z.val.2 ∘ Sum.inr) :
    a.Full ((V.pull f).tensor (V.dual.pull g)) x := by
  refine full_of_tracks a x hx V f g γ h d clear
    (fun w => Q.atPoint b w ∘ Sum.inl) (fun w => Q.atPoint b w ∘ Sum.inr)
    {w | 1 ≤ ‖w‖ ∧ aeval w Q.D ≠ 0} ?_ ?_ (fun w hw => inside w hw.1 hw.2) lf rg ?_
  · rw [Q.atPoint_one, hc]
    rfl
  · rw [Q.atPoint_one, hc]
    rfl
  intro i j
  obtain ⟨w, u, h₀, h₁, hnear⟩ := shadow (i,j)
  refine ⟨w, u, h₀, h₁, fun t => ?_⟩
  obtain ⟨hw, hn, hboth⟩ := hnear t
  let Δ := Q.atPoint b (w t) - pairedLoops B hc γ (i,j) (u t)
  exact ⟨⟨hw, hn⟩, lt_of_le_of_lt (pi_norm_comp_le Δ Sum.inl) (hboth b hb),
    lt_of_le_of_lt (pi_norm_comp_le Δ Sum.inr) (hboth b hb)⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
