import SectionConjecture.LogBound.SeedEstimates.FinMinor
import SectionConjecture.LogBound.SeedEstimates.FinRat

/-!
# Sections and retractions in the two fixed numberings

A filtered rational matrix in two bounded moving frames has a controlled
splitting at every selected punctured sample, provided the prescribed
graded minor satisfies its ordinary lower estimate there.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open FlagInterpolation

variable {m n : ℕ} {c : ℝ}

/-- Pointwise hypotheses supplied by the two ordinary frame bounds. -/
def FrameAt {n : ℕ} (C : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsUnit A ∧ (∀ i j, ‖A i j‖ ≤ C) ∧ ∀ i j, ‖A⁻¹ i j‖ ≤ C

theorem atFin_split (d : Fin m → ℤ) (e : Fin n → ℤ) (C D : ℝ)
    (g : Matrix (Fin n) (Fin m) ℚ) (hc : 0 < c) (b : ℕ) :
    ∀ᵂ M, ∀ [IndexWorld M] {p : ★ℝ → Prop} [Alcove p], BoundLE Limited p →
      ∀ (A : ★(Matrix (Fin m) (Fin m) ℂ)) (B : ★(Matrix (Fin n) (Fin n) ℂ))
        (f : ★(Matrix (Fin n) (Fin m) ℂ)) (z : ★ℂ),
        ☆(f = g.map (algebraMap ℚ ℂ)) → ☆(FrameAt C A) → ☆(FrameAt D B) →
        ☆(ShiftGE e d 0 (B⁻¹ * f * A)) →
        z ≠ 0 → Holds p z⁻¹ →
        let U := ☆(B⁻¹ * f * A)
        let F := push (atFin A) (std d)
        let G := push (atFin B) (std e)
        (∀ s : Fin n → Fin m, (∀ j, d (s j) = e j) →
          ☆(c * ‖z‖ ^ b ≤ ‖(U.submatrix id s).det‖) →
          SplitEpi p F G (g.map (Rat.castHom (★ℂ)))) ∧
        (∀ s : Fin m → Fin n, (∀ i, e (s i) = d i) →
          ☆(c * ‖z‖ ^ b ≤ ‖(U.submatrix s id).det‖) →
          SplitMono p F G (g.map (Rat.castHom (★ℂ)))) := by
  have epi := Filter.eventually_all.2 fun s : Fin n → Fin m => atFin_minor id s hc b
  have mono := Filter.eventually_all.2 fun s : Fin m → Fin n => atFin_minor s id hc b
  eventually M =>
  intro _ p _ low A B f z hf ha hb shift hz hp U F G
  have fg : atFin f = g.map (Rat.castHom (★ℂ)) := ‡(fin_rat_star g) f hf
  have cf : MaxEntry Limited (atFin f) := fg.symm ▸ max_rat g
  obtain ⟨sh, cu, X, Y, hx, hy, bx, by', sq⟩ :=
    ‡(atFin_arrow d e C D) low A B f
      (by transfer [ha]; exact ha.1) (by transfer [ha]; exact ha.2.1)
      (by transfer [ha]; exact ha.2.2) (by transfer [hb]; exact hb.1)
      (by transfer [hb]; exact hb.2.1) (by transfer [hb]; exact hb.2.2) cf shift
  unfold F G
  rw [← hx, ← hy, ← fg]
  constructor
  · intro s hs h
    obtain ⟨hn, hc'⟩ := ‡epi s low z U hz hp h
    exact (splitEpi_std_of_minor sh cu s hs hn hc').act bx by' sq
  · intro s hs h
    obtain ⟨hn, hc'⟩ := ‡mono s low z U hz hp h
    exact (splitMono_std_of_minor sh cu s hs hn hc').act bx by' sq

end SectionConjecture.LogBound.SeedEstimates
