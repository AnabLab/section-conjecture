import SectionConjecture.LogBound.SeedEstimates.ReadGraph
import SectionConjecture.LogBound.SeedEstimates.ReadAnchors
import SectionConjecture.LogBound.SeedEstimates.GraphPrecomp

/-!
# The measured relation after pulling back the anchor coordinates

Trmark 194–211, 299–318 and trcal 114–189. The original integral
return is used for the measurement. Only after this reading do we
rewrite it in the coordinates of the common issued page.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid Wire Wire.Register ValuedLattice GeometricTree

/-- Apply the inverse change at the final display before the return
acts. Keep all observed registers and their seed action. -/
theorem ReadsGraph.rebase : ∀ᵂ M, ∀ [Arith M] [BandRules M] {a : ★ Arena} {t : Temp}
    {A X Y : Wire} {L : Type} {x : L → A.Register a}
    {k β : ★ℝ} {v : ℕ} {N : ℕ → ℕ} {K : Band}
    {b : RegisterModel (sLog k) a t} {d : Measure k β v N b.toValuedLattice}
    {i : Type} [Fintype i] [DecidableEq i] [FrameIx i]
    {U : L → Case i} {G : L → GL i (★ℚ_[2])} {s : Hom A A}
    {P W : GL i (★ℤ_[2])} {g : GL i ℚ}
    {code issued : ★(X.W → Y.W → Prop)}
    {f : Hom X X} {h : Hom Y Y} {F : Hom A A},
    ReadsGraph (b := b) d K s P g code x U G →
    ☆(∀ u v, issued u v ↔ code (f u) (h v)) →
    SameHom F f → SameHom (K.pMap W⁻¹.val) h →
    F.Surj → F.comp s = s.comp F →
    (∀ l, Live (sLog k) t (x l) → push F (b.obj (x l)) = b.obj (x l)) →
    ReadsGraph (b := b) d K s (P * W⁻¹) g issued x U G := by
  eventually M =>
  intro _ _ a t A X Y L x k β v N K b d i _ _ _ U G s P W g code issued f h F
    read moved input output onto commute fixes
  obtain ⟨R, known, earlier⟩ := read
  refine ⟨_, ‡WireGraph.precomp known moved input output, ?_⟩
  rw [Units.val_mul, Band.pMap_mul]
  exact earlier.relabel (fun _ _ => Iff.rfl) onto commute fixes

end SectionConjecture.LogBound.SeedEstimates.CircleSeed
