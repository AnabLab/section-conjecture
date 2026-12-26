import SectionConjecture.LogBound.LeafTemplates.Expression
import SectionConjecture.LogBound.PassiveWindows.JointCast

/-!
# The templates of a joint reference

Trcal 153–189 and trwindow 293–312. Read the tiles of the joint ray
first, then those of the two prescribed ancillary states. The two
resting mode registers contribute only origins. Neither page of the
joint reference is required to be a separate factor.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafTemplates

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit Presentation
open HodgeBounds RecoveryOrders PassiveWindows
open AdmissibleGate.PermTrace
open scoped Alphabet

/-- All three lists use one scale. Their concatenation can be passed
directly to the common temperature and digit constructions. -/
theorem joint_nonneg {k : ℝ} (hk : 0 ≤ k) (a b c : ResidueForm) :
    ∀ u ∈ heat k a ++ (heat k b ++ heat k c), 0 ≤ u :=
  widths_nonneg hk (.known .one (.tensor a (.tensor b c)))

variable [OperatorBounds]

/-- Interleave two pairs of registers without changing the digit order.
The input may be an arbitrary point on the combined register. -/
theorem Prefixes.weave {ι : Type} {C : PriceSystem ι} {X Y Z T : Safe C.mood}
    {x : Hall C ((X ◇ Y) ◇ Z ◇ T)} {u : List ℝ} (h : Prefixes x u) :
    Prefixes (run weaveG x) u := by
  simp only [weaveG, wakeG, perm_idG, perm_assocG, perm_swapG, perm_par, perm_seq, perm_invG]
  exact h.permute _

/-- Resting registers do not contribute temperatures. -/
theorem Prefixes.extra {ι : Type} {C : PriceSystem ι} {X : Safe C.mood}
    {x : Hall C X} {u : List ℝ} (h : Prefixes x u) (Y : Safe C.mood) :
    Prefixes (x ⊠ hallO C Y) u := by
  have hp := h.prod (Prefixes.origin C Y)
  rwa [List.append_nil] at hp

variable [Digit] [Stabilize.{1,1}]
    {A : Arena} {G : Glow A} {F : ThermalInput} {S : Mask (Safe F.C.mood)}
    (r s : RecoveryOrders G F S)
    {X Y : Type} [PeriodBounds.Alphabet X] [PeriodBounds.Alphabet Y] {P Q : SeedTable}
    (d : SeedPreparation P X) (e : SeedPreparation Q Y)

/-- Display the actual interleaved reference of the simultaneous cast. -/
theorem joint_display (n : ℕ) (b : SeedExpr (X × Y)) :
    Displays (JointCast.warm r s d e n b)
      (heat F.k b.form ++ (heat F.k d.anc.form ++ heat F.k e.anc.form)) := by
  have hw (Z : Type) [PeriodBounds.Alphabet Z] : (F.page n Z).Warm := F.warm_page n Z
  simp only [JointCast.warm, ThermalInput.zipG, perm_par, perm_invG]
  rw [← Hall.hallO_pair]
  refine Prefixes.finish (Prefixes.weave (Prefixes.extra (Prefixes.permute ?_ _) _))
  refine Prefixes.weave (Prefixes.prod (Prefixes.permute ?_ _) (Prefixes.prod ?_ ?_))
  · exact warm (r.K n) F.C hw b
  · exact warm (r.K n) F.C hw d.anc
  · exact warm (s.K n) F.C hw e.anc

end
end SectionConjecture.LogBound.LeafTemplates
