import SectionConjecture.LogBound.InitialMotions.WalkPieces

/-!
# Ordinary pieces fixed before evaluation

Trcal 194–258. The ramp and every pure step use their own endpoint
markings. Both changes of coordinates are therefore identities.
We may form the arithmetic matrices at the identity point once and
read them at all the ports of a given issue.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.InitialMotions

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Groups
open Arith PadicSchanuel FourierFrames Polylogarithm
open OAI.NumberTheory.Transcendence.LocalEstimates.Facet (Rate)
open TorusActions TorusCovariance PriceChange.TerminalBudget
open Equiv (Perm)

variable {L K : Type} [Fintype L] [DecidableEq L] [Field K] [NumberField K]
    {Λ : Type} [Fintype Λ] [DecidableEq Λ] {S : Shape} {n d : ℕ} [NeZero n]
    (order : Fin d ≃ S.Q) (pc : GL S.Wire (ZMod n) →* Perm Λ) (e : L → ℕ+)
    (D : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {R : L → ℝ}
    (hρ : ∀ j, Rate K (fun v σ => ρ v σ j) (R j))

/-- Reference endpoint for defining a piece over the coefficient field. -/
def identityRoots (S : Shape) (n : ℕ) [NeZero n] : Endpoint n (fun _ : S.Q => (1 : ℂˣ)) :=
  let h := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ n
  ⟨Units.mk0 h.choose (h.choose_spec.ne_zero (NeZero.ne _)),
    IsPrimitiveRoot.coe_units_iff.mp h.choose_spec, fun _ => 1, fun _ => one_pow _⟩

/-- Identity coordinates at both ends of one scalar transport. -/
def identityRoute (S : Shape) (n : ℕ) [NeZero n] (i : S.Q) :
    Route n i (fun _ => 1) (fun _ => 1) :=
  ⟨identityRoots S n, identityRoots S n, rfl, fun _ _ => rfl⟩

omit [Fintype L] [DecidableEq L] [NumberField K] in
private theorem mark_eq {x y : S.Q → ℂˣ} (a : Endpoint n x) (b : Endpoint n y) :
    glTens ((1 : Air L K (Fin D)), glPerm _ (pc (between a a))) =
    glTens ((1 : Air L K (Fin D)), glPerm _ (pc (between b b))) := by
  rw [TorusCovariance.same, TorusCovariance.same]

omit [Fintype L] [DecidableEq L] [NumberField K] in
/-- A relative step between its own endpoint choices is independent
of the complex route. -/
theorem at_identity {x y : S.Q → ℂˣ} {i : S.Q} (A : Route n i x y)
    (u v : (Puiseux L K)ˣ) (g : Air L K (Λ × Fin D)) :
    ofRelative D pc A A.left A.right u v g =
      ofRelative D pc (identityRoute S n i) (identityRoots S n) (identityRoots S n) u v g := by
  unfold ofRelative
  exact congrArg₂ (· * ·)
    (congrArg (· * _) (mark_eq pc D A.right (identityRoots S n)))
    (congrArg Inv.inv (mark_eq pc D A.left (identityRoots S n)))

theorem Source.piece_at_identity {y : S.Q → ℂˣ} (P : Endpoint n y) (s : Finset S.Q)
    (i : S.Q) (u : Source L K) :
    u.piece pc i e D hζ hρ P s = u.piece pc i e D hζ hρ (identityRoots S n) s := by
  let f := fun g => (⟨u.fare e D hρ n, g⟩ : Piece K e (Fin D × Λ))
  exact congrArg f ((at_identity pc D (enter P s i) 1 (u.targetRoot n)
    (u.unit pc i e D hζ)).trans (at_identity pc D (enter (identityRoots S n) s i)
      1 (u.targetRoot n) (u.unit pc i e D hζ)).symm)

end SectionConjecture.LogBound.InitialMotions
end
