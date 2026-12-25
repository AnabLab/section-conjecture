import SectionConjecture.LogBound.TerminalFrames.Correction
import SectionConjecture.LogBound.ArcGates.Terminal

/-!
# The actual terminal unit of an aligned correction

Lemma 21.5 (`lem:fixD`) for the actual relative terminal gate. The
fields of a `Correction` do not relate its reference route to the two
routes of the steps. Here they are aligned explicitly (`Correction.Aligned`):

* the first step starts where the reference starts;
* the two steps meet at the recorded middle endpoint;
* the second step ends where the reference ends.

`Correction.ofRoutes` builds an aligned correction from the two actual routes
meeting at the same middle endpoint. The reference is their composite
(`TorusCovariance.Route.comp`), with no fresh choice of roots.

For an aligned correction, the actual unit `Correction.actual` of two evaluated
steps `T₁`, `T₂` is the composite `T₂ (1 ⊗ T₁)` in the order of the tapped
presentation (`TerminalFrames.unit`). If the steps agree with `Route.basic` along
the two routes, with the jet rescaling on the right of `T₁`, then the unit and its
inverse are collected over the returns of the first code
(`Correction.collected_actual`). This uses `ArcGates.collected_evaluated_pair`.
-/

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence PadicSchanuel
open Polylogarithm FourierFrames Matrix
open TorusActions TorusCovariance
open scoped Kronecker

namespace TorusCovariance.Route

variable {s : Shape} {n : ℕ} {i : s.Q} {x y z : s.Q → ℂˣ}

/-- Two stationary routes meeting at the same endpoint compose. The generator and the
stationary roots pass through the common endpoint. -/
def comp (A : Route n i x y) (B : Route n i y z) (h : A.right = B.left) : Route n i x z where
  left := A.left
  right := B.right
  gen := A.gen.trans ((congrArg (fun e : Endpoint n y => e.ζ) h).trans B.gen)
  fixed j hj := (A.fixed j hj).trans ((congrArg (fun e : Endpoint n y => e.r j) h).trans
    (B.fixed j hj))

@[simp]
theorem comp_left (A : Route n i x y) (B : Route n i y z) (h : A.right = B.left) :
    (A.comp B h).left = A.left :=
  rfl

@[simp]
theorem comp_right (A : Route n i x y) (B : Route n i y z) (h : A.right = B.left) :
    (A.comp B h).right = B.right :=
  rfl

end TorusCovariance.Route

namespace TerminalFrames

open LocalWeights LocalWeights.UltrametricAbsoluteValue LocalTaylor
open scoped Classical
variable [HasFullValueGroup] {S : Shape} {k : ℕ} {c : S.Code} {i : S.Q}

namespace Correction

/-- The reference route of a correction is the composite of its two step routes
through the recorded middle endpoint. -/
structure Aligned (a : Correction c i k) : Prop where
  first_left : a.firstRoute.left = a.reference.left
  first_right : a.firstRoute.right = a.middle
  second_left : a.secondRoute.left = a.middle
  second_right : a.secondRoute.right = a.reference.right

/-- The correction given by two actual step routes meeting at the same middle endpoint.
The reference is their composite: it starts where the first step starts and ends where the
second step ends. -/
def ofRoutes {start stop : S.Q → ℂˣ} (second : S.Code)
    (firstRoute : Route (2 ^ k) i start stop) (secondRoute : Route (2 ^ k) i stop stop)
    (h : firstRoute.right = secondRoute.left) (odd : ν (2 : ℂ) = 1)
    (left : Small ν c i start) (right : Small ν c i stop) (last : Small ν second i stop)
    (two : (start i).val = 2) (one : (stop i).val = 1) : Correction c i k where
  start := start
  stop := stop
  second := second
  reference := firstRoute.comp secondRoute h
  firstRoute := firstRoute
  secondRoute := secondRoute
  middle := firstRoute.right
  odd := odd
  left := left
  right := right
  last := last
  two := two
  one := one

/-- The correction built from two meeting routes is aligned. -/
theorem aligned_ofRoutes {start stop : S.Q → ℂˣ} (second : S.Code)
    (firstRoute : Route (2 ^ k) i start stop) (secondRoute : Route (2 ^ k) i stop stop)
    (h : firstRoute.right = secondRoute.left) (odd : ν (2 : ℂ) = 1)
    (left : Small ν c i start) (right : Small ν c i stop) (last : Small ν second i stop)
    (two : (start i).val = 2) (one : (stop i).val = 1) :
    (ofRoutes (k := k) second firstRoute secondRoute h odd left right last two one).Aligned where
  first_left := rfl
  first_right := rfl
  second_left := h.symm
  second_right := rfl

variable {L : Type} [Fintype L] [DecidableEq L] {D E : ℕ}

/-- The actual terminal unit of two evaluated steps: the first step `T₁` on `D` fresh
modes, then the second step `T₂` on `E` further fresh modes, in the order of the tapped
presentation. -/
def actual (T₁ : GL (Fin D × L) ℂ) (T₂ : GL (Fin E × Fin D × L) ℂ) : GL (L × Fin E × Fin D) ℂ :=
  unit (T₂ * keep E T₁)

/-- **The actual terminal unit is collected.** For an aligned correction, if the first
evaluated step agrees with `Route.basic` along the first route up to the jet rescaling
`diag((x_i)^k)` on its right, and the second with `Route.basic` along the second route, then
the actual unit and its inverse are collected over the returns of the first code. -/
theorem collected_actual (a : Correction c i k) (ha : a.Aligned)
    (p : GL S.Wire (ZMod (2 ^ k)) →* Equiv.Perm L)
    {T₁ : GL (Fin D × L) ℂ} {T₂ : GL (Fin E × Fin D × L) ℂ}
    (hT₁ : (T₁ : Matrix (Fin D × L) (Fin D × L) ℂ) *
        (ScalarGates.modeScale D (a.start i : ℂ) ⊗ₖ (1 : Matrix L L ℂ)) =
      (Route.basic p ν c D a.firstRoute : Matrix (Fin D × L) (Fin D × L) ℂ))
    (hT₂ : (T₂ : Matrix (Fin E × Fin D × L) (Fin E × Fin D × L) ℂ) =
      (Route.basic (extend p D) ν a.second E a.secondRoute :
        Matrix (Fin E × Fin D × L) (Fin E × Fin D × L) ℂ)) :
    Collected (IntegralFrames.action p c i) (actual T₁ T₂).val ∧
      Collected (IntegralFrames.action p c i) (actual T₁ T₂).inv := by
  have h := ArcGates.collected_evaluated_pair p c a.second a.reference a.firstRoute
    a.secondRoute a.middle a.odd a.left a.right a.last a.two a.one ha.first_left ha.first_right
    ha.second_left ha.second_right hT₁ hT₂
  have hv : ((T₂ * keep E T₁ : GL (Fin E × Fin D × L) ℂ) :
      Matrix (Fin E × Fin D × L) (Fin E × Fin D × L) ℂ) =
      (T₂ : Matrix (Fin E × Fin D × L) (Fin E × Fin D × L) ℂ) *
        ((1 : Matrix (Fin E) (Fin E) ℂ) ⊗ₖ (T₁ : Matrix (Fin D × L) (Fin D × L) ℂ)) :=
    rfl
  refine ⟨?_, ?_⟩
  · change Collected _ (slots D E (T₂ * keep E T₁ : GL _ ℂ).val)
    rw [hv]
    exact h.1
  · change Collected _ (slots D E ((T₂ * keep E T₁)⁻¹ : GL _ ℂ).val)
    rw [Matrix.coe_units_inv, hv]
    exact h.2

end Correction

end TerminalFrames

end

end SectionConjecture.LogBound
