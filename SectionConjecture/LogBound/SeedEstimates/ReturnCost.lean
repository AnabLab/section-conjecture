import SectionConjecture.LogBound.SeedEstimates.WalkReturn
import SectionConjecture.LogBound.SeedEstimates.PaidPage

/-!
# One marked reading for the actual return and the sample price

Trmark 164–220, trcal 87–102 and 114–189. The same corrected endpoint
is used for the integral comparison in the issued frame and the cost
on the specified grid. The reading does not depend on which copy of
the finite frame table supplies the column comparison.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid Groups
open Transport.PeriodCalibration Transport.Transit Matrix HodgeBounds
open DiagramBounds FourierGates VolumeComparison Puiseux ArchSlice HodgeState
open scoped Alphabet

local instance : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    {x₀ x : R →+* ℂ} {u₀ u : W →+* ℂ} {a₀ a : Ray E.A}
    {φ : Move} {s₀ τ₀ s τ : ℂ} {r₀ r : ℝ}
    {h₀ : E.Runs a₀ x₀ u₀} (h : E.Runs a x u) (base : φ.comp x₀ = x)
    {I : Type} [Fintype I] [DecidableEq I] {F : SeedFamily I}
    {a₁ a₂ : Arc F.B} {b : ℕ} {good : F.Ready b} {Z : Hall} {l m : Pass Z F.B.U}
    {K : Region}

local notation "O" => VariationTuple.join (F.limb a₁) (F.limb a₂)

variable {integral : ((F.V.toArithmeticSystem.pull l).tensor
      (F.V.toArithmeticSystem.pull m).dual).Integral}
    {tower : ArithmeticSystem.TorsorFrame integral}
    {f₀ : ((F.limb a₁).join (F.limb a₂)).RayLift (RingHom.id ℂ) s₀ τ₀}
    {f : ((F.limb a₁).join (F.limb a₂)).RayLift φ s τ}
    {H₀ H : Correction ((F.limb a₁).join (F.limb a₂))}
    (p₀ : End f₀ H₀ (Puiseux.q τ₀)) (p : End f H (Puiseux.q τ))
    {C : Extension E} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : ArchSlice.Wire ⟨FI.of (I × I), K⟩ ℓ σ} {letters : w.Letters}
    {α : letters.Program} {n : ℕ}
    (d : Source (L := ⟨FI.of (I × I), K⟩) (integral := integral) C h₀
      ((good.side a₁).tensor (good.side a₂).dual) tower n α)
    (sq : ∀ j, UnitSquare E (((F.limb a₁).join (F.limb a₂)).B j).edge)
    (y : Z.Mark) (j : u.comp d.map = (Z.loc y).toRingHom)
    (origin : d.o = p₀.origin)
    (src : d.o.mark = across a₁ a₂ l m d.y₀) (dst : p.mark = across a₁ a₂ l m y)
    (legs : ∀ k, d.leg k = (sq k).openMap)
    (left : d.map.comp l.ψ = d.leg (.inl ())) (right : d.map.comp m.ψ = d.leg (.inr ()))
    (clear₀ : Clear f₀ H₀ r₀) (hz₀ : ‖Puiseux.q τ₀‖ ≤ r₀)
    (clear : Clear f H r) (hz : ‖Puiseux.q τ‖ ≤ r)
    (cap₀ : AlongCap E f₀ H₀ (Puiseux.q τ₀) x₀ a₀ sq ℓ.d)
    (cap : AlongCap E f H (Puiseux.q τ) x a sq ℓ.d)

local notation "V₀" => TensorPresentation.tensor (SeedFamily.Ready.side good a₁)
  (TensorPresentation.dual (SeedFamily.Ready.side good a₂))
local notation "L₀" => TensorBand.mk (FI.of (I × I)) K

variable [ConnectedSpace (PrimeSpectrum E.A)] {k c speed δ : ℝ}
    {fuel : ThermalData k} {temp : Therm}
    {W₀ : GridW fuel temp} {N : ℕ}
    {wet : w.Wet} {z θ : Circle} (angles : Source.AtAngles ℓ z θ s τ)
    {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {B : MarkedBlock P (I × I)} {t : T} (D : ArchChart B) (mark : P.Y)

include origin src dst legs left right clear₀ hz₀ clear hz cap₀ cap j base angles in
/-- Charge the comparison and identify the arithmetic return at one
marked endpoint. The shift d.shift is the one selected before the angles. -/
theorem Source.paid_return (moved : Sol u C.K) (ev : d.Evaluates h z θ moved φ)
    (loc : P.base mark = t) (pair : D.B mark = (V₀).B) (flag : D.F mark = (V₀).F p.mark)
    (grid : PairingBounds (L₀) (V₀).B W₀ speed δ N)
    (hk : 0 ≤ k) (small : Real.exp (-k / 4) ≤ 1/8)
    (hc : 1 ≤ c) (rate : speed ≤ c) (hr : Real.exp (-k / 4) ≤ r)
    (radius : ‖Puiseux.q τ‖ = Real.exp (-c * k)) :
    (p.paid (L := (L₀)) (V₀)).Regular ∧
    dist (recenter ((V₀).value f) W₀ K) (recenter (p.paid (L := (L₀)) (V₀)) W₀ K) ≤
      4 * Real.exp (-k / 4) ∧
    ∀ F₁ : letters.Frames wet α z B t,
      F₁.fr mark = (tower.frame n y).toRingHom.comp d.read →
      letters.Return wet d.shift F₁ D θ (p.paid (L := (L₀)) (V₀)) := by
  obtain ⟨finish, proj⟩ := d.projects_of_walks (good := good) (a₁ := a₁) (a₂ := a₂)
    (K := K) h base p₀ p sq y j origin src dst legs
    left right clear₀ hz₀ clear hz cap₀ cap
  refine ⟨⟨(V₀).positive p.mark, (V₀).tr p.route, rfl⟩, ?_, ?_⟩
  · exact End.recenter_cost (L := (L₀)) (f := f) (V₀) grid clear hk small hc rate hr radius p
  · intro F₁ frame
    exact d.returns (wet := wet) z θ angles p h base y j finish moved proj ev
      F₁ D mark loc frame pair flag

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
