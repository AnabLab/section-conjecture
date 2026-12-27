import SectionConjecture.LogBound.MarkedCharts.DualNames
import SectionConjecture.LogBound.JointPlan.Centres.PrimalFrame

/-!
# The first frame of a moving system

Trmark 338–371 and 426–434. Compare a fixed continuous frame at
the sampled point with the frame carried there from home along
the arithmetic route. Use a single identification of the underlying
torsor in both frames. The chart used to read them can be arbitrary.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelTorsors

open AlgebraicGeometry Matrix
open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open EtalePathAction (Line)

variable {I : Type} [Fintype I] [DecidableEq I] {b l : ℕ}

section Change

variable {R : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
    {x y : R →+* ℂ} {ρ : Line x x →* GL I ℤ_[2]}
    {F : Torsor R (GL I (ZMod (2 ^ b)))}
    (hF : IsFrameTorsor ρ b F) (p : Line x y)

/-- The action on points is by precomposition with the inverse.
Read the relative frame with the current frame on the left. -/
theorem IsFrameTorsor.relative (hl : l ≤ b)
    {f g : Sol y F.A} {D : GL I (ZMod (2 ^ b))} (h : F.pushSol D g = f) :
    (reduce hl (hF.matrix p f))⁻¹ * reduce hl (hF.matrix p g) = reduce hl D := by
  rw [← h]
  change (reduce hl (hF.matrix p (g.comp (F.act D⁻¹).toAlgHom)))⁻¹ * _ = _
  rw [hF.right, map_inv, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

end Change

section Frame

variable {H : Hall} {X : ArithmeticSystem 2 H I} {h : X.Integral}
    {F : Torsor H.A (GL I (ZMod (2 ^ b)))}
    (hF : IsFrameTorsor h.onAnchorZ b F)

/-- Tag the very torsor used at this level by the reference identification. -/
def IsFrameTorsor.tag : Tagged (level h.onAnchorZ b) :=
  ⟨F, hF.choose, hF.choose_spec.1, fun g k => hF.choose_spec.2 k g⟩

/-- The comparison works in any starting chart, without an identification
of that chart path with the arithmetic route. -/
theorem IsFrameTorsor.carried (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t))
    (p : Line (H.loc H.zero).toRingHom (H.loc t).toRingHom)
    {K : Region} (hl : K.len ≤ b) :
    (reduce hl (hF.matrix p (hF.tag.frame t)))⁻¹ *
      reduce hl (hF.matrix p (r.sol (hF.tag.frame s))) = reduceP K (h.trZ s t r) := by
  have eq := hF.relative p hl (hF.tag.frame_transport s t r)
  refine eq.trans ((reduce_level h.onAnchorZ hl (H.moor s t r)).trans ?_)
  rw [← h.onAnchorZ_moor]
  rfl

end Frame

section Sample

open Tangent

variable {E : IntermediateField ℚ ℂ} {J : Type} [FiniteDimensional ℚ E] [Finite J]
    {B : BoundaryPair E J} [Current] {G : VariationBase B}
    {V : PolarizedFamily B I} (good : V.Good G) {a : Arc B} {φ : ℂ →+* ℂ} {s τ : ℂ}
    (v : a.RayLift φ s τ)

/-- The integral transport in the full moving label is exactly the one
appearing in the arithmetic frame law. -/
theorem sample_move :
    (V.value v).moveZ = good.integral.trZ a.home v.mark v.route := by
  have hv : (V.value v).Regular :=
    ⟨good.positive _, good.integral a.home v.mark v.route⟩
  apply ArithmeticSystem.Integral.up_injective
  rw [hv.move, good.integral.up_trZ]
  rfl

/-- A ray supplied by the polarized family, with its actual home,
mark and issued route. -/
theorem sample_frame {F : Torsor B.U.A (GL I (ZMod (2 ^ b)))}
    (hF : IsFrameTorsor good.integral.onAnchorZ b F)
    (p : Line (B.U.loc B.U.zero).toRingHom (B.U.loc v.mark).toRingHom)
    {K : Region} (hl : K.len ≤ b) :
    (reduce hl (hF.matrix p (hF.tag.frame v.mark)))⁻¹ *
      reduce hl (hF.matrix p (v.route.sol (hF.tag.frame a.home))) =
      reduceP K (V.value v).moveZ := by
  rw [sample_move good v]
  exact hF.carried a.home v.mark v.route p hl

end Sample
end SectionConjecture.LogBound.MarkedCharts.LevelTorsors
