import SectionConjecture.LogBound.PlaneAnchor.PencilAmbient
import SectionConjecture.LogBound.PlaneAnchor.RadialSweep
import SectionConjecture.LogBound.PlaneAnchor.StraightSection

/-!
# The projective lift on the original section and all short segments

For C2.16 of trperiod, Lemma `lem:gen`, identify the two ends of the
ambient probe in the Cartesian models. The cut keeps the initial mark,
so there is one comparison map for all positive times.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent FlagGeneration.CurveDetection
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)
open SectionConjecture.LogBound.PlaneAnchor.Transport CurveAnchor
open scoped unitInterval

variable {d : ℕ} {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Finite ι]
    {H : AffineChart E} {z : ι → H.A} {F : MvPolynomial (Option (Terms d)) H.A}
    {P : PlaneChart H z F} (D : P.ZeroSection) (a b : Terms d → H.A)
    {B : Type} [TopologicalSpace B] (e : B → H.H.Pt) (p : B)
    {U : Set (B × (Terms d → ℂ) × ℂ)}
    {Z : SchFT H.H.A} {Y : SchFT P.star.U.H.A}

local notation "edge" => P.sectionEdge D.ρ D.h0 D.s
local notation "pts" => total U (localForm (fun s => Sol.toRingHom (e s)) a b)
local notation "M" => model (pencil P a b)
private abbrev Pos := ↥(Set.Ioi (0 : I))

set_option maxHeartbeats 400000 in
/-- The three ambient identities of `Product.sweeps`. At the end of
each short segment use the smooth Cartesian map at that same cut. -/
theorem ray_ambient (he : Continuous fun t : U => e t.val.1)
    (ok : ∀ t : U, eval₂ (e t.val.1).toRingHom (splice t.val.2.1 t.val.2.2) F ≠ 0)
    (A : SFT.Cart (Sp.map (edge).base) Z (M).sft)
    (C : SFT.Cart (Sp.map (edge).loc) Y (M).sft)
    (α : MarkedRay P.star.U.H edge (e p).toRingHom)
    (w : ℂ) (coord : ∀ t : I, (α.ray.point t).comp P.p.toRingHom =
      eval₂Hom (e p).toRingHom (splice (0 : Terms d → ℂ) ((t : ℂ) * w)))
    (i₀ : C(Z.pt (H.H.seat (e p)), ↥pts))
    (i : ∀ t : Pos, C(Y.pt (P.star.U.H.seat (P.star.U.H.loc (α.lift t.val))), ↥pts))
    (first : ∀ y, (i₀ y).val = ((p, 0, 0), (M).j.pt (A.hom.pt y.val)))
    (last : ∀ t y, (i t y).val = ((p, 0, (t.val : ℂ) * w), (M).j.pt (C.hom.pt y.val))) :
    ∃ k : C(↥pts, (M).X.pt ℂ),
      (∀ (t : I) (q : ↥pts), q.val.1 = (p, 0, (t : ℂ) * w) →
        (M).π.pt (k q) = raySegment (S := H.H) (y := e p) α t) ∧
      (∀ y, k (i₀ y) = A.hom.pt y.val) ∧
      ∀ (t : I) (ht : 0 < t) y,
        k (i ⟨t * 1, mul_pos ht (zero_lt_one : (0 : I) < 1)⟩ y) =
          C.hom.pt y.val := by
  obtain ⟨k, lift⟩ := pencil_ambient P a b e he ok
  have read (t : I) (q : ↥pts) (h : q.val.1 = (p, 0, (t : ℂ) * w)) :
      (M).π.pt (k q) = raySegment (S := H.H) (y := e p) α t ∧
        (M).j.pt (k q) = q.val.2 := by
    apply lift
    change (Sp.pt (α.ray.point t)).toRingHom.comp P.p.toRingHom = _
    rw [Sp.toRingHom_pt, h]
    exact coord t
  refine ⟨k, fun t q h => (read t q h).1, fun y => ?_, fun t ht y => ?_⟩
  · have h := read 0 (i₀ y) (by rw [first]; simp)
    have hz := raySegment_start (S := H.H) (y := e p) α
    exact (M).pt_ext (h.1.trans (hz.symm.trans (A.pt y).property.symm))
      (h.2.trans (congrArg Prod.snd (first y)))
  · let s : Pos := ⟨t * 1, mul_pos ht zero_lt_one⟩
    have h := read s.val (i s y) (congrArg Prod.fst (last s y))
    have ht' := raySegment_end (S := H.H) (y := e p) (cut (D := H.H) (x := e p) α t ht)
    exact (M).pt_ext (h.1.trans (ht'.symm.trans (C.pt y).property.symm))
      (h.2.trans (congrArg Prod.snd (last s y)))

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
