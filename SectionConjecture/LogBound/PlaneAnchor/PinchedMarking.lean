import SectionConjecture.LogBound.PlaneAnchor.PinchedLayout
import SectionConjecture.LogBound.PlaneAnchor.PreparedExterior
import SectionConjecture.LogBound.PlaneAnchor.TotalRay
import SectionConjecture.LogBound.PlaneAnchor.PositiveRay
import SectionConjecture.LogBound.PlaneAnchor.ShortPinchProbe
import SectionConjecture.LogBound.PlaneAnchor.ProjectiveMarking

/-!
# From the two normalized exteriors to a marked pinch

For trperiod, Lemma `lem:gen`, C2.5 and C2.16. The ray, the collapse
and the motion of smooth points are chosen together. The graph returns
and the relation on the waists then use the same parametrized necks.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Tangent
open Betti PlaneEquation Cell Smoothing Smoothing.Necks
open scoped unitInterval

variable [Current] {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J)
    {ι : Type} [Finite ι] {y : ι → J.A} {b : Terms d → J.A}
    {q : SFT.Cart (Sp.map r.p.ψ) r.I.Z (model W.a).sft} (L : PencilFamily y b q)
    {B : Type} [Fintype B] [DecidableEq B] {x : J.Pt}

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)

variable [Fintype ι] [TopologicalSpace (Option ((S.o ⊕ S.a) ⊕ Unit))]
    [DiscreteTopology (Option ((S.o ⊕ S.a) ⊕ Unit))]

/-- The remaining smoothing step of trperiod, Lemma `lem:gen`, C2.5
and C2.16 of #2721. The normalized loops, common radius, compact
exterior product and original central comparison are already fixed.
Choose a sufficiently short positive ray, its labelled pinch and the
radial sweeps on this product. Use `RayCut.of_total` for the motion.
This geometric assembly needs further decomposition. -/
theorem PreparedExterior.pinched_product [Cell.HBFinite] [BettiMarkingLaws]
    [TracePurity] [Purity] (M : RayBasis r B x) (P : PreparedExterior r L M) :
    ∃ D : RayCut r L x, Nonempty (RayMotion r L D) ∧ Nonempty (PinchedLayout r L D M) := by
  sorry

/-- Large task for trperiod.tex 1145–1151, #2721 C2.5. Reserved for worker-4.
Choose the actual positive ray together with its labelled
pinch and motion. Use `family_axes` and `AxisDomains.normalized_paths`
before `positive_ray`. Use `clock_crossing` on the necks, the original
plane comparison for both central inclusions, `short_pinch_probe` for
the sweeps, and `RayCut.of_total` for the motion on the same pinch. -/
theorem pinched_product [Cell.HBFinite] [BettiMarkingLaws] [TracePurity] [Purity]
    (hq : q.hom = r.z.hom ≫ W.m.hom.hom)
    (hb : ∀ i, IsUnit (MvPolynomial.eval (r.p.ψ ∘ W.ν i) (form b)))
    (M : RayBasis r B x) :
    ∃ D : RayCut r L x, Nonempty (RayMotion r L D) ∧ Nonempty (PinchedLayout r L D M) := by
  obtain ⟨P⟩ := prepared_exterior r L hq hb M
  exact P.pinched_product r L M

variable {D : RayCut r L x} {M : RayBasis r B x} (F : PinchedLayout r L D M)

local notation "Y" => SFT.pt (PSpace.Embedded.sft (model L.coeffsAt))
  (L.P.star.U.H.seat (L.P.star.U.H.loc (D.ray.lift 1)))

/-- Large task for trperiod.tex 1145–1151, #2721 C2.16.
Apply `labelled_returns` with the three paths from
`RadiusArcs.outgoing`, `exterior`, `incoming` on this layout. Use
`pinch.inside` and `pinch.outside` via `same`. To identify the endpoints
use injectivity of `old` and the seam equivalence in `collars`.
The return through P reverses the tree crossing. -/
theorem pinched_returns (i : G) :
    ∃ l : ReturnLegs F.near F.neck F.curve F.line (fun j => pencilSigns S j = 1) i 1 1 1 1,
      Projects (B := B) r x (.inr i) ((l.cutGraph F.lo F.hi).map D.f.continuous) := by
  sorry

/-- Medium task for trperiod.tex 1145–1151, #2721 C2.5.
Use `Restriction.joining_dimension` and `Loops.relation_of_full_rims`
with the circles of `F.paths`, the bijection `F.A.line` and the angular
identity `F.rim`. The coefficient of each self-node is zero. -/
theorem pinched_relation [Cell.HBFinite] [BettiMarkingLaws] [TracePurity] [Purity]
    {z : Y}
    (K : Loops B F.near F.neck waistTime F.curve F.line (fun i => pencilSigns S i = 1) z)
    (phase : K.d = fun _ => 1) : K.Relation := by
  sorry

/-- Large task for trperiod.tex 1145–1151, #2721 C2.5 and C2.16.
Apply `ComponentBasis.with_cuts` to `M.M` and the
given returns. Use `CutLabels.bound` via `F.index` and `Loops.cut_marking`
with `F.turn`, then `RayCut.marked`. Forget only the avoidance proof in
the input basis there. The component projections are `M.projects`. -/
theorem pinched_marking [Cell.HBFinite] [BettiMarkingLaws] [TracePurity] [Purity]
    [DecidableEq S.o] [DecidableEq S.a]
    (size : finrank ℚ ((single r.I.C).HB (J.seat x) ℚ 1) = Fintype.card B)
    (returns : ∀ i : G,
      ∃ l : ReturnLegs F.near F.neck F.curve F.line (fun j => pencilSigns S j = 1) i 1 1 1 1,
        Projects (B := B) r x (.inr i) ((l.cutGraph F.lo F.hi).map D.f.continuous))
    (relation : ∀ {z : Y}
      (K : Loops B F.near F.neck waistTime F.curve F.line (fun i => pencilSigns S i = 1) z),
      K.d = (fun _ => 1) → K.Relation) :
    Nonempty (RayLoops r L B D) := by
  sorry

/-- Construct the pinch at the component's own rank. Apply this both
to an auxiliary enumeration and to the actual component indices. -/
theorem pinch_at_rank [Cell.HBFinite] [BettiMarkingLaws] [TracePurity] [Purity]
    [DecidableEq S.o] [DecidableEq S.a]
    (hq : q.hom = r.z.hom ≫ W.m.hom.hom)
    (hb : ∀ i, IsUnit (MvPolynomial.eval (r.p.ψ ∘ W.ν i) (form b)))
    (x : J.Pt) (size : finrank ℚ ((single r.I.C).HB (J.seat x) ℚ 1) = Fintype.card B) :
    ∃ D : RayCut r L x, Nonempty (RayMotion r L D) ∧ Nonempty (RayLoops r L B D) := by
  obtain ⟨M⟩ := ray_basis r x size
  obtain ⟨D, motion, ⟨F⟩⟩ := pinched_product r L hq hb M
  exact ⟨D, motion, pinched_marking r L F size (pinched_returns r L F)
    (fun K => pinched_relation r L F K)⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
