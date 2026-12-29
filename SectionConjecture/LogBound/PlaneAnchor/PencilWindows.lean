import SectionConjecture.LogBound.PlaneAnchor.WindowConclusion
import SectionConjecture.LogBound.PlaneAnchor.PinchedMarking
import SectionConjecture.LogBound.PlaneAnchor.LogPencil
import SectionConjecture.LogBound.PlaneAnchor.PlaneLoops
import SectionConjecture.LogBound.PlaneAnchor.MatchingRows
import SectionConjecture.LogBound.PlaneAnchor.MarkedExterior
import SectionConjecture.LogBound.PlaneAnchor.PairedCentral
import SectionConjecture.LogBound.PlaneAnchor.PairedExterior
import SectionConjecture.LogBound.PlaneAnchor.PairedWindow
import SectionConjecture.LogBound.PlaneAnchor.TwinSlices
import SectionConjecture.LogBound.PlaneAnchor.PlacedFibre
import SectionConjecture.LogBound.PlaneAnchor.ProjectiveMarking
import SectionConjecture.LogBound.CurveAnchor.Ray

/-!
# A common exterior on the moving and reference charts

For trperiod, Lemma `lem:gen`, C2.12–15. The subdivided paths are
fixed before choosing affine representatives for the marked cycles.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Matrix MvPolynomial Filter
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open Analytic Betti IncidenceSpread PlaneEquation PlaneTest Cell
open scoped Topology unitInterval

variable [Current] {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
  {d : ℕ} {W : S.Source d} (r : W.Restriction J)
  {ι : Type} [Finite ι] {y : ι → J.A} {b : Terms d → J.A}
  {q : SFT.Cart (Sp.map r.p.ψ) r.I.Z (model W.a).sft} (L : PencilFamily y b q)
  (hq : q.hom = r.z.hom ≫ W.m.hom.hom)
  (hb : ∀ i, IsUnit (eval (r.p.ψ ∘ W.ν i) (form b)))

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local instance : IsNoetherianRing L.P.star.U.H.A :=
  Algebra.FiniteType.isNoetherianRing L.P.star.U.H.E L.P.star.U.H.A

variable [DecidableEq S.o] [DecidableEq S.a] {B : Type} [Fintype B] [DecidableEq B]
  (m : Marking L.P.star.U.H (Rows S B) (single (model L.coeffsAt).sft) 1)
  (lat : m.Lattice) (u : L.Adjoints W.hd m)

local notation "par" => ((ι → ℂ) × (Terms d → ℂ) × ℂ)
local notation "N" => Rows S B

/-- Medium task for trperiod.tex 1145–1151, #2721 C2.12–15.
Apply `plane_loops` to the supplied integral marking, using the same
chart at coordinate one as `PencilFamily.measured`. The leading
coefficient comes from `L.infinity_star` as in `PencilFamily.adjoints`. -/
theorem sheet_coordinates
    (a : Marking L.P.star.U.H N (single (model L.coeffsAt).sft) 1) (h : a.Lattice) :
    ∃ c : (L.measured W.hd m lat u).LoopCoordinates, c.m = a := by
  have top : IsUnit (eval ![1, 0, 0] (form L.coeffsAt)) := (IsUnit.mul_iff.mp L.infinity_star).1
  choose γ cart t j read using plane_loops L.coeffsAt a h L.smooth L.connected L.dimension top
  exact ⟨⟨a, h, γ, cart, fun s => (read s).1⟩, rfl⟩

set_option maxHeartbeats 400000 in
/-- For trperiod, Lemma `lem:gen`, C2.12–15. Subdivide each path once on
the central fibre and realize both sets of tests using the two lifts of
the same path. The two lattices can use different initial markings. -/
theorem PairedExterior.subdivided_windows [Cell.HBFinite] [BettiMarkingLaws]
    [TracePurity] [Purity] [Fintype ι]
    [TopologicalSpace (Option G)] [DiscreteTopology (Option G)]
    {s : J.Mark} {g : Terms d → ℂ} {e : (ι → ℂ) → J.Pt}
    {mark ref : par → ℂ → L.P.star.U.H.Mark}
    (F : PairedExterior r L m lat u s g e mark ref)
    (hq : q.hom = r.z.hom ≫ W.m.hom.hom) :
    let p := J.loc s ∘ y
    let eqn := analyticPencil (fun t => (e t).toRingHom) (r.p.ψ ∘ W.a) b
    let join : G → Prop := fun i => pencilSigns S i = 1
    letI : DecidablePred join := fun i => inferInstanceAs (Decidable (pencilSigns S i = 1))
    ∃ (comp : B → Arc.Subdivision eqn F.N p g)
      (curve : G → Arc.Subdivision eqn F.N p g)
      (line : ∀ i, join i → Arc.Subdivision eqn F.N p g),
      let moving := F.cuts.blocks.cycles (fun i => (comp i).paired.block)
        (fun i => (curve i).paired.block) (fun i h => (line i h).paired.block)
      let reference := F.cuts.blocks.atZero.cycles (fun i => (comp i).paired.referenceBlock)
        (fun i => (curve i).paired.referenceBlock) (fun i h => (line i h).paired.referenceBlock)
      Nonempty ((L.measured W.hd m lat u).SheetWindow moving mark) ∧
        Nonempty ((L.measured W.hd m lat u).SheetWindow reference ref) := by
  have : T2Space (r.I.Z.pt (J.seat (J.loc s))) :=
    T2Space.of_injective_continuous (r.planeView_injective _) (r.planeView _).continuous
  obtain ⟨A⟩ := F.centered hq F.moving F.moving_reads
  obtain ⟨A₀⟩ := F.centered hq F.reference F.reference_reads
  choose comp hc hc₀ using F.component_tests A A₀
  choose curve hr hr₀ using F.curve_tests A A₀
  choose line hl hl₀ using F.line_tests A A₀
  have radius : (F.radius : ℂ) ∈ Metric.closedBall (0 : ℂ) F.radius := by
    simp [Metric.mem_closedBall, abs_of_pos F.paths.positive]
  refine ⟨comp, curve, line, ?_, ?_⟩
  · exact F.window_of_tests F.moving_sheet F.moving F.cuts.agree (F.moving_reads _ radius)
      A.Z A.image A.E (fun i => (comp i).paired.block)
      (fun i => (curve i).paired.block) (fun i h => (line i h).paired.block) hc hr hl
  · exact F.window_of_tests F.reference_sheet F.reference (fun _ _ => ⟨rfl, rfl⟩)
      (F.reference_reads _ radius) A₀.Z A₀.image A₀.E (fun i => (comp i).paired.referenceBlock)
      (fun i => (curve i).paired.referenceBlock) (fun i h => (line i h).paired.referenceBlock)
      hc₀ hr₀ hl₀

include hq hb in
/-- Large task for trperiod.tex 1145–1151, #2721 C2.12–15. Reserved for worker-4.
Choose both small products by `twin_slices`, `family_axes`,
`normalized_paths` and `marked_exterior`. Use one subdivision of each
central leg and one logarithm for each first variation in
`NeckBlocks.match_arcs`. Use `Loops.cut_marking` and `CutBasis.based_dual`
at the two starting points. Use `placed_fibre` on the affine chart in
each product. The same central pieces must work even when the free
coefficient vanishes and the initial marks differ. -/
theorem paired_exteriors [Fintype ι] [Cell.HBFinite] [BettiMarkingLaws] [TracePurity] [Purity]
    [TopologicalSpace (Option G)] [DiscreteTopology (Option G)]
    (s : J.Mark) (g : Terms d → ℂ)
    (size : Module.finrank ℚ ((single r.I.C).HB (J.seat (J.loc s)) ℚ 1) = Fintype.card B)
    (e : (ι → ℂ) → J.Pt) (he : HolAt e (J.loc s ∘ y))
    (left : ∀ᶠ t : J.Pt in 𝓝 (J.loc s), e (t ∘ y) = t)
    (right : ∀ᶠ t in 𝓝 (J.loc s ∘ y), e t ∘ y = t)
    (mark ref : par → ℂ → L.P.star.U.H.Mark)
    (hm : L.P.LogSheet e (J.loc s ∘ y) g mark)
    (hr : L.P.LogSheet e (J.loc s ∘ y) 0 ref) :
    let Z := L.measured W.hd m lat u
    let join : G → Prop := fun i => pencilSigns S i = 1
    letI : DecidablePred join := fun i => inferInstanceAs (Decidable (pencilSigns S i = 1))
    let p := J.loc s ∘ y
    let t := (p, (0 : Terms d → ℂ), (0 : ℂ))
    ∃ (A : CycleBlocks B join (p, g, (0 : ℂ)) (fun y : par => y.2.2) t)
      (A₀ : CycleBlocks B join t (fun y : par => y.2.2) t),
      A.SamePieces A₀ ∧ Nonempty (Z.SheetWindow A mark) ∧ Nonempty (Z.SheetWindow A₀ ref) := by
  obtain ⟨F⟩ := paired_exterior r L m lat u s g e mark ref hb size he left right hm hr
  obtain ⟨comp, curve, line, moving, reference⟩ := F.subdivided_windows r L m lat u hq
  exact ⟨_, _, F.cuts.blocks.match_arcs comp curve line, moving, reference⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
