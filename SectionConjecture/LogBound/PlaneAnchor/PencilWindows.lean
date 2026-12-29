import SectionConjecture.LogBound.PlaneAnchor.WindowConclusion
import SectionConjecture.LogBound.PlaneAnchor.PinchedMarking
import SectionConjecture.LogBound.PlaneAnchor.LogPencil
import SectionConjecture.LogBound.PlaneAnchor.PlaneLoops
import SectionConjecture.LogBound.PlaneAnchor.MatchingRows
import SectionConjecture.LogBound.PlaneAnchor.MarkedExterior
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
  sorry

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
