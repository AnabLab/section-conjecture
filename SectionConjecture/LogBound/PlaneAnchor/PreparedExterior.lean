import SectionConjecture.LogBound.PlaneAnchor.PinchedLayout
import SectionConjecture.LogBound.PlaneAnchor.LocalExterior
import SectionConjecture.LogBound.PlaneAnchor.OrderedNodal
import SectionConjecture.LogBound.PlaneAnchor.PlacedDisks

/-!
# A normalized exterior before choosing the positive time

For trperiod, Lemma `lem:gen`, C2.5 and C2.16 of #2721. Fix the
component loops first, then choose a common branch radius and a compact
exterior product. The central inclusion retains both its original
projective image and its comparison with the ambient pencil.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Filter Topology Metric Set Smoothing PlaneEquation
open OAI.NumberTheory.Transcendence Analytic Betti PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Tangent

variable [Current] {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J)
    {ι : Type} [Fintype ι] {y : ι → J.A} {b : Terms d → J.A}
    {q : SFT.Cart (Sp.map r.p.ψ) r.I.Z (model W.a).sft} (L : PencilFamily y b q)
    {B : Type} [Fintype B] [DecidableEq B] {x : J.Pt}

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "par" => ((ι → ℂ) × (Terms d → ℂ) × ℂ)
local notation "e" => (fun _ : ι → ℂ => x.toRingHom)
local notation "F" => analyticPencil e (r.p.ψ ∘ W.a) b
local notation "fam" => localForm e (r.p.ψ ∘ W.a) b
local notation "centre" => ((0 : ι → ℂ), (0 : Terms d → ℂ), (0 : ℂ))

/-- The normalized paths and their actual central exterior, chosen before
the width or marked lift of the positive ray in trperiod, Lemma `lem:gen`.
Both normalized components use the same cuts as the total pencil. -/
structure PreparedExterior (M : RayBasis r B x) where
  axes : FamilyAxes r x e 0 b
  domains : AxisDomains axes
  radius : ℝ
  paths : domains.NormalizedPaths M.M radius
  reads : ∀ z ∈ closedBall (0 : ℂ) radius, domains.Reads 0 z
  window : Node.Chart.SeamWindow F (fun i : Option G => (axes.chart i).chart 0) 0 0
  K : Set par
  cuts : Node.Chart.Cuts F (fun i : Option G => (axes.chart i).chart 0)
    window.U K window.radius (fun _ => radius) (fun _ => radius)
  completion : Completion F window.U fam
  V : Set par
  isOpen : IsOpen V
  contains : centre ∈ V
  O : Type
  [top : TopologicalSpace O]
  [compact : CompactSpace O]
  product : cuts.Product (fun t : total window.U fam => t.val.1) completion.j V O
  central : C(r.I.Z.pt (J.seat x), total window.U fam)
  slice : product.Slice ⟨centre, contains⟩ central
  image : ∀ z, (central z).val = (centre, r.planeView x z)
  comparison : ∀ z, (central z).val.2 =
    (model (pencil L.P (r.p.ψ ∘ W.a) b)).j.pt (L.central.hom.pt z.val)
  exteriors : domains.Exteriors radius slice.old product.label

attribute [instance] PreparedExterior.top PreparedExterior.compact

/-- Choose the component radii and compact product for C2.5 and C2.16
of trperiod, Lemma `lem:gen`, before choosing any positive smoothing time.
The prescribed component loops survive every cut, including the tree cut. -/
theorem prepared_exterior [Cell.HBFinite] [BettiMarkingLaws] [TracePurity]
    (hq : q.hom = r.z.hom ≫ W.m.hom.hom)
    (hb : ∀ i, IsUnit (MvPolynomial.eval (r.p.ψ ∘ W.ν i) (form b)))
    (M : RayBasis r B x) : Nonempty (PreparedExterior r L M) := by
  have : IsProper r.I.C.π := IsProjective.isProper _
  have : Smooth r.I.J.π := r.l.smooth_π
  have : IsProjective r.I.J.π := IsProjective.of_isPullback r.l.pb inferInstance
  have : IsProper r.I.J.π := IsProjective.isProper _
  have : T2Space (r.I.N.pt (J.seat x)) := (r.I.hN (J.seat x)).homeomorph.t2Space
  have : T2Space (r.I.Z.pt (J.seat x)) :=
    T2Space.of_injective_continuous (r.planeView_injective x) (r.planeView x).continuous
  obtain ⟨pc, dc⟩ := r.component_dimension x
  obtain ⟨pj, dj, _⟩ := r.joining_dimension x
  have := pc
  have := pj
  have hol (a : J.A) : AnalyticAt ℂ (fun _ : ι → ℂ => x.toRingHom a) 0 :=
    analyticAt_const
  obtain ⟨axes⟩ := family_axes r x e 0 b rfl hol hb
  obtain ⟨A⟩ := axis_domains axes
  obtain ⟨s, U, op, mem, win, directions⟩ := Node.Chart.seam_windows
    (fun i : Option G => (axes.chart i).valid 0) axes.inj
  let window : Node.Chart.SeamWindow F (fun i : Option G => (axes.chart i).chart 0) 0 0 :=
    ⟨s, U, op, mem, win, directions⟩
  have bound : ∀ᶠ u : ℝ in 𝓝[>] 0, u < s / 2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos win.pos))
  obtain ⟨u, ⟨paths⟩, reads, small⟩ :=
    ((A.normalized_paths M.M dc dj).and ((A.reads 0).and bound)).exists
  have norm : ‖(u : ℂ)‖ < s / 2 := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg paths.positive.le] using small
  have nonzero : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr paths.positive.ne'
  obtain ⟨K, nh, cuts⟩ := window.cuts (half_lt_self win.pos)
    (fun _ => nonzero) (fun _ => nonzero) (fun _ => norm) (fun _ => norm)
  obtain ⟨K', cuts', completion, _, _, compact, V, openV, contains, product, _, _⟩ :=
    local_exterior hol (ordered_nodal r e 0) (lt_of_lt_of_le (by decide : 0 < 3) W.hd)
      (fun i => (axes.chart i).valid 0) window nh cuts
  let : CompactSpace (Smoothing.Exterior.fibreAt
      (fun t : total window.U fam => t.val.1)
      (cuts'.exterior (fun t : total window.U fam => t.val.1) completion.j) centre) :=
    isCompact_iff_compactSpace.mp (compact.inter_right
      (isClosed_eq continuous_subtype_val.fst continuous_const))
  obtain ⟨central, slice, image, comparison, ⟨exteriors⟩⟩ :=
    A.placed_disks L product hq rfl contains paths.positive reads
  exact ⟨{
    axes := axes
    domains := A
    radius := u
    paths := paths
    reads := reads
    window := window
    K := K'
    cuts := cuts'
    completion := completion
    V := V
    isOpen := openV
    contains := contains
    O := _
    product := product
    central := central
    slice := slice
    image := image
    comparison := comparison
    exteriors := exteriors }⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
