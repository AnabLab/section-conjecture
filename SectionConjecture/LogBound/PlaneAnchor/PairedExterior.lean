import SectionConjecture.LogBound.PlaneAnchor.PinchedLayout
import SectionConjecture.LogBound.PlaneAnchor.MarkedExterior
import SectionConjecture.LogBound.PlaneAnchor.MatchedCuts
import SectionConjecture.LogBound.PlaneAnchor.TwinSlices
import SectionConjecture.LogBound.PlaneAnchor.OrderedNodal

/-!
# Two marked products with common normalization cuts

For trperiod, Lemma `lem:gen`, C2.12–15 of #2721. Fix the component
loops before choosing the common radius. The moving and reference
products use one numerator family, one pair of endpoint sections at
each node and one logarithm of each first variation. Their initial
marked lifts remain independent, including when the free coefficient
is zero.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Filter Topology Metric Set Smoothing PlaneEquation
open OAI.NumberTheory.Transcendence Analytic Betti Geo PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open Cell

variable [Current] {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J)
    {ι : Type} [Fintype ι] {y : ι → J.A} {b : Terms d → J.A}
    {q : SFT.Cart (Sp.map r.p.ψ) r.I.Z (model W.a).sft} (L : PencilFamily y b q)
    [DecidableEq S.o] [DecidableEq S.a] {B : Type} [Fintype B] [DecidableEq B]
    (m : Marking L.P.star.U.H (Rows S B) (single (model L.coeffsAt).sft) 1)
    (lat : m.Lattice) (u : L.Adjoints W.hd m)

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "par" => ((ι → ℂ) × (Terms d → ℂ) × ℂ)

variable [TopologicalSpace (Option ((S.o ⊕ S.a) ⊕ Unit))]
    [DiscreteTopology (Option ((S.o ⊕ S.a) ⊕ Unit))]

variable (s : J.Mark) (g : Terms d → ℂ) (e : (ι → ℂ) → J.Pt)
    (mark ref : ((ι → ℂ) × (Terms d → ℂ) × ℂ) → ℂ → L.P.star.U.H.Mark)

local notation "p" => (J.loc s ∘ y)
local notation "F" => analyticPencil (fun t => Sol.toRingHom (e t)) (r.p.ψ ∘ W.a) b

/-- The two exteriors are chosen before the common paths are subdivided.
The saved slice evaluations apply to every later choice of dual loops. -/
structure PairedExterior where
  base : e p = J.loc s
  hol : ∀ a : J.A, AnalyticAt ℂ (fun t => (e t).toRingHom a) p
  left : ∀ᶠ t : J.Pt in 𝓝 (J.loc s), e (t ∘ y) = t
  right : ∀ᶠ t in 𝓝 p, e t ∘ y = t
  moving_sheet : L.P.LogSheet e p g mark
  reference_sheet : L.P.LogSheet e p 0 ref
  N : Rows S B → par × ℂ × ℂ → ℂ
  analytic : ∀ i k z, AnalyticAt ℂ (N i) ((p, k, 0), z)
  face : ∀ i t k z, N i ((t, k, 0), z) = N i ((t, 0, 0), z)
  slices : ∀ k, ∀ᶠ t : par in 𝓝 (p, k, (0 : ℂ)), ∀ a : L.P.star.U.H.Mark,
    L.P.coords (L.P.star.U.H.loc a) =
      MvPolynomial.eval₂Hom (e t.1).toRingHom
        (OAI.AlgebraicGeometry.ZilberPink.Transport.splice t.2.1 t.2.2) →
    ∀ c : (L.measured W.hd m lat u).LoopCoordinates,
      PlaneTest.MarkedPlane.Presentation.SliceData (L.measured W.hd m lat u) (c.cart a) F t N
  basis : RayBasis r B (J.loc s)
  axes : FamilyAxes r (J.loc s) (fun t => (e t).toRingHom) p b
  domains : AxisDomains axes
  radius : ℝ
  paths : domains.NormalizedPaths basis.M radius
  moving_reads : ∀ z ∈ closedBall (0 : ℂ) radius, domains.Reads g z
  reference_reads : ∀ z ∈ closedBall (0 : ℂ) radius, domains.Reads 0 z
  window : Node.Chart.SeamWindow F (fun i : Option G => (axes.chart i).chart g) p g
  reference_window : Node.Chart.SeamWindow F (fun i : Option G => (axes.chart i).chart 0) p 0
  reading_radius : ℝ
  reading_positive : 0 < reading_radius
  moving_bound : reading_radius < window.radius
  reference_bound : reading_radius < reference_window.radius
  radius_bound : radius < reading_radius
  cuts : Node.MatchedCuts axes.chart N window reference_window reading_radius
    (fun _ => radius) (fun _ => radius)
  moving : MarkedExterior L.P (r.p.ψ ∘ W.a) b L.coeffsAt e cuts.left mark
  reference : MarkedExterior L.P (r.p.ψ ∘ W.a) b L.coeffsAt e cuts.right ref

set_option maxHeartbeats 400000 in
/-- Choose both marked exterior products at one normalization radius,
with common finite parts, logarithms and terminal sections, for
trperiod, Lemma `lem:gen`, C2.12–15. The choices do not identify the two
initial lifts and require no nonvanishing hypothesis on the free coefficient. -/
theorem paired_exterior [Cell.HBFinite] [BettiMarkingLaws] [TracePurity]
    (hb : ∀ i, IsUnit (MvPolynomial.eval (r.p.ψ ∘ W.ν i) (form b)))
    (size : Module.finrank ℚ ((single r.I.C).HB (J.seat (J.loc s)) ℚ 1) = Fintype.card B)
    (he : HolAt e p)
    (left : ∀ᶠ t : J.Pt in 𝓝 (J.loc s), e (t ∘ y) = t)
    (right : ∀ᶠ t in 𝓝 p, e t ∘ y = t)
    (hm : L.P.LogSheet e p g mark) (hr : L.P.LogSheet e p 0 ref) :
    Nonempty (PairedExterior r L m lat u s g e mark ref) := by
  have : IsProper r.I.C.π := IsProjective.isProper _
  have : Smooth r.I.J.π := r.l.smooth_π
  have : IsProjective r.I.J.π := IsProjective.of_isPullback r.l.pb inferInstance
  have : IsProper r.I.J.π := IsProjective.isProper _
  have : T2Space (r.I.N.pt (J.seat (J.loc s))) := (r.I.hN (J.seat (J.loc s))).homeomorph.t2Space
  obtain ⟨pc, dc⟩ := r.component_dimension (J.loc s)
  obtain ⟨pj, dj, -⟩ := r.joining_dimension (J.loc s)
  have := pc
  have := pj
  have hol (a : J.A) : AnalyticAt ℂ (fun t => (e t).toRingHom a) p :=
    ((Sol.regAt_apply _ a).comp he).analyticAt
  have back : e p = J.loc s := left.self_of_nhds
  obtain ⟨N, analytic, face, slices⟩ :=
    L.twin_slices W.hd m lat u (fun t => (e t).toRingHom) p hol
  obtain ⟨basis⟩ := ray_basis r (J.loc s) size
  obtain ⟨axes⟩ := family_axes r (J.loc s) (fun t => (e t).toRingHom) p b
    (congrArg Sol.toRingHom back) hol hb
  obtain ⟨domains⟩ := axis_domains axes
  obtain ⟨ρ, hρ, window, window₀, bound₁, bound₀, δ, hδ, hδρ, choose⟩ :=
    Node.matched_cuts axes.chart axes.nodal axes.inj g analytic face
  have bound : ∀ᶠ t : ℝ in 𝓝[>] 0, t < δ :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)
  obtain ⟨t, ⟨paths⟩, moving_reads, reference_reads, small⟩ :=
    ((domains.normalized_paths basis.M dc dj).and
      ((domains.reads g).and ((domains.reads 0).and bound))).exists
  have nz : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr paths.positive.ne'
  have norm : ‖(t : ℂ)‖ < δ := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg paths.positive.le] using small
  obtain ⟨cuts⟩ := choose (fun _ => t) (fun _ => t)
    (fun _ => nz) (fun _ => nz) (fun _ => norm) (fun _ => norm)
  have : Smooth (model L.coeffsAt).sft.π := L.smooth
  have : GeometricallyConnected (model L.coeffsAt).sft.π := L.connected
  have image (a : (model L.coeffsAt).X.pt ℂ) :
      (model (pencil L.P (r.p.ψ ∘ W.a) b)).j.pt (L.generic.hom.pt a) =
        (model L.coeffsAt).j.pt a := by
    rw [L.plane, Scheme.pt.pt_comp]
  have nodes := ordered_nodal r (fun t => (e t).toRingHom) p
  have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 3) W.hd
  obtain ⟨moving⟩ := marked_exterior L.P (r.p.ψ ∘ W.a) b L.coeffsAt e cuts.left mark
    L.generic L.dimension image L.face he hm nodes hd (fun i => (axes.chart i).valid g)
  obtain ⟨reference⟩ := marked_exterior L.P (r.p.ψ ∘ W.a) b L.coeffsAt e cuts.right ref
    L.generic L.dimension image L.face he hr nodes hd (fun i => (axes.chart i).valid 0)
  exact ⟨{
    base := back
    hol := hol
    left := left
    right := right
    moving_sheet := hm
    reference_sheet := hr
    N := N
    analytic := analytic
    face := face
    slices := slices
    basis := basis
    axes := axes
    domains := domains
    radius := t
    paths := paths
    moving_reads := moving_reads
    reference_reads := reference_reads
    window := window
    reference_window := window₀
    reading_radius := ρ
    reading_positive := hρ
    moving_bound := bound₁
    reference_bound := bound₀
    radius_bound := small.trans hδρ
    cuts := cuts
    moving := moving
    reference := reference }⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
