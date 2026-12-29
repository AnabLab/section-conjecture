import SectionConjecture.LogBound.PlaneAnchor.PreparedLattice
import SectionConjecture.LogBound.PlaneAnchor.PreparedRay
import SectionConjecture.LogBound.PlaneAnchor.ReadyExterior
import SectionConjecture.LogBound.PlaneAnchor.RayAmbient
import SectionConjecture.LogBound.PlaneAnchor.SliceSweeps
import SectionConjecture.LogBound.PlaneAnchor.MarkedSheets
import SectionConjecture.LogBound.PlaneAnchor.SheetEstimates
import SectionConjecture.LogBound.PlaneAnchor.RayCollarMotion

/-!
# Sweeping a prepared pinch

For trperiod, Lemma `lem:gen`, C2.5 and C2.16 of #2721. The short
probes, the positive turn and the motion back to the central plane all
use the same placed cylinders at the outer end of the ray.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Module Smoothing Smoothing.Necks PlaneEquation
open OAI.NumberTheory.Transcendence Betti Analytic PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Tangent
open scoped unitInterval

variable [Current] {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} {r : W.Restriction J}
    {ι : Type} [Fintype ι] {y : ι → J.A} {b : Terms d → J.A}
    {q : SFT.Cart (Sp.map r.p.ψ) r.I.Z (model W.a).sft} {L : PencilFamily y b q}
    {B : Type} [Fintype B] [DecidableEq B] {x : J.Pt}

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "par" => ((ι → ℂ) × (Terms d → ℂ) × ℂ)
local notation "F" => analyticPencil (fun _ : ι → ℂ => x.toRingHom) (r.p.ψ ∘ W.a) b
local notation "fam" => localForm (fun _ : ι → ℂ => x.toRingHom) (r.p.ψ ∘ W.a) b
local notation "centre" => ((0 : ι → ℂ), (0 : Terms d → ℂ), (0 : ℂ))

open Filter Topology
open SectionConjecture.LogBound.PlaneAnchor.Transport (sheetDomain)

variable [TopologicalSpace (Option ((S.o ⊕ S.a) ⊕ Unit))]
    [DiscreteTopology (Option ((S.o ⊕ S.a) ⊕ Unit))]
    {M : RayBasis r B x} (P : PreparedExterior r L M)

private abbrev posTime := ↥(Set.Ioi (0 : I))
private abbrev endTime : posTime := ⟨1, (zero_lt_one : (0 : I) < 1)⟩

section Motion

variable (D : RayCut r L x)

local notation "Y" => SFT.pt (PSpace.Embedded.sft (model L.coeffsAt))
  (L.P.star.U.H.seat (L.P.star.U.H.loc (D.ray.lift 1)))

omit [Fintype B] in
/-- Transport the central slice to the initial parameter of the closed
segment. At the smooth end use the original star image. -/
private theorem PreparedExterior.motion (a : C(I, ↥P.V))
    (ha : ∀ t, 0 < t → (a t).val = (0, 0, Puiseux.q (D.ray.ray.z t)))
    {o : ↥P.V} (ho : o = a 0) (Z₀ : P.product.Slice o P.central)
    {i : C(Y, total P.window.U fam)} (Z : P.product.Slice (a 1) i)
    (image : ∀ z, (i z).val.2 = (model L.coeffsAt).j.pt z.val)
    (log : Option G → I → ℂ) (hc : ∀ j, ContinuousOn (log j) (Set.Ioi 0))
    (hn : ∀ j t, 0 < t → (log j t).re < 0)
    (hr : ∀ j, Tendsto (fun t => (log j t).re) (𝓝[>] (0 : I)) atBot)
    (hi : ∀ j, ∃ b : ℝ, Tendsto (fun t => (log j t).im) (𝓝[>] (0 : I)) (𝓝 b))
    (c : ∀ j : Option G, ((P.axes.chart j).chart 0).Cylinder F o.val P.radius P.radius
      (Node.cone P.radius P.radius))
    (m : ∀ j : Option G, ∀ t, 0 < t → ((P.axes.chart j).chart 0).Cylinder F
      (a t).val P.radius P.radius (Node.neck P.radius P.radius (log j t)))
    (long : Pinch Z₀.old Z.old (Necks.assemble fun j => (c j).place Z₀.affine)
      (Necks.assemble fun j => (m j 1 zero_lt_one).place Z.affine) (placedNodes c Z₀.affine) waistTime)
    (same : long.f = D.f) : Nonempty (RayMotion r L D) := by
  subst o
  exact D.of_collars r L (fun _ : ι → ℂ => x.toRingHom) 0 rfl P.product
    P.completion.base a ha P.central i (fun z => congrArg Prod.snd (P.image z)) image
    log hc hn hr hi c m Z₀ Z
    (Z₀.collars Z c (fun j => m j 1 zero_lt_one) (fun j => hn j 1 zero_lt_one)) long same

end Motion

open PreparedExterior

variable [Cell.HBFinite] [BettiMarkingLaws] [TracePurity] [Purity]

set_option maxHeartbeats 400000 in
/-- Place the cylinders over the lifted ray. Fix the long pinch first,
then obtain the short probes and use its terminal placement for the turn. -/
private theorem PreparedExterior.swept_pinch (R : Ready P)
    (loc : C(↥(sheetDomain P.V), L.P.star.U.H.Pt))
    (T : Node.Chart.Cuts.Product.Sheets F R.read (fun t : total P.window.U fam => t.val.1)
      P.V (model L.coeffsAt).sft loc)
    (A : RayData P loc T)
    (i : ∀ t : posTime, C((model L.coeffsAt).sft.pt
      (L.P.star.U.H.seat (L.P.star.U.H.loc (A.ray.lift t.val))), total P.window.U fam))
    (Z : ∀ t, P.product.Slice (T.point (A.lift t)) (i t))
    (rep : ∀ t z, (i t z).val = ((A.lift t).val.1,
      (model (pencil L.P (r.p.ψ ∘ W.a) b)).j.pt (L.generic.hom.pt z.val)))
    (inc : ∀ t z h, T.map ⟨i t z, h⟩ = z.val) :
    ∃ D : RayCut r L x, Nonempty (RayMotion r L D) ∧ Nonempty (PinchedLayout r L D M) := by
  classical
  have : Smooth (model L.coeffsAt).sft.π := L.smooth
  have : GeometricallyConnected (model L.coeffsAt).sft.π := L.connected
  let c := fun j => ((P.cuts.windows.window j _ P.window.centre).central
    (P.cuts.below j).le (P.cuts.above j).le rfl).some
  let n := fun (t : posTime) j => (T.valid (A.lift t) j).some
  obtain ⟨long, pt, loops, basis, desc, dual⟩ := P.terminal_lattice
    (model L.coeffsAt).sft (A.ray.lift 1) L.dimension
    (t := T.point (A.lift endTime)) (i := i endTime) (Z endTime) c
    (fun j => (n endTime j).cylinder) (fun j => (n endTime j).negative)
  obtain ⟨labels⟩ := cut_labels r x
  obtain ⟨⟨norm⟩, -⟩ := CutLabels.bound r x labels M.component_size
  obtain ⟨k, proj, h₀, h₁⟩ := ray_ambient L.D (r.p.ψ ∘ W.a) b (fun _ : ι → ℂ => x) 0
    continuous_const R.away L.central L.generic A.ray A.width A.coord P.central i
    (fun z => by
      have hz := congrArg Prod.fst (P.image z)
      exact Prod.ext hz (P.comparison z))
    (fun t z => by rw [rep, A.along])
  have hV : centre ∈ interior P.V := mem_interior_iff_mem_nhds.mpr
    (P.isOpen.mem_nhds P.contains)
  have sweeps := P.product.sweeps (L := J) (x := x) L.dimension L.central L.generic A.ray hV
    P.completion.embed.injective P.completion.base T A.lift A.location A.width A.along
    norm.regX rfl P.slice c i Z n inc k proj h₀ h₁ long loops desc dual
  let D : RayCut r L x := ⟨A.ray, A.width, A.pos, A.coord, A.log, A.logs, A.star,
    A.circles, A.last, A.path, A.closes, A.winds, long.f, sweeps⟩
  refine ⟨D, ?_, ?_⟩
  · obtain ⟨hc, hn, hr, hi⟩ := T.radial_estimates A.a A.start A.lift (fun _ => rfl)
      A.pos A.ray.ray.z (fun _ => rfl) A.log
    exact P.motion D A.a A.onStar (Subtype.ext A.start.symm) P.slice (Z endTime)
      (fun z => (congrArg Prod.snd (rep endTime z)).trans (L.star_image z.val))
      _ hc hn hr hi c (fun j t ht => (n ⟨t, ht⟩ j).cylinder) long rfl
  · obtain ⟨-, -, conn, -⟩ := projective_curve_data (model L.coeffsAt).sft
      L.dimension (L.P.star.U.H.seat (L.P.star.U.H.loc (A.ray.lift 1)))
    obtain ⟨turn⟩ := A.turn ⟨i endTime, Z endTime, inc endTime, n endTime, pt,
      fun z => PathConnectedSpace.somePath pt z⟩
    exact P.layout D (Z endTime) c (fun j => (n endTime j).cylinder)
      (fun j => (n endTime j).negative) long rfl turn

set_option maxHeartbeats 400000 in
/-- On a window with simultaneous logarithmic readings, use the marked
sheets to place every positive slice without changing its projective image. -/
theorem PreparedExterior.ready_pinch (R : Ready P) :
    ∃ D : RayCut r L x, Nonempty (RayMotion r L D) ∧ Nonempty (PinchedLayout r L D M) := by
  have sub := P.product.sub.trans P.cuts.sub
  have reg (j) : Continuous fun w : ↥(sheetDomain P.V) => (R.read j).log w.val.1 :=
    (R.regular j).comp_continuous continuous_subtype_val.fst fun w => w.property.1
  have ok (t : P.V) := R.away (Set.inclusion sub t)
  have valid (w : ↥(sheetDomain P.V)) := R.valid _ w.property.1 _ w.property.2
  have sheets := marked_sheets (H := asAffine J) (V := P.V) (U := P.window.U)
    (p := (0 : ι → ℂ)) (g := 0) («I» := G) (J := Empty) (c := R.c)
    (A := fun j => (P.axes.chart j).chart 0)
    (u := fun _ => P.radius) (v := fun _ => P.radius) (N := fun _ => 0)
    (M := (model L.coeffsAt).sft) (fun _ : ι → ℂ => x)
    L.P (r.p.ψ ∘ W.a) b R.read L.generic continuous_const ok sub valid reg
  obtain ⟨loc, T, coord, embed⟩ := sheets
  obtain ⟨A⟩ := P.choose_ray loc T coord
  let data := fun t : posTime => embed (A.lift t) (L.P.star.U.H.loc (A.ray.lift t.val))
    (A.location t)
  let i := fun t => (data t).choose
  have spec := fun t => (data t).choose_spec
  let Z := fun t => (P.product.slice P.completion.embed.injective P.completion.base
    (T.point (A.lift t)) (i t) (spec t).1 (spec t).2.1).some
  exact P.swept_pinch R loc T A i Z (fun t => (spec t).2.2.1) (fun t => (spec t).2.2.2)

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
