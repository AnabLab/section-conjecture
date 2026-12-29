import SectionConjecture.LogBound.PlaneAnchor.PreparedExterior
import SectionConjecture.LogBound.PlaneAnchor.PositiveRay
import SectionConjecture.LogBound.PlaneAnchor.PositiveSheet
import SectionConjecture.LogBound.PlaneAnchor.PrescribedTurn

/-!
# One positive ray and its prescribed turn on the prepared exterior

For trperiod, Lemma `lem:gen`, C2.5 and C2.16 of #2721. Choose the marked
ray, the closed radial segment and its punctured lift together. At the
terminal mark the positive turn applies to every placement of that fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source.PreparedExterior

open AlgebraicGeometry Filter MvPolynomial Topology PlaneEquation Smoothing.Necks
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)
open SectionConjecture.LogBound.PlaneAnchor.Transport (sheetDomain positive_sheet)
open scoped unitInterval

/-- Keep the base and logarithm of the sheet definitionally equal to the
chosen functions, so that the same placed cylinders work on every cut. -/
abbrev liftedRay {A C : Type} [TopologicalSpace A] [TopologicalSpace C]
    {V : Set (A × C × ℂ)} (a : C(I, ↥V)) (z : I → ℂ)
    (hz : ContinuousOn z (Set.Ioi 0))
    (ht : ∀ t : I, 0 < t → Puiseux.q (z t) = (a t).val.2.2) :
    C(↥(Set.Ioi (0 : I)), ↥(sheetDomain V)) :=
  ⟨fun t => ⟨((a t.val).val, z t.val), (a t.val).property, ht t.val t.property⟩,
    ((a.continuous.comp continuous_subtype_val).subtype_val.prodMk hz.domRestrict).subtype_mk _⟩

variable [Current] {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} {r : W.Restriction J}
    {ι : Type} [Fintype ι] {y : ι → J.A} {b : Terms d → J.A}
    {q : SFT.Cart (Sp.map r.p.ψ) r.I.Z (model W.a).sft} {L : PencilFamily y b q}
    {B : Type} [DecidableEq B] {x : J.Pt} {M : RayBasis r B x}
    [TopologicalSpace (Option ((S.o ⊕ S.a) ⊕ Unit))]
    [DiscreteTopology (Option ((S.o ⊕ S.a) ⊕ Unit))]

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "par" => ((ι → ℂ) × (Terms d → ℂ) × ℂ)
local notation "e₀" => (fun _ : ι → ℂ => x.toRingHom)
local notation "F" => analyticPencil e₀ (r.p.ψ ∘ W.a) b
local notation "fam" => localForm e₀ (r.p.ψ ∘ W.a) b
local notation "centre" => ((0 : ι → ℂ), (0 : Terms d → ℂ), (0 : ℂ))
local notation "axis₀" => splice (0 : Terms d → ℂ)
private abbrev positiveTime := ↥(Set.Ioi (0 : I))
private abbrev rayEnd : positiveTime := ⟨1, (zero_lt_one : (0 : I) < 1)⟩

variable (P : PreparedExterior r L M)
    {κ : Type} {N : κ → ((ι → ℂ) × (Terms d → ℂ) × ℂ) × ℂ × ℂ → ℂ}
    {c : Option ((S.o ⊕ S.a) ⊕ Unit) → ℂ}
    {R : ∀ i : Option ((S.o ⊕ S.a) ⊕ Unit), Node.Reading ((P.axes.chart i).chart 0) 0 0 N P.radius P.radius (c i)}
    (loc : C(↥(sheetDomain P.V), L.P.star.U.H.Pt))
    (T : Node.Chart.Cuts.Product.Sheets
      (analyticPencil (fun _ : ι → ℂ => x.toRingHom) (r.p.ψ ∘ W.a) b) R
      (fun t : total P.window.U
        (localForm (fun _ : ι → ℂ => x.toRingHom) (r.p.ψ ∘ W.a) b) => t.val.1)
      P.V (model L.coeffsAt).sft loc)

/-- The data of the marked ray up to the choice of a terminal pinch. -/
structure RayData where
  ray : MarkedRay L.P.star.U.H (L.P.sectionEdge L.D.ρ L.D.h0 L.D.s) x.toRingHom
  width : ℝ
  pos : 0 < width
  coord : ∀ i : I, (ray.ray.point i).comp L.P.p.toRingHom =
    eval₂Hom x.toRingHom (axis₀ ((i : ℂ) * width))
  log : ∀ i : I, 0 < i → ray.ray.z i =
    (Real.log ((i : ℝ) * width) : ℂ) / (2 * Real.pi * Complex.I)
  logs : ContinuousOn ray.ray.z (Set.Ioi 0)
  star : ∀ i : I, 0 < i → L.P.coords (L.P.star.U.H.loc (ray.lift i)) =
    eval₂Hom x.toRingHom (axis₀ (Puiseux.q (ray.ray.z i)))
  circles : ∀ i : I, 0 < i → ∀ j : I,
    eval₂ x.toRingHom (axis₀ (Puiseux.q (ray.ray.z i + (j : ℂ)))) L.F ≠ 0
  last : L.P.star.U.H.Mark
  path : Path (ray.lift 1) last
  closes : L.P.star.U.H.loc (ray.lift 1) = L.P.star.U.H.loc last
  winds : ∀ j, L.P.coords (L.P.star.U.H.loc (path j)) =
    eval₂Hom x.toRingHom (axis₀ (Puiseux.q (ray.ray.z 1 + (j : ℂ))))
  a : C(I, ↥P.V)
  axis : ∀ i : I, (a i).val = (0, 0, (i : ℂ) * width)
  time : ∀ i : I, 0 < i → Puiseux.q (ray.ray.z i) = (a i).val.2.2
  location : ∀ t : positiveTime, L.P.star.U.H.loc (ray.lift t.val) =
    loc (liftedRay a ray.ray.z logs time t)
  turn : ∀ Q : T.Placement P.product (liftedRay a ray.ray.z logs time rayEnd) (ray.lift 1),
    Nonempty (Turn (model L.coeffsAt).sft.π.pt
      (fun t => L.P.star.U.H.seat (L.P.star.U.H.loc (path t)))
      (fun y => y.val) Q.slice.old Q.neck)

section

variable {P loc T} (D : RayData P loc T)

/-- The logarithmic lift on every positive cut. -/
abbrev RayData.lift : C(positiveTime, ↥(sheetDomain P.V)) :=
  liftedRay D.a D.ray.ray.z D.logs D.time

/-- The closed parameter segment starts at the central fibre. -/
theorem RayData.start : (D.a 0).val = centre := by
  rw [D.axis]
  simp

/-- The smooth slices have the required linear parameter. -/
theorem RayData.along (t : positiveTime) :
    (D.lift t).val.1 = (0, 0, (t.val : ℂ) * D.width) :=
  D.axis t.val

/-- The time of the closed path agrees with the marked logarithm. -/
theorem RayData.onStar (t : I) (ht : 0 < t) :
    (D.a t).val = (0, 0, Puiseux.q (D.ray.ray.z t)) := by
  rw [D.time t ht, D.axis]

end

set_option maxHeartbeats 400000 in
/-- One width works for the straight marked ray, the whole closed segment
and the prescribed positive turn in the same exterior product. -/
theorem choose_ray
    (coord : ∀ w, L.P.coords (loc w) =
      eval₂Hom x.toRingHom (splice w.val.1.2.1 w.val.1.2.2)) :
    Nonempty (RayData P loc T) := by
  have hv : P.V ∈ 𝓝 centre := P.isOpen.mem_nhds P.contains
  have turn := T.prescribed_turn P.product P.completion.base hv
  have inside := Node.eventually_whole_turn (D := fun u => u ∈ P.V) hv
  have tend : Tendsto (fun w : ℝ => ((0 : ι → ℂ), (0 : Terms d → ℂ), (w : ℂ)))
      (𝓝[>] 0) (𝓝 centre) := by
    have h : Continuous (fun w : ℝ => ((0 : ι → ℂ), (0 : Terms d → ℂ), (w : ℂ))) := by
      fun_prop
    simpa only [Complex.ofReal_zero] using
      (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have pos : ∀ᶠ w : ℝ in 𝓝[>] 0, 0 < w := self_mem_nhdsWithin
  obtain ⟨w, hw, rayChoice, segment, sweep, ringIn⟩ :=
    (pos.and ((L.D.positive_ray x).and ((positive_sheet hv).and
      (tend.eventually (turn.and inside))))).exists
  obtain ⟨d₁, hcoord, hlog, hlogs, hstar, circles, last, path, closes, winds⟩ := rayChoice
  obtain ⟨a, axis, sheet⟩ := segment
  obtain ⟨l, hl⟩ := sheet d₁.ray.z hlogs hlog
  have time (t : I) (ht : 0 < t) : Puiseux.q (d₁.ray.z t) = (a t).val.2.2 := by
    have h := (l ⟨t, ht⟩).property.2
    rw [hl] at h
    exact h
  have atOne : (a 1).val = (0, 0, (w : ℂ)) := by
    rw [axis]
    simp
  have hq : Puiseux.q (d₁.ray.z 1) = w := by
    rw [time 1 zero_lt_one, atOne]
  refine ⟨⟨d₁, w, hw, hcoord, hlog, hlogs, hstar, circles, last, path, closes, winds,
    a, axis, time, ?_, ?_⟩⟩
  · intro t
    apply L.P.coords_inj
    rw [hstar t.val t.property, coord]
    change _ = eval₂Hom x.toRingHom (splice (a t.val).val.2.1 (a t.val).val.2.2)
    rw [time t.val t.property, axis]
  · refine sweep (liftedRay a d₁.ray.z hlogs time rayEnd) atOne path ?_
    intro t
    let u : ↥(sheetDomain P.V) :=
      ⟨((0, 0, Node.turnParameter (w : ℂ) t), d₁.ray.z 1 + (t : ℂ)),
        ringIn t, Node.q_turn hq t⟩
    refine ⟨u, rfl, L.P.coords_inj ?_⟩
    rw [coord, winds]
    exact congrArg (fun z : ℂ => eval₂Hom x.toRingHom (axis₀ z)) (Node.q_turn hq t).symm

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source.PreparedExterior
