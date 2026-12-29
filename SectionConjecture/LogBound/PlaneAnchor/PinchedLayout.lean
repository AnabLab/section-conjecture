import SectionConjecture.LogBound.PlaneAnchor.NormalizedPaths
import SectionConjecture.LogBound.PlaneAnchor.ClockCrossing
import SectionConjecture.LogBound.PlaneAnchor.MarkedCut
import SectionConjecture.LogBound.PlaneAnchor.LabelledLegs
import SectionConjecture.LogBound.PlaneAnchor.ResetGraph
import SectionConjecture.LogBound.PlaneAnchor.ComponentReturn
import SectionConjecture.LogBound.PlaneAnchor.ExteriorBasis
import SectionConjecture.LogBound.PlaneAnchor.RaySize

/-!
# The labelled pinch used for the positive ray

For trperiod, Lemma `lem:gen`, C2.5 and C2.16. The basis on the normalization
comes first. Cut small enough to preserve those loops, and record the radial
coordinate on each half of the pinched crossing. This fixes both the smooth
paths through the punctures and the direction of the return through P.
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

local notation "pt" => J.seat x
local notation "X" => r.I.Z.pt (J.seat x)
local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "k" => SFT.Hom.an (r.I.c ≫ r.I.π) pt
local notation "j" => SFT.Hom.an (r.I.l ≫ r.I.π) pt

/-- A smooth component basis whose actual parametrized loops give returns.
The poles are excluded even before the radius is chosen. -/
structure RayBasis (B : Type) [DecidableEq B] (x : J.Pt) where
  M : ComponentBasis B (branchEnds r x ∪ atInfinity r x)
  projects : ∀ i {z : r.I.Z.pt (J.seat x)} (γ : Path z z),
    (∀ t, γ t = (r.I.c ≫ r.I.π).an (J.seat x) (M.q i t)) →
    Projects (B := B) r x (.inl i) γ

/-- Medium task for trperiod.tex 1145–1151, #2721 C2.16.
Use `Restriction.component_dimension`, then the construction
of `component_returns` with `carry_component` retaining the full forbidden
set of `exterior_basis`. The supplied size also covers the empty basis.
The consumer uses these projected loops in `RayLoops.detects_of_projection`. -/
theorem ray_basis [Cell.HBFinite] [BettiMarkingLaws] (x : J.Pt)
    (size : finrank ℚ ((single r.I.C).HB (J.seat x) ℚ 1) = Fintype.card B) :
    Nonempty (RayBasis r B x) := by
  obtain ⟨conn, dim⟩ := r.component_dimension x
  obtain ⟨ends, poles, -⟩ := branch_avoidance r x
  have : ConnectedSpace (r.I.C.pt (Sp.pt x.toRingHom)) :=
    inferInstanceAs (ConnectedSpace (r.I.C.pt (J.seat x)))
  obtain ⟨Y, _, c, hs, n, hn, A, paths⟩ :=
    component_fibre r.I.C x.toRingHom dim (ends.union poles)
  let e := Fintype.equivFinOfCardEq (size.symm.trans hn)
  obtain ⟨F, -, path, -⟩ := carry_component (T := branchEnds r x ∪ atInfinity r x)
    (c.ptHomeo hs) e (fun _ h => h) A
  refine ⟨F, ?_⟩
  intro i z γ hγ s he
  have ha (t : I) : F.q i t ∉ atInfinity r x := fun h => F.avoids i t (.inr h)
  subst x
  obtain ⟨g, smooth, hg⟩ := paths (e i)
  have h (t : I) : F.q i t = c.ptEquiv' hs (g t) := by
    rw [path, hg]
    rfl
  obtain ⟨u, hu⟩ := r.I.normalized_return s
    (fun z => (model W.a).incl ((W.m.hom.an _) (r.z.pt z))) c hs g smooth
    (fun t => by erw [← h t]; exact not_not.mp (ha t))
  have read (t : I) : u.atCurve t = F.q i t := (hu t).trans (h t).symm
  refine ⟨u, ?_⟩
  change u.atCurve 0 = u.atCurve 1 ∧ ∀ t, γ t = u.atZ t
  exact ⟨(read 0).trans ((F.q i).source.trans ((F.q i).target.symm.trans (read 1).symm)),
    fun t => (hγ t).trans (congrArg _ (read t).symm)⟩

variable [Fintype ι] [TopologicalSpace (Option ((S.o ⊕ S.a) ⊕ Unit))] (D : RayCut r L x)
    (M : RayBasis r B x)

local notation "Y" => SFT.pt (PSpace.Embedded.sft (model L.coeffsAt))
  (L.P.star.U.H.seat (L.P.star.U.H.loc (D.ray.lift 1)))

/-- The compact exterior and the two normalized pieces in the fibre at
the end of the ray. All three radial formulas use the same pinch. -/
structure PinchedLayout where
  e : (ι → ℂ) → J.A →+* ℂ
  p : ι → ℂ
  axes : FamilyAxes r x e p b
  A : AxisDomains axes
  u : ℝ
  paths : A.NormalizedPaths M.M u
  O : Type
  [top : TopologicalSpace O]
  [compact : CompactSpace O]
  old : C(O, X)
  near : C(O, Y)
  cone : C(Option G × I × Circle, X)
  neck : C(Option G × I × Circle, Y)
  labels : CutLabels r x
  node : C(Option G, X)
  index : ∀ i, node i = r.I.i.an pt (labels.nodes i)
  collars : CollarInputs old near cone neck node waistTime
  pinch : Pinch old near cone neck node waistTime
  same : pinch.f = D.f
  turn : Turn (model L.coeffsAt).sft.π.pt
    (fun t => L.P.star.U.H.seat (L.P.star.U.H.loc (D.path t)))
    (fun y : Y => y.val) near neck
  curve : C(↥((A.curveDisks u)ᶜ), O)
  line : C(↥((A.lineDisks u)ᶜ), O)
  curve_eq : ∀ z, old (curve z) = k z.val
  line_eq : ∀ z, old (line z) = j z.val
  rim : ∀ i (z : Circle) (a : ↥((A.lineDisks u)ᶜ)),
    a.val = (A.k (A.line i)).map (u * (z : ℂ)) →
      near (line a) = neck (i.map Subtype.val, 0, z)
  lo : Path ((0 : I), (1 : Circle)) (waistTime, 1)
  hi : Path (waistTime, (1 : Circle)) ((1 : I), 1)
  crossing_eq : (lo.trans hi).Homotopic (crossing (.const I 1))
  high : ∀ i t, cone (i, hi t) =
    k ((A.c (A.curve (.inl i))).map (u * (Clock.param (t : ℝ) : ℂ)))
  lowSelf : ∀ i : {i // pencilSigns S i ≠ 1}, ∀ t, cone (some i.val, lo t) =
    k ((A.c (A.curve (.inr i))).map (u * (Clock.param (1 - (t : ℝ)) : ℂ)))
  lowLine : ∀ i : Option {i // pencilSigns S i = 1}, ∀ t,
    cone (i.map Subtype.val, lo t) =
      j ((A.k (A.line i)).map (u * (Clock.param (1 - (t : ℝ)) : ℂ)))

attribute [instance] PinchedLayout.top PinchedLayout.compact

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
