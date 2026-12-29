import SectionConjecture.LogBound.PlaneAnchor.CentralFamily
import SectionConjecture.LogBound.PlaneAnchor.PencilAdjoints
import SectionConjecture.LogBound.PlaneAnchor.RadialSweep
import OAI.NumberTheory.Transcendence.Geo.An.Proper

/-!
# Tubes around the central plane curve

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721, the full projective fibres
of the pencil eventually lie in any open set containing the central curve.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Matrix MvPolynomial PlaneEquation PlaneTest Filter
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open scoped Topology unitInterval

/-- The parameters at which the fibre leaves the open set form a closed set,
by properness of the projection from the embedded projective family. -/
private theorem tube_over_segment {T : Scheme.{0}} (Z : PSpace.Embedded T (Fin 3))
    (g : C(I, T.pt ℂ)) {O : Set ((PSpace (Fin 3)).pt ℂ)} (ho : IsOpen O)
    (h0 : ∀ x : Z.sft.pt (g 0), Z.incl x ∈ O) :
    ∀ᶠ t in 𝓝 (0 : I), ∀ x : Z.sft.pt (g t), Z.incl x ∈ O := by
  let K : Set (Z.X.pt ℂ) := Z.j.pt ⁻¹' Oᶜ
  have hK : IsClosed K := ho.isClosed_compl.preimage Z.j.continuous_pt
  have h : IsClosed (Z.π.pt '' K) := Z.π.isProperMap_pt.isClosedMap K hK
  have no : g 0 ∈ (Z.π.pt '' K)ᶜ := by
    rintro ⟨x, hx, hp⟩
    exact hx (h0 ⟨x, hp⟩)
  filter_upwards [g.continuous.continuousAt.eventually (h.isOpen_compl.eventually_mem no)]
    with t ht x
  by_contra hx
  exact ht ⟨x.val, hx, x.property⟩

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J)
    [DecidableEq S.o] [DecidableEq S.a] {B : Type} [Fintype B] [DecidableEq B]

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)

/-- The constant path at a labelled node can be taken on the central fibre
itself, with its prescribed homogeneous coordinates. -/
theorem node_image (e : Rows S B ≃ FrameLabels d) (s : J.Mark) (i : G) :
    ∃ x : r.I.Z.pt (J.seat (J.loc s)), PSpace.Rep ((r.face e).view s x)
      ![(r.face e).node s i 1, 1, (r.face e).node s i 0] := by
  let v := (J.eval s).comp r.p.ψ ∘ W.ν (.inl i)
  have hn := r.nodal (J.eval s)
  have hi : v 1 = 1 := hn.affine (.inl i)
  have hu : IsUnit (v 1) := hi.symm ▸ isUnit_one
  obtain ⟨z, hz⟩ := (PSpace.unimod_of_isUnit hu).exists_pt
  have mem : z ∈ (model W.a).image ((Sp.map r.p.ψ).pt (J.seat (J.loc s))) := by
    rw [point_iff W.a _ hz, eval₂_eq_eval_map, map_form,
      show J.seat (J.loc s) = Sp.pt (J.eval s) from rfl,
      Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt]
    exact (hn.node (.inl i)).1
  obtain ⟨x, hx⟩ := mem
  obtain ⟨w, hw⟩ := (W.m.hom.pt_bijective (s := (Sp.map r.p.ψ).pt (J.seat (J.loc s)))).2 x
  obtain ⟨y, hy⟩ := (r.z.pt_bijective (s := J.seat (J.loc s))).2 w
  refine ⟨y, ?_⟩
  have he : (r.face e).view s y = z := by
    change (model W.a).incl (W.m.hom.pt (r.z.pt y)) = z
    rw [hy, hw]
    exact hx
  have hv : ![(r.face e).node s i 1, 1, (r.face e).node s i 0] = v := by
    funext k
    fin_cases k
    · rfl
    · exact hi.symm
    · rfl
  rw [he, hv]
  exact hz

variable [Current] {ι : Type} [Finite ι] {y : ι → J.A} {b : Terms d → J.A}
    {q : SFT.Cart (Sp.map r.p.ψ) r.I.Z (model W.a).sft} (L : PencilFamily y b q)

/-- Every point of a sufficiently short positive fibre lies in the chosen
open neighbourhood of the central curve, including the points at infinity. -/
theorem fibre_tube (hq : q.hom = r.z.hom ≫ W.m.hom.hom)
    (e : Rows S B ≃ FrameLabels d) (s : J.Mark)
    (ray : MarkedRay L.P.star.U.H (L.P.sectionEdge L.D.ρ L.D.h0 L.D.s) (J.eval s))
    {O : Set ((PSpace (Fin 3)).pt ℂ)} (ho : IsOpen O)
    (hV : ∀ x, (r.face e).view s x ∈ O) :
    ∀ᶠ t in 𝓝[>] (0 : I), ∀ x : (model L.coeffsAt).sft.pt
      (L.P.star.U.H.seat (L.P.star.U.H.loc (ray.lift t))), (model L.coeffsAt).incl x ∈ O := by
  let c := pencil L.P (r.p.ψ ∘ W.a) b
  let γ := PlaneAnchor.Transport.raySegment (S := J) (y := J.loc s) ray
  have init : ∀ x : (model c).sft.pt (γ 0), (model c).incl x ∈ O := by
    have start : (Sp.map (L.P.sectionEdge L.D.ρ L.D.h0 L.D.s).base).pt
        (J.seat (J.loc s)) = γ 0 :=
      PlaneAnchor.Transport.raySegment_start (S := J) (y := J.loc s) ray
    rw [← start]
    intro w
    obtain ⟨x, rfl⟩ := (L.central.pt_bijective (s := J.seat (J.loc s))).2 w
    have eq : (r.face e).view s x = (model c).incl (L.central.pt x) := by
      have hj := L.joined
      rw [hq, Category.assoc] at hj
      have h := congrArg (fun f : r.I.Z.X ⟶ PSpace (Fin 3) => f.pt x.val) hj
      simp only [Scheme.pt.pt_comp] at h
      exact h
    rw [← eq]
    exact hV x
  have htube := tube_over_segment (model c) γ ho init
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds htube]
    with t ht h x
  have stop : (Sp.map (L.P.sectionEdge L.D.ρ L.D.h0 L.D.s).loc).pt
      (L.P.star.U.H.seat (L.P.star.U.H.loc (ray.lift t))) = γ t := by
    change _ = Sp.pt (ray.ray.point t)
    rw [ray.loc t ht]
    exact seat _ rfl
  rw [← stop] at h
  have hx := h (L.generic.pt x)
  change (model L.coeffsAt).j.pt x.val ∈ O
  rw [show (model L.coeffsAt).j = L.generic.hom ≫ (model c).j from L.plane,
    Scheme.pt.pt_comp]
  exact hx

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
