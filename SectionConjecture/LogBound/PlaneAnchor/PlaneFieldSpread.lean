import SectionConjecture.LogBound.PlaneAnchor.IncidenceFromPlane
import SectionConjecture.LogBound.PlaneAnchor.FieldConfiguration
import SectionConjecture.LogBound.PlaneAnchor.JoinedNodal
import SectionConjecture.LogBound.PlaneAnchor.ConnectedModel
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Rdim

/-!
# The plane configuration over the node field

Step I.2 of piece I of input 1 (`Prefix`, #2920; C2.1–C2.16 of the plan on #2721), field level.
Over the finite extension `E` of the function field `K` in which every node splits, the joined
plane curve of the pointed model is a `PlaneSpread E ε`, with `ε` the inclusion of `E` in `ℂ`:
* its plane image is the plane model of one homogeneous form, the equation of the curve times
  the equation `y` of the joining line, in the coordinates `![y, z, x]` of `PlaneEquation`;
* the nodes have the coordinates `![ordinate, 1, abscissa]` of `Nodes.coords_rep`;
* the form has degree at least three and is nodal (`PlaneEquation.NodalForm`): the labelled nodes
  are ordinary with neither tangent vertical, and they are its only singular points in the chart
  `z = 1` (`JoinedNodal.lean`);
* the curve is the base change of the model curve, compatibly with the two marked points and with
  the map into the abelian variety.

`PlaneSpread.descend` (`PlaneDescent`) then spreads it out to a chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence PlaneEquation

/-- A rational point and its base change, as sections. -/
theorem section_comm {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) (X : SchFT R)
    (y : X.ratPt) :
    (SFT.Cart.base (Sp.map f)).Comm (SFT.cart X (Sp.map f))
      ((X.baseChange (Sp.map f)).sectionEquiv
        ((SFT.cart X (Sp.map f)).ratEquiv.symm (X.ratMap (Sp.pt f) y)))
      (X.sectionEquiv y) := by
  unfold SFT.Cart.Comm
  rw [SFT.sectionEquiv_hom, SFT.sectionEquiv_hom, SFT.Cart.base_hom, ← Scheme.pt.hom_pt,
    ← SFT.Cart.ratEquiv_val, Equiv.apply_symm_apply, SFT.hom_ratMap, Sp.hom_pt]

/-- The plane coordinates do not see the change of base. -/
theorem relPt_ratEquiv {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {ι : Type}
    [Finite ι] (x : (PSpace.rel ι (Sp A)).ratPt) :
    PSpace.relPt ((PSpace.relCart ι (Sp.map f)).ratEquiv x) = PSpace.relPt x := by
  rw [← PSpace.relPt_relCart (Sp.map f) x, PSpace.relPt, PSpace.relPt, SFT.Cart.ratEquiv_val,
    SFT.Cart.pt_val]

/-- The complex point of a field `E ⊆ ℂ` over `K` lies over the complex point of `K`. -/
theorem seat_over {K : Type} [Field K] [Algebra K ℂ] (E : IntermediateField K ℂ) :
    (Sp.map (algebraMap K E)).pt (Sp.pt E.val.toRingHom) = Sp.pt (algebraMap K ℂ) := by
  rw [Sp.map_pt, Sp.toRingHom_pt]
  rfl

/-- **The configuration over the node field** (step I.2, field level). Let `X` over the field `K`
be the base change of `Y` over the subfield `E₀`, smooth, projective and connected over `ℂ`,
with two distinct rational points `p`, `q`. Then there are the pointed model `M`, a finite
extension `E` of `K` inside `ℂ`, and the joined plane configuration `S` of `M` over `E`, with:
* the curve of `S` the base change of `M.C`, compatibly with `M.P`, `M.Q` and with `M.f` (through
  the base change of `Y`);
* the plane image of `S` the plane model of a form `a₀` of degree `d`, the equation of the plane
  curve times the line equation `y`;
* the node `e` represented by `ν₀ e`, whose middle coordinate is `1`;
* `d ≥ 3`, and at `ε` the form is nodal with exactly the nodes `ν₀` (`NodalForm`), as piece II
  needs for the smoothing;
* the joining line is the line `y = 0` of the plane, read on its complex points, and the form has
  no monomial free of `y` (`a₀ t = 0` when `t 0 = 0`);
* at `ε` the projection is the plane map of `M` for its plane triple `(c, e)`, finite, with the
  row tests and the vertical condition: the field level of `PlaneSpread.Projection`.

Proof: `field_configuration` (#4873) gives `M`, the plane projection and the ordered lifts over `E`
(`NodeField.ordered_lifts`). The fibre tests are `PlaneNodes.over`, `PlaneNodes.off` and
`node_injective` read on `E`-points, and the coordinates come from `Nodes.coords_rep`. The plane
equation is the homogenization of the joined chart equation `X * H` of `JoinedPlane` (with
`X * G` on the reverse chart), and its complex points are those of `Nodes.onPlane_iff`. Its
nodes are those of `JoinedNodal.lean` (`joinedForm_ordinary`, `joinedForm_off`), and the degree
bound is `two_le_chartDegree`. Trperiod
1098–1102, trmark 95–107; C2.1–C2.16 of #2721. -/
theorem PlaneSpread.of_field {K : Type} [Field K] [CharZero K] [Algebra K ℂ]
    {E₀ : Type} [Field E₀] [Algebra E₀ K] (Y : SchFT E₀) (X : SchFT K)
    (bX : SFT.Cart (Sp.map (algebraMap E₀ K)) X Y) [Smooth X.π] [IsProjective X.π]
    (m : ℕ) (hm : ∀ x, X.π.rdim x = m) (hpos : 1 ≤ m) {p q : X.ratPt} (hne : p ≠ q)
    [PathConnectedSpace (X.pt (Sp.pt (algebraMap K ℂ)))] {n : ℕ} (hn : 7 ≤ n) :
    ∃ (M : PointedModel X p q n) (E : IntermediateField K ℂ) (_ : FiniteDimensional K E),
      letI : Algebra E₀ E := ((algebraMap K E).comp (algebraMap E₀ K)).toAlgebra
      ∃ (S : PlaneSpread E E.val.toRingHom)
        (cM : SFT.Cart (Sp.map (algebraMap K E)) S.C M.C)
        (cX : SFT.Cart (Sp.map (algebraMap K E)) (Y.baseChange (Sp.map (algebraMap E₀ E))) X)
        (j : S.C ⟶ Y.baseChange (Sp.map (algebraMap E₀ E)))
        (d : ℕ) (a₀ : Terms d → E) (m₀ : S.Z ≅ (model a₀).sft)
        (ν₀ : ((S.o ⊕ S.a) ⊕ Unit) ⊕ Unit → Fin 3 → E),
        cM.Comm cX j M.f ∧ cX.hom ≫ bX.hom = (Y.cart (Sp.map (algebraMap E₀ E))).hom ∧
        (SFT.Cart.base _).Comm cM S.P (M.C.sectionEquiv M.P) ∧
        (SFT.Cart.base _).Comm cM S.Q (M.C.sectionEquiv M.Q) ∧
        (∀ e w, PSpace.Rep ((model a₀).incl ((m₀.hom.an (Sp.pt E.val.toRingHom))
          (planeNode S.φ S.ℓ S.r S.b S.k S.Q S.P S.jQ S.jP e w)))
          (E.val.toRingHom ∘ ν₀ e)) ∧
        (∀ e, ν₀ e 1 = 1) ∧ 3 ≤ d ∧
        NodalForm (E.val.toRingHom ∘ a₀) (fun e => E.val.toRingHom ∘ ν₀ e) ∧
        (∀ t : Terms d, t.val 0 = 0 → a₀ t = 0) ∧
        (∃ eL : S.L.pt (Sp.pt E.val.toRingHom) ≃ JoiningSection.Nodes.Line, ∀ w,
          (model a₀).incl ((m₀.hom.an _) (S.ℓ.an _ w)) =
            PSpace.relPt (JoiningSection.Nodes.line (eL w))) ∧
        letI := Fintype.ofFinite M.sectionJ.ι
        let b := SFT.cart M.C (Sp.map (algebraMap K ℂ))
        letI : Fintype (M.sectionJ.baseChange b).ι := inferInstanceAs (Fintype M.sectionJ.ι)
        ∃ (c e : (Fin n → M.sectionJ.ι) → K)
          (hP : (M.sectionJ.L ^ n).Generates (M.sectionJ.planeTriple c e)),
          IsFinite (JoiningSection.planeMap hP).hom ∧
          RowSelection.Tests (M.sectionJ.baseChange b) (algebraMap K ℂ ∘ c) (algebraMap K ℂ ∘ e) ∧
          RowSelection.Vertical (M.sectionJ.baseChange b) (algebraMap K ℂ ∘ c)
            (algebraMap K ℂ ∘ e) ∧
          ∀ y : S.C.pt (Sp.pt E.val.toRingHom),
            (model a₀).incl ((m₀.hom.an _) (S.φ.an _ y)) =
              PSpace.relPt ((JoiningSection.planeMap
                (M.sectionJ.baseChange_plane_generates c e b hP)).pt
                (b.ratEquiv.symm (cM.ptEquiv' (seat_over E) y))) := by
  classical
  obtain ⟨M, hM⟩ := field_configuration X m hm hpos hne hn
  let _ := Fintype.ofFinite M.sectionJ.ι
  obtain ⟨c, d, hX, hP, E, fin, fX, fP, eqs, T, Vt, u, v, h1, h2, h3, h4⟩ := hM
  obtain ⟨m', H, G, hm', hc, hc', hk, hk'⟩ := eqs
  let b := SFT.cart M.C (Sp.map (algebraMap K ℂ))
  let _ : Fintype (M.sectionJ.baseChange b).ι := inferInstanceAs (Fintype M.sectionJ.ι)
  let g := M.sectionJ.baseChange_plane_generates c d b hP
  have hirr : IrreducibleSpace M.C.X := M.irreducible (algebraMap K ℂ)
  let CE := M.C.baseChange (Sp.map (algebraMap K E))
  let cE : SFT.Cart (Sp.map (algebraMap K E)) CE M.C := SFT.cart M.C _
  obtain ⟨φ, ℓ, hφ, hℓ⟩ :=
    JoiningSection.joinedForm_lift hX hP M.dim (by omega) hc hk hk' E cE
  -- the complex model of the curve and the labels of its nodes
  let D := M.C.baseChange (Sp.map (algebraMap K ℂ))
  have : Smooth D.π := b.smooth_π
  have : IsProjective D.π := IsProjective.of_isPullback b.pb inferInstance
  have hdD : ∀ z, D.π.rdim z = 1 := fun z => (b.rdim_π z).trans (M.dim _)
  have hPQ' : JoiningSection.pointOver b M.P ≠ JoiningSection.pointOver b M.Q :=
    fun e => M.ne (JoiningSection.pointOver_injective b e)
  obtain ⟨xP, xQ, hxP, hxQ, hPQ⟩ := JoiningSection.Nodes.distinct_marks g T hPQ'
  have hfin : Finite (JoiningSection.Nodes.Label g) := JoiningSection.Nodes.finite_label g T hdD
  let o := JoiningSection.Nodes.Double g
  let a := {x : JoiningSection.Nodes.Join (M.sectionJ.baseChange b) // x ≠ xP ∧ x ≠ xQ}
  have : Finite o := Finite.of_injective (fun z : o => (Sum.inr z : JoiningSection.Nodes.Label g))
    Sum.inr_injective
  have : Finite a := Finite.of_injective (fun x : a => (Sum.inl x.val : JoiningSection.Nodes.Label g))
    fun x y h => Subtype.ext (Sum.inl_injective h)
  let lab : ((o ⊕ a) ⊕ Unit) ⊕ Unit → JoiningSection.Nodes.Label g := fun
    | .inl (.inl (.inl z)) => .inr z
    | .inl (.inl (.inr x)) => .inl x.val
    | .inl (.inr _) => .inl xQ
    | .inr _ => .inl xP
  -- the branch points over `E`
  have hJoin : ∀ x, (∃ y, u true (.inl x) = .inl y) ∧ ∃ w, u false (.inl x) = .inr w := by
    intro x
    constructor
    · rcases hu : u true (.inl x) with y | w
      · exact ⟨y, rfl⟩
      · have e := h1 true (.inl x)
        rw [hu] at e
        exact (Sum.inr_ne_inl e).elim
    · rcases hu : u false (.inl x) with y | w
      · have e := h1 false (.inl x)
        rw [hu] at e
        exact (Sum.inl_ne_inr e).elim
      · exact ⟨w, rfl⟩
  have hDbl : ∀ i (z : o), ∃ y, u i (.inr z) = .inl y := by
    intro i z
    rcases hu : u i (.inr z) with y | w
    · exact ⟨y, rfl⟩
    · have e := h1 i (.inr z)
      rw [hu] at e
      cases i <;> exact (Sum.inr_ne_inl e).elim
  choose cpt hcpt using fun x => (hJoin x).1
  choose lpt hlpt using fun x => (hJoin x).2
  choose dpt hdpt using hDbl
  -- sections over `E`
  let CL := PSpace.rel (Fin 2) (Sp E)
  let cL : SFT.Cart (Sp.map (algebraMap K E)) CL (PSpace.rel (Fin 2) (Sp K)) :=
    PSpace.relCart (Fin 2) _
  let secC : M.C.pt (Sp.pt (algebraMap K E)) → (SFT.base (Sp E) ⟶ CE) :=
    fun x => CE.sectionEquiv (cE.ratEquiv.symm x)
  let secL : (PSpace.rel (Fin 2) (Sp K)).pt (Sp.pt (algebraMap K E)) → (SFT.base (Sp E) ⟶ CL) :=
    fun x => CL.sectionEquiv (cL.ratEquiv.symm x)
  let a₀ := algebraMap K E ∘ JoiningSection.joinedForm H (m' + 1)
  let R := PSpace.relLift (model a₀).sft (model a₀).j
  have : IsClosedImmersion R.hom := (model a₀).closed
  let ratE : (SFT.base (Sp E) ⟶ (model a₀).sft) →
      (PSpace.rel (Fin 3) (Sp K)).pt (Sp.pt (algebraMap K E)) := fun s =>
    (PSpace.relCart (Fin 3) (Sp.map (algebraMap K E))).ratEquiv
      ((PSpace.rel (Fin 3) (Sp E)).sectionEquiv.symm (s ≫ R))
  have ratE_inj : Function.Injective ratE := by
    intro s s' e
    have e' := (PSpace.relCart (Fin 3) (Sp.map (algebraMap K E))).ratEquiv.injective e
    have e'' := (PSpace.rel (Fin 3) (Sp E)).sectionEquiv.symm.injective e'
    exact SFT.Hom.ext ((cancel_mono R.hom).mp (congrArg SFT.Hom.hom e''))
  have ratE_C : ∀ x, ratE (secC x ≫ φ) = JoiningSection.Nodes.fieldImage hP E (.inl x) := by
    intro x
    change (PSpace.relCart (Fin 3) (Sp.map (algebraMap K E))).ratEquiv
      ((PSpace.rel (Fin 3) (Sp E)).sectionEquiv.symm (secC x ≫ φ ≫ R)) = _
    rw [hφ]
    change _ = (JoiningSection.planeMap hP).pt x
    rw [← SFT.sectionEquiv_pt, Equiv.symm_apply_apply,
      (M.sectionJ.baseChange_planeMap c d cE hP).rat_pt, Equiv.apply_symm_apply]
  have ratE_L : ∀ w, ratE (secL w ≫ ℓ) = JoiningSection.Nodes.fieldImage hP E (.inr w) := by
    intro w
    change (PSpace.relCart (Fin 3) (Sp.map (algebraMap K E))).ratEquiv
      ((PSpace.rel (Fin 3) (Sp E)).sectionEquiv.symm (secL w ≫ ℓ ≫ R)) = _
    rw [hℓ]
    change _ = (PSpace.relEmb (Sp K) (Fin.succEmb 2)).pt w
    rw [← SFT.sectionEquiv_pt, Equiv.symm_apply_apply,
      (PSpace.relCart_comm_relEmb (Sp.map (algebraMap K E)) (Fin.succEmb 2)).rat_pt,
      Equiv.apply_symm_apply]
  -- complex points at the inclusion `ε` of `E`
  let s₀ : (Sp E).pt ℂ := Sp.pt E.val.toRingHom
  have hs := seat_over E
  let eC : CE.pt s₀ ≃ D.ratPt := (cE.ptEquiv' hs).trans b.ratEquiv.symm
  let eL : CL.pt s₀ ≃ JoiningSection.Nodes.Line :=
    (cL.ptEquiv' hs).trans (PSpace.relCart (Fin 2) (Sp.map (algebraMap K ℂ))).ratEquiv.symm
  have hvalC : ∀ y, (b.pt (eC y)).val = (cE.pt y).val := fun y =>
    congrArg Subtype.val (b.ratEquiv.apply_symm_apply ((cE.pt y).cast hs))
  have hvalL : ∀ w, ((PSpace.relCart (Fin 2) (Sp.map (algebraMap K ℂ))).pt (eL w)).val =
      (cL.pt w).val := fun w =>
    congrArg Subtype.val ((PSpace.relCart (Fin 2) (Sp.map (algebraMap K ℂ))).ratEquiv.apply_symm_apply
      ((cL.pt w).cast hs))
  have hΦC : ∀ y : CE.pt s₀, (model a₀).incl (φ.pt y) =
      PSpace.relPt ((JoiningSection.planeMap g).pt (eC y)) := by
    intro y
    have e₁ : (model a₀).incl (φ.pt y) = PSpace.relPt (R.pt (φ.pt y)) :=
      (PSpace.relPt_relLift _ _).symm
    rw [e₁, ← SFT.pt_comp, hφ, ← PSpace.relPt_relCart (Sp.map (algebraMap K E)),
      (M.sectionJ.baseChange_planeMap c d cE hP).pt,
      ← PSpace.relPt_relCart (Sp.map (algebraMap K ℂ)), (M.sectionJ.baseChange_planeMap c d b hP).pt]
    change (PSpace.relSnd (Fin 3) (Sp K)).pt ((JoiningSection.planeMap hP).hom.pt (cE.pt y).val) =
      (PSpace.relSnd (Fin 3) (Sp K)).pt ((JoiningSection.planeMap hP).hom.pt (b.pt (eC y)).val)
    rw [hvalC]
  have hΦL : ∀ w : CL.pt s₀, (model a₀).incl (ℓ.pt w) =
      PSpace.relPt (JoiningSection.Nodes.line (eL w)) := by
    intro w
    have e₁ : (model a₀).incl (ℓ.pt w) = PSpace.relPt (R.pt (ℓ.pt w)) :=
      (PSpace.relPt_relLift _ _).symm
    rw [e₁, ← SFT.pt_comp, hℓ, ← PSpace.relPt_relCart (Sp.map (algebraMap K E)),
      (PSpace.relCart_comm_relEmb (Sp.map (algebraMap K E)) (Fin.succEmb 2)).pt]
    change _ = PSpace.relPt ((PSpace.relEmb (Sp ℂ) (Fin.succEmb 2)).pt (eL w))
    rw [← PSpace.relPt_relCart (Sp.map (algebraMap K ℂ)),
      (PSpace.relCart_comm_relEmb (Sp.map (algebraMap K ℂ)) (Fin.succEmb 2)).pt]
    change (PSpace.relSnd (Fin 3) (Sp K)).pt
        ((PSpace.relEmb (Sp K) (Fin.succEmb 2)).hom.pt (cL.pt w).val) =
      (PSpace.relSnd (Fin 3) (Sp K)).pt ((PSpace.relEmb (Sp K) (Fin.succEmb 2)).hom.pt
        ((PSpace.relCart (Fin 2) (Sp.map (algebraMap K ℂ))).pt (eL w)).val)
    rw [hvalL]
  let eCL : CE.pt s₀ ⊕ CL.pt s₀ ≃ D.ratPt ⊕ JoiningSection.Nodes.Line := Equiv.sumCongr eC eL
  have hΦ : ∀ y, (model a₀).incl (Sum.elim (φ.an s₀) (ℓ.an s₀) y) =
      PSpace.relPt (JoiningSection.Nodes.image g (eCL y)) := by
    rintro (y | w)
    · exact hΦC y
    · exact hΦL w
  -- every complex point of the model is on the image of the curve and the line
  have hZ : ∀ z : (model a₀).sft.pt s₀, ∃ y, (model a₀).incl z =
      PSpace.relPt (JoiningSection.Nodes.image g y) := by
    intro z
    obtain ⟨vv, hvv⟩ := PSpace.exists_rep ((model a₀).incl z)
    have h0 : MvPolynomial.eval₂ s₀.toRingHom vv
        (form (algebraMap K E ∘ JoiningSection.joinedForm H (m' + 1))) = 0 :=
      (point_iff a₀ s₀ hvv).mp ⟨z, rfl⟩
    have hσ : E.val.toRingHom.comp (algebraMap K E) = algebraMap K ℂ := RingHom.ext fun _ => rfl
    rw [Sp.toRingHom_pt, ← map_form, MvPolynomial.eval₂_map, hσ] at h0
    let pz : JoiningSection.Nodes.Plane :=
      PSpace.relPtLift (Sp.pt (RingHom.id ℂ)) ((model a₀).incl z)
    have hpz : PSpace.Rep (PSpace.relPt pz) vv := by rw [PSpace.relPt_lift]; exact hvv
    obtain ⟨y, hy⟩ :=
      (JoiningSection.joinedForm_eval_eq_zero_iff hX hP b M.dim (by omega) hc hk hk' pz hpz).mp h0
    exact ⟨y, by rw [hy, PSpace.relPt_lift]⟩
  -- the branches of the labels
  have hreadC : ∀ x (w : (SFT.base (Sp E)).pt s₀),
      JoiningSection.Nodes.readPoint b E (.inl x) = .inl (eC ((secC x).an s₀ w)) := by
    intro x w
    rw [SFT.basePt_unique w]
    show Sum.inl (b.ratEquiv.symm _) = Sum.inl (b.ratEquiv.symm _)
    congr 2
    apply Subtype.ext
    change x.val.map E.val.toRingHom = cE.hom.pt ((cE.ratEquiv.symm x).val.map E.val.toRingHom)
    rw [Scheme.pt.pt_map, ← SFT.Cart.ratEquiv_val, Equiv.apply_symm_apply]
  have hreadL : ∀ x (w : (SFT.base (Sp E)).pt s₀),
      JoiningSection.Nodes.readPoint b E (.inr x) = .inr (eL ((secL x).an s₀ w)) := by
    intro x w
    rw [SFT.basePt_unique w]
    show Sum.inr ((PSpace.relCart (Fin 2) (Sp.map (algebraMap K ℂ))).ratEquiv.symm _) =
      Sum.inr ((PSpace.relCart (Fin 2) (Sp.map (algebraMap K ℂ))).ratEquiv.symm _)
    congr 2
    apply Subtype.ext
    change x.val.map E.val.toRingHom = cL.hom.pt ((cL.ratEquiv.symm x).val.map E.val.toRingHom)
    rw [Scheme.pt.pt_map, ← SFT.Cart.ratEquiv_val, Equiv.apply_symm_apply]
  let rr : Bool → o → (SFT.base (Sp E) ⟶ CE) := fun i z => secC (dpt i z)
  let bb : a → (SFT.base (Sp E) ⟶ CE) := fun x => secC (cpt x.val)
  let kk : a → (SFT.base (Sp E) ⟶ CL) := fun x => secL (lpt x.val)
  have hbr : ∀ i e w, eCL (planeBranch rr bb kk (secC (cpt xQ)) (secC (cpt xP)) (secL (lpt xQ))
      (secL (lpt xP)) i e w) = JoiningSection.Nodes.branch g i (lab e) := by
    rintro i (((z | x) | ⟨⟩) | ⟨⟩) w
    · change Sum.inl (eC ((secC (dpt i z)).an s₀ w)) = _
      rw [← hreadC (dpt i z) w, ← hdpt, h1]
    · cases i
      · change Sum.inr (eL ((secL (lpt x.val)).an s₀ w)) = _
        rw [← hreadL (lpt x.val) w, ← hlpt, h1]
      · change Sum.inl (eC ((secC (cpt x.val)).an s₀ w)) = _
        rw [← hreadC (cpt x.val) w, ← hcpt, h1]
    · cases i
      · change Sum.inr (eL ((secL (lpt xQ)).an s₀ w)) = _
        rw [← hreadL (lpt xQ) w, ← hlpt, h1]
      · change Sum.inl (eC ((secC (cpt xQ)).an s₀ w)) = _
        rw [← hreadC (cpt xQ) w, ← hcpt, h1]
    · cases i
      · change Sum.inr (eL ((secL (lpt xP)).an s₀ w)) = _
        rw [← hreadL (lpt xP) w, ← hlpt, h1]
      · change Sum.inl (eC ((secC (cpt xP)).an s₀ w)) = _
        rw [← hreadC (cpt xP) w, ← hcpt, h1]
  have hne : xP ≠ xQ := fun h => hPQ (by rw [h])
  have hlab_inj : Function.Injective lab := by
    rintro (((z | x) | ⟨⟩) | ⟨⟩) (((z' | x') | ⟨⟩) | ⟨⟩) h <;>
      simp only [lab, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    all_goals first
      | rfl
      | (subst h; rfl)
      | exact congrArg (fun t => (Sum.inl (Sum.inl (Sum.inr t)) : ((o ⊕ a) ⊕ Unit) ⊕ Unit))
          (Subtype.ext h)
      | exact (x.2.2 h).elim
      | exact (x.2.1 h).elim
      | exact (x'.2.2 h.symm).elim
      | exact (x'.2.1 h.symm).elim
      | exact (hne h.symm).elim
      | exact (hne h).elim
  have hlab_surj : ∀ l, ∃ e, lab e = l := by
    rintro (x | z)
    · by_cases hxP' : x = xP
      · exact ⟨.inr (), by rw [hxP']⟩
      · by_cases hxQ' : x = xQ
        · exact ⟨.inl (.inr ()), by rw [hxQ']⟩
        · exact ⟨.inl (.inl (.inr ⟨x, hxP', hxQ'⟩)), rfl⟩
    · exact ⟨.inl (.inl (.inl z)), rfl⟩
  have hnode : ∀ e (w : (SFT.base (Sp E)).pt s₀), (model a₀).incl (planeNode (x := s₀) φ ℓ rr bb kk (secC (cpt xQ)) (secC (cpt xP))
      (secL (lpt xQ)) (secL (lpt xP)) e w) =
      PSpace.relPt (JoiningSection.Nodes.node g (lab e)) := by
    intro e w
    change (model a₀).incl (Sum.elim (φ.an s₀) (ℓ.an s₀) (planeBranch rr bb kk (secC (cpt xQ))
      (secC (cpt xP)) (secL (lpt xQ)) (secL (lpt xP)) true e w)) = _
    rw [hΦ, hbr, JoiningSection.Nodes.image_branch]
  -- the fibre tests at `ε`
  have hincl := (model a₀).injective_incl s₀
  have w₀ : (SFT.base (Sp E)).pt s₀ := SFT.basePt s₀
  have off₀ : ∀ z : (model a₀).sft.pt s₀,
      (∀ e (w : (SFT.base (Sp E)).pt s₀), z ≠ planeNode (x := s₀) φ ℓ rr bb kk (secC (cpt xQ))
        (secC (cpt xP)) (secL (lpt xQ)) (secL (lpt xP)) e w) →
      ∃! y : CE.pt s₀ ⊕ CL.pt s₀, Sum.elim (φ.an s₀) (ℓ.an s₀) y = z := by
    intro z hz
    obtain ⟨y₀, hy₀⟩ := hZ z
    have ho : JoiningSection.Nodes.image g y₀ ∉ Set.range (JoiningSection.Nodes.node g) := by
      rintro ⟨l, hl⟩
      obtain ⟨e, rfl⟩ := hlab_surj l
      apply hz e w₀
      apply hincl
      rw [hnode, hy₀, hl]
    obtain ⟨y, hy, huniq⟩ := JoiningSection.Nodes.off g _ ⟨y₀, rfl⟩ ho
    refine ⟨eCL.symm y, ?_, ?_⟩
    · apply hincl
      change (model a₀).incl (Sum.elim (φ.an s₀) (ℓ.an s₀) (eCL.symm y)) = _
      rw [hΦ, Equiv.apply_symm_apply, hy, hy₀]
    · intro y' hy'
      rw [Equiv.eq_symm_apply]
      apply huniq
      apply PSpace.relPt_injective
      rw [← hΦ, hy', hy₀]
  have over₀ : ∀ e (w : (SFT.base (Sp E)).pt s₀) (y : CE.pt s₀ ⊕ CL.pt s₀),
      Sum.elim (φ.an s₀) (ℓ.an s₀) y = planeNode (x := s₀) φ ℓ rr bb kk (secC (cpt xQ))
        (secC (cpt xP)) (secL (lpt xQ)) (secL (lpt xP)) e w →
      ∃! i : Bool, planeBranch rr bb kk (secC (cpt xQ)) (secC (cpt xP)) (secL (lpt xQ))
        (secL (lpt xP)) i e w = y := by
    intro e w y hy
    have hy' : JoiningSection.Nodes.image g (eCL y) = JoiningSection.Nodes.node g (lab e) := by
      apply PSpace.relPt_injective
      rw [← hΦ, hy, hnode]
    obtain ⟨i, hi, huniq⟩ := JoiningSection.Nodes.over g T (lab e) (eCL y) hy'
    refine ⟨i, eCL.injective ((hbr i e w).trans hi), fun j hj => huniq j ?_⟩
    show JoiningSection.Nodes.branch g j (lab e) = eCL y
    rw [← hbr j e w]
    exact congrArg eCL hj
  have node₀ : ∀ e e' (w : (SFT.base (Sp E)).pt s₀),
      planeNode (x := s₀) φ ℓ rr bb kk (secC (cpt xQ)) (secC (cpt xP)) (secL (lpt xQ))
        (secL (lpt xP)) e w =
      planeNode (x := s₀) φ ℓ rr bb kk (secC (cpt xQ)) (secC (cpt xP)) (secL (lpt xQ))
        (secL (lpt xP)) e' w → e = e' := by
    intro e e' w h
    apply hlab_inj
    apply JoiningSection.Nodes.node_injective g T
    apply PSpace.relPt_injective
    rw [← hnode e w, ← hnode e' w, h]
  -- the incidences over `E`
  have hr : ∀ z : o, rr true z ≫ φ = rr false z ≫ φ := by
    intro z
    apply ratE_inj
    change ratE (secC (dpt true z) ≫ φ) = ratE (secC (dpt false z) ≫ φ)
    rw [ratE_C, ratE_C, ← hdpt, ← hdpt, h2, h2]
  have hb : ∀ x : a, bb x ≫ φ = kk x ≫ ℓ := by
    intro x
    apply ratE_inj
    change ratE (secC (cpt x.val) ≫ φ) = ratE (secL (lpt x.val) ≫ ℓ)
    rw [ratE_C, ratE_L, ← hcpt, ← hlpt, h2, h2]
  have hjoin : ∀ x, secC (cpt x) ≫ φ = secL (lpt x) ≫ ℓ := by
    intro x
    apply ratE_inj
    rw [ratE_C, ratE_L, ← hcpt, ← hlpt, h2, h2]
  -- the spread
  have : Smooth CE.π := cE.smooth_π
  have : IsProjective CE.π := IsProjective.of_isPullback cE.pb inferInstance
  have : PathConnectedSpace (CE.pt s₀) := by
    have := (M.fibres (algebraMap K ℂ)).1 inferInstance
    exact (cE.ptHomeo hs).symm.pathConnectedSpace
  let _ : Fintype o := Fintype.ofFinite o
  let _ : Fintype a := Fintype.ofFinite a
  let S : PlaneSpread E E.val.toRingHom :=
    { C := CE, L := CL, Z := (model a₀).sft, φ := φ, ℓ := ℓ, o := o, a := a,
      r := rr, b := bb, k := kk, Q := secC (cpt xQ), P := secC (cpt xP),
      jQ := secL (lpt xQ), jP := secL (lpt xP),
      hr := hr, hb := hb, hQ := hjoin xQ, hP := hjoin xP, generic := E.val.toRingHom.injective,
      off₀ := off₀, over₀ := over₀, node₀ := node₀ }
  -- the marked points
  have hσ' : E.val.toRingHom.comp (algebraMap K E) = algebraMap K ℂ := RingHom.ext fun _ => rfl
  have hcpt_mark : ∀ (x : JoiningSection.Nodes.Join (M.sectionJ.baseChange b)) (y : M.C.ratPt),
      x.val = JoiningSection.pointOver b y → cpt x = M.C.ratMap (Sp.pt (algebraMap K E)) y := by
    intro x y hxy
    have e1 := h1 true (.inl x)
    rw [hcpt] at e1
    have e2 : JoiningSection.Nodes.readPoint b E (.inl (M.C.ratMap (Sp.pt (algebraMap K E)) y)) =
        JoiningSection.Nodes.readPoint b E (.inl (cpt x)) := by
      rw [e1]
      show Sum.inl (b.ratEquiv.symm _) = Sum.inl x.val
      rw [hxy]
      show Sum.inl (b.ratEquiv.symm _) =
        Sum.inl (b.ratEquiv.symm (M.C.ratMap (Sp.pt (algebraMap K ℂ)) y))
      congr 2
      apply Subtype.ext
      change (M.C.ratMap (Sp.pt (algebraMap K E)) y).val.map E.val.toRingHom =
        (M.C.ratMap (Sp.pt (algebraMap K ℂ)) y).val
      rw [SFT.val_ratMap, SFT.val_ratMap, Scheme.pt.map_map, Sp.toRingHom_pt, Sp.toRingHom_pt, hσ']
    exact (Sum.inl_injective (JoiningSection.Nodes.readPoint_injective (b := b) (E := E) e2)).symm
  have hcomm : ∀ y : M.C.ratPt, (SFT.Cart.base (Sp.map (algebraMap K E))).Comm cE
      (secC (M.C.ratMap (Sp.pt (algebraMap K E)) y)) (M.C.sectionEquiv y) := by
    intro y
    exact section_comm (algebraMap K E) M.C y
  -- the descent data of the curve
  let _ : Algebra E₀ E := ((algebraMap K E).comp (algebraMap E₀ K)).toAlgebra
  have eu : Sp.map (algebraMap K E) ≫ Sp.map (algebraMap E₀ K) = Sp.map (algebraMap E₀ E) := by
    rw [← Sp.map_comp]
    rfl
  let yE := SFT.cart Y (Sp.map (algebraMap E₀ E))
  let xE := SFT.cart X (Sp.map (algebraMap K E))
  let cX : SFT.Cart (Sp.map (algebraMap K E)) (Y.baseChange (Sp.map (algebraMap E₀ E))) X :=
    ((SFT.Cart.ofIso (yE.iso ((xE.comp bX).cast eu))).comp xE).cast (Category.id_comp _)
  -- homogeneous coordinates of the nodes over `E`
  have hvE : ∀ l, PSpace.relPt (JoiningSection.Nodes.node g l) =
      (PSpace.relPt (v l)).map E.val.toRingHom := by
    intro l
    have e1 := JoiningSection.Nodes.readPoint_image (b := b) (E := E) (h := hP) (u true l)
    rw [h1, JoiningSection.Nodes.image_branch, h2] at e1
    have e2 : PSpace.relPt (JoiningSection.Nodes.node g l) = PSpace.relPt
        ((PSpace.relCart (Fin 3) (Sp.map (algebraMap K ℂ))).ratEquiv
          (JoiningSection.Nodes.node g l)) :=
      (relPt_ratEquiv (algebraMap K ℂ) _).symm
    rw [e2, e1]
    exact Scheme.pt.pt_map ..
  choose wv hwv using fun l => PSpace.exists_rep (PSpace.relPt (v l))
  have hwv1 : ∀ l, wv l 1 ≠ 0 := by
    intro l h0
    have k1 : PSpace.Rep (PSpace.relPt (JoiningSection.Nodes.node g l))
        (E.val.toRingHom ∘ wv l) := by
      rw [hvE]
      exact (hwv l).map _
    obtain ⟨uu, huu⟩ := k1.exists_unit_smul (JoiningSection.Nodes.coords_rep g T Vt l)
    have := congrFun huu 1
    simp [h0] at this
  let ν₀ : ((o ⊕ a) ⊕ Unit) ⊕ Unit → Fin 3 → E := fun e i => (wv (lab e) 1)⁻¹ * wv (lab e) i
  have hrepν : ∀ e, PSpace.Rep (PSpace.relPt (JoiningSection.Nodes.node g (lab e)))
      (E.val.toRingHom ∘ ν₀ e) := by
    intro e
    rw [hvE]
    have hf : ν₀ e = (Units.mk0 (wv (lab e) 1) (hwv1 (lab e)))⁻¹ • wv (lab e) := by
      funext i
      simp [ν₀, Units.smul_def]
    rw [hf]
    exact ((hwv (lab e)).unit_smul _).map _
  -- the nodes of the form
  have hεa : E.val.toRingHom ∘ a₀ = algebraMap K ℂ ∘ JoiningSection.joinedForm H (m' + 1) := by
    funext t
    exact congrArg (fun f : K →+* ℂ => f (JoiningSection.joinedForm H (m' + 1) t)) hσ'
  have hsep := (JoiningSection.axis_separable hX b M.dim (by omega) Vt hc'.1 hk').1
  have hnodal : NodalForm (E.val.toRingHom ∘ a₀) (fun e => E.val.toRingHom ∘ ν₀ e) := by
    rw [hεa]
    refine ⟨JoiningSection.joinedForm_monic hc, JoiningSection.joinedForm_infinity hc hsep,
      fun e => ?_, fun e => JoiningSection.joinedForm_ordinary hX hP b M.dim (by omega) T Vt hc
        hc' hk hk' (lab e) (hrepν e), ?_⟩
    · show E.val.toRingHom (ν₀ e 1) = 1
      rw [show ν₀ e 1 = 1 from inv_mul_cancel₀ (hwv1 (lab e)), map_one]
    · intro x y h0 h1' h2'
      obtain ⟨l, hl⟩ := JoiningSection.joinedForm_off hX hP b M.dim (by omega) T Vt hc hc' hk hk'
        x y h0 h1' h2'
      obtain ⟨e, rfl⟩ := hlab_surj l
      refine ⟨e, ?_⟩
      show E.val.toRingHom ∘ ν₀ e = ![y, 1, x]
      obtain ⟨uu, huu⟩ := (hrepν e).exists_unit_smul hl
      have h1u : (uu : ℂ) = 1 := by
        have := congrFun huu 1
        simpa [ν₀, Units.smul_def, inv_mul_cancel₀ (hwv1 (lab e))] using this
      rw [← huu, show uu = 1 from Units.ext h1u, one_smul]
  have hdeg : 3 ≤ m' + 1 := by
    have := JoiningSection.two_le_chartDegree hX hP b M.dim hn M.ne T Vt hc hc' hk hk'
    omega
  refine ⟨M, E, fin, S, cE, cX, cE.liftMap cX M.f, m' + 1, a₀, Iso.refl _, ν₀,
    cE.comm_liftMap cX M.f, ?_, ?_, ?_, ?_, fun e => inv_mul_cancel₀ (hwv1 (lab e)), hdeg,
    hnodal, fun t ht => ?_, ⟨eL, fun w => ?_⟩, ?_⟩
  · change ((yE.iso ((xE.comp bX).cast eu)).hom.hom ≫ xE.hom) ≫ bX.hom = yE.hom
    rw [Category.assoc]
    exact SFT.Cart.iso_hom yE ((xE.comp bX).cast eu)
  · change (SFT.Cart.base _).Comm cE (secC (cpt xP)) _
    rw [hcpt_mark xP M.P hxP]
    exact hcomm M.P
  · change (SFT.Cart.base _).Comm cE (secC (cpt xQ)) _
    rw [hcpt_mark xQ M.Q hxQ]
    exact hcomm M.Q
  · intro e w
    change PSpace.Rep ((model a₀).incl ((SFT.Hom.an (𝟙 (model a₀).sft) s₀)
      (planeNode (x := s₀) φ ℓ rr bb kk (secC (cpt xQ)) (secC (cpt xP)) (secL (lpt xQ))
        (secL (lpt xP)) e w))) (E.val.toRingHom ∘ ν₀ e)
    rw [SFT.id_an, ContinuousMap.id_apply, hnode]
    exact hrepν e
  · show algebraMap K E (((Polynomial.X * H).coeff (t.val 0)).coeff (t.val 2)) = 0
    rw [ht, Polynomial.coeff_X_mul_zero, Polynomial.coeff_zero, map_zero]
  · change (model a₀).incl ((SFT.Hom.an (𝟙 (model a₀).sft) s₀) (ℓ.an s₀ w)) = _
    rw [SFT.id_an, ContinuousMap.id_apply]
    exact hΦL w
  · -- the projection is the plane map of the pointed model, read through `cE`
    refine ⟨c, d, hP, fP, T, Vt, fun y => ?_⟩
    change (model a₀).incl ((SFT.Hom.an (𝟙 (model a₀).sft) s₀) (φ.an s₀ y)) = _
    rw [SFT.id_an, ContinuousMap.id_apply]
    exact hΦC y

end SectionConjecture.LogBound.PlaneAnchor.Relative
