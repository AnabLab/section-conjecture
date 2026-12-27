import SectionConjecture.LogBound.PlaneAnchor.PlaneLocus

/-! # Ordered lifts in one splitting field

A field splitting the finite invariant locus on the original curve suffices for
both branches of each labelled node. For the joining line use the equation of
its closed immersion over the ground field, so no further extension is needed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes

open AlgebraicGeometry RowSelection

variable {K : Type} [Field K] [Algebra K ℂ] {C : SchFT K} {P Q : C.ratPt} {n : ℕ}
  {J : JoiningSection C P Q n} [Fintype J.ι]
  {c d : (Fin n → J.ι) → K}
  (h : (J.L ^ n).Generates (J.planeTriple c d))
  {D : SchFT ℂ} (b : SFT.Cart (Sp.map (algebraMap K ℂ)) D C)
  (E : IntermediateField K ℂ)

local instance nodeFieldFintype : Fintype (J.baseChange b).ι :=
  inferInstanceAs (Fintype J.ι)

private def extendPt {X : SchFT K} (x : X.pt (Sp.pt (algebraMap K E))) :
    X.pt (Sp.pt (algebraMap K ℂ)) :=
  ⟨x.val.map E.val.toRingHom, by rw [Scheme.pt.pt_map, x.property, Sp.pt_map]; rfl⟩

private theorem extendPt_inj {X : SchFT K} :
    Function.Injective (extendPt (X := X) E) :=
  fun _ _ he => Subtype.ext (Scheme.pt.map_field_injective _ (congrArg Subtype.val he))

/-- Points of the disjoint union, defined over the splitting field. -/
abbrev SourcePoint (X : SchFT K) :=
  X.pt (Sp.pt (algebraMap K E)) ⊕ (PSpace.rel (Fin 2) (Sp K)).pt (Sp.pt (algebraMap K E))

/-- Read the two components on the complex fibre without changing the order. -/
def readPoint : SourcePoint E C → D.ratPt ⊕ Line :=
  Sum.map (b.ratEquiv.symm ∘ extendPt E)
    ((PSpace.relCart (Fin 2) (Sp.map (algebraMap K ℂ))).ratEquiv.symm ∘ extendPt E)

theorem readPoint_injective : Function.Injective (readPoint b E) :=
  Sum.map_injective.mpr ⟨b.ratEquiv.symm.injective.comp (extendPt_inj E),
    (PSpace.relCart (Fin 2) (Sp.map (algebraMap K ℂ))).ratEquiv.symm.injective.comp
      (extendPt_inj E)⟩

/-- The original plane map and the line inclusion on points over the same field. -/
def fieldImage : SourcePoint E C → (PSpace.rel (Fin 3) (Sp K)).pt (Sp.pt (algebraMap K E)) :=
  Sum.elim (planeMap h).pt (PSpace.relEmb (Sp K) (Fin.succEmb 2)).pt

local notation "g" => J.baseChange_plane_generates c d b h

theorem readPoint_image (x : SourcePoint E C) :
    (PSpace.relCart (Fin 3) (Sp.map (algebraMap K ℂ))).ratEquiv (image g (readPoint b E x)) =
      extendPt E (fieldImage h E x) := by
  cases x with
  | inl x =>
    change (PSpace.relCart (Fin 3) (Sp.map (algebraMap K ℂ))).ratEquiv
      ((planeMap g).pt (b.ratEquiv.symm (extendPt E x))) = _
    rw [(J.baseChange_planeMap c d b h).rat_pt, Equiv.apply_symm_apply]
    exact Subtype.ext (Scheme.pt.pt_map ..)
  | inr x =>
    let a := PSpace.relCart (Fin 2) (Sp.map (algebraMap K ℂ))
    change (PSpace.relCart (Fin 3) (Sp.map (algebraMap K ℂ))).ratEquiv
      ((PSpace.relEmb (Sp ℂ) (Fin.succEmb 2)).pt (a.ratEquiv.symm (extendPt E x))) = _
    rw [(PSpace.relCart_comm_relEmb (Sp.map (algebraMap K ℂ)) (Fin.succEmb 2)).rat_pt]
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext (Scheme.pt.pt_map ..)

variable (split : ∀ x ∈ locus h (algebraMap K ℂ),
  ∃ y : C.pt (Sp.pt (algebraMap K E)), y.val.map E.val.toRingHom = x.val)

include split in
theorem lift_of_image (e : Label g) (y : D.ratPt ⊕ Line) (hy : image g y = node g e) :
    ∃ x, readPoint b E x = y := by
  have lift (z : D.ratPt) (hz : (planeMap g).pt z = node g e) :
      ∃ x : C.pt (Sp.pt (algebraMap K E)), extendPt E x = b.ratEquiv z := by
    obtain ⟨x, hx⟩ := split _ ((mem_locus_iff_node h b z).mpr ⟨e, hz⟩)
    exact ⟨x, Subtype.ext hx⟩
  cases y with
  | inl z =>
    obtain ⟨x, hx⟩ := lift z hy
    exact ⟨.inl x, congrArg Sum.inl (b.ratEquiv.symm_apply_eq.mpr hx)⟩
  | inr l =>
    let z := curvePoint g e
    obtain ⟨x, hx⟩ := lift z (curvePoint_spec g e)
    have hread : readPoint b E (.inl x) = .inl z :=
      congrArg Sum.inl (b.ratEquiv.symm_apply_eq.mpr hx)
    have zero : x.val.eval J.coord = 0 := by
      have hz := (on_line_iff g z).mp ⟨l, hy.trans (curvePoint_spec g e).symm⟩
      rw [J.baseChange_coord_eval b, ← hx] at hz
      change (x.val.map E.val.toRingHom).eval J.coord = 0 at hz
      rw [Scheme.pt.eval_map] at hz
      exact (map_eq_zero_iff _ E.val.injective).mp hz
    have onLine : (planeMap h).pt x ∈ Set.range (PSpace.relEmb (Sp K) (Fin.succEmb 2)).pt := by
      rw [PSpace.relEmb_pt_range (Fin.succEmb 2) (planeMap_rep h x)]
      simp [Fin.coe_succEmb, Fin.range_succ, zero]
    obtain ⟨t, ht⟩ := onLine
    refine ⟨.inr t, congrArg Sum.inr (line_injective ?_)⟩
    change image g (readPoint b E (.inr t)) = image g (.inr l)
    rw [hy, ← curvePoint_spec g e]
    change _ = image g (.inl z)
    rw [← hread]
    apply (PSpace.relCart (Fin 3) (Sp.map (algebraMap K ℂ))).ratEquiv.injective
    rw [readPoint_image h b E, readPoint_image h b E]
    exact congrArg (extendPt E) ht

include split in
/-- Both ordered lifts and their common image over the splitting field. The last
condition tests the entire fibre on field-valued points. -/
theorem ordered_lifts (T : Tests (J.baseChange b) (algebraMap K ℂ ∘ c) (algebraMap K ℂ ∘ d)) :
    ∃ (u : Bool → Label g → SourcePoint E C)
      (v : Label g → (PSpace.rel (Fin 3) (Sp K)).pt (Sp.pt (algebraMap K E))),
      (∀ i e, readPoint b E (u i e) = branch g i e) ∧
      (∀ i e, fieldImage h E (u i e) = v e) ∧
      Function.Injective v ∧
      ∀ e y, fieldImage h E y = v e → ∃! i, u i e = y := by
  choose u hu using fun i e =>
    lift_of_image h b E split e (branch g i e) (image_branch g i e)
  let v := fun e => fieldImage h E (u false e)
  have hv (i : Bool) (e : Label g) : extendPt E (fieldImage h E (u i e)) =
      (PSpace.relCart (Fin 3) (Sp.map (algebraMap K ℂ))).ratEquiv (node g e) := by
    rw [← readPoint_image h b E, hu, image_branch]
  refine ⟨u, v, hu, fun i e => extendPt_inj E ((hv i e).trans (hv false e).symm), ?_, ?_⟩
  · intro e e' he
    apply node_injective g T
    apply (PSpace.relCart (Fin 3) (Sp.map (algebraMap K ℂ))).ratEquiv.injective
    rw [← hv false, ← hv false]
    exact congrArg (extendPt E) he
  · intro e y hy
    have he : image g (readPoint b E y) = node g e := by
      apply (PSpace.relCart (Fin 3) (Sp.map (algebraMap K ℂ))).ratEquiv.injective
      rw [readPoint_image h b E, hy]
      exact hv false e
    obtain ⟨i, hi, huniq⟩ := over g T e _ he
    exact ⟨i, readPoint_injective b E ((hu i e).trans hi),
      fun j hj => huniq j ((hu j e).symm.trans (congrArg (readPoint b E) hj))⟩

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes
