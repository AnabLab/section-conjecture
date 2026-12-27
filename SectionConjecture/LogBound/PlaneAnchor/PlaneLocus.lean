import SectionConjecture.LogBound.PlaneAnchor.PlaneNodes

/-! # The branch locus over the field of projection

Both branches of every self-node and all points of attachment on the original
curve form a single finite invariant set. Invariance concerns the set, so it
does not require an equivariant order on the two lifts of a self-node.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes

open AlgebraicGeometry RowSelection

variable {K : Type} [Field K] {C : SchFT K} {P Q : C.ratPt} {n : ℕ}
  {J : JoiningSection C P Q n} [Fintype J.ι]
  {c d : (Fin n → J.ι) → K}
  (h : (J.L ^ n).Generates (J.planeTriple c d))

/-- Points on C that need to be split, before ordering the branches. -/
def locus (σ : K →+* ℂ) : Set (C.pt (Sp.pt σ)) :=
  {x | x.val.eval J.coord = 0 ∨ ∃ y : C.pt (Sp.pt σ),
    x ≠ y ∧ (planeMap h).pt x = (planeMap h).pt y}

section Action

variable [Algebra K ℂ]

private def conjPt {X : SchFT K} (τ : ℂ ≃ₐ[K] ℂ)
    (x : X.pt (Sp.pt (algebraMap K ℂ))) : X.pt (Sp.pt (algebraMap K ℂ)) :=
  ⟨x.val.map τ.toAlgHom.toRingHom, by
    rw [Scheme.pt.pt_map, x.property, Sp.pt_map]
    exact congrArg Sp.pt (RingHom.ext τ.commutes)⟩

theorem locus_stable (τ : ℂ ≃ₐ[K] ℂ) (x : C.pt (Sp.pt (algebraMap K ℂ)))
    (hx : x ∈ locus h (algebraMap K ℂ)) :
    ∃ y ∈ locus h (algebraMap K ℂ), y.val = x.val.map τ.toAlgHom.toRingHom := by
  refine ⟨conjPt τ x, ?_, rfl⟩
  rcases hx with hx | ⟨z, hne, he⟩
  · left
    rw [← J.mem_support_iff]
    change (x.val.map _).support ∈ J.I.support
    rw [Scheme.pt.support_map, J.mem_support_iff]
    exact hx
  · right
    refine ⟨conjPt τ z, fun e => hne ?_, ?_⟩
    · exact Subtype.ext (Scheme.pt.map_field_injective _ (congrArg Subtype.val e))
    · apply Subtype.ext
      change (planeMap h).hom.pt (x.val.map _) = (planeMap h).hom.pt (z.val.map _)
      rw [Scheme.pt.pt_map, Scheme.pt.pt_map]
      exact congrArg (fun u => Scheme.pt.map u τ.toAlgHom.toRingHom) (congrArg Subtype.val he)

end Action

variable {D : SchFT ℂ} {σ : K →+* ℂ} (a : SFT.Cart (Sp.map σ) D C)

local instance : Fintype (J.baseChange a).ι := inferInstanceAs (Fintype J.ι)

theorem mem_locus_iff (x : D.ratPt) :
    a.ratEquiv x ∈ locus h σ ↔ x.val.eval (J.baseChange a).coord = 0 ∨
      ∃ y : D.ratPt, x ≠ y ∧
        (planeMap (J.baseChange_plane_generates c d a h)).pt x =
          (planeMap (J.baseChange_plane_generates c d a h)).pt y := by
  have b := J.baseChange_planeMap c d a h
  simp only [locus, Set.mem_ofPred_eq, J.baseChange_coord_eval a]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨y, ne, eq⟩
    obtain ⟨y, rfl⟩ := a.ratEquiv.surjective y
    refine ⟨y, fun e => ne (congrArg a.ratEquiv e), ?_⟩
    apply (PSpace.relCart (Fin 3) (Sp.map σ)).ratEquiv.injective
    exact (b.rat_pt x).trans (eq.trans (b.rat_pt y).symm)
  · rintro ⟨y, ne, eq⟩
    refine ⟨a.ratEquiv y, fun e => ne (a.ratEquiv.injective e), ?_⟩
    rw [← b.rat_pt, ← b.rat_pt, eq]

theorem locus_finite [Smooth D.π] [IsProjective D.π] (hd : ∀ z, D.π.rdim z = 1)
    (T : Tests (J.baseChange a) (σ ∘ c) (σ ∘ d)) :
    (locus h σ).Finite := by
  let g := J.baseChange_plane_generates c d a h
  have hf := finite_collisions g T (Projection.collision_finite D hd)
  have hj := Set.finite_coe_iff.mp (finite_zero (J.baseChange a) hd)
  refine ((hj.union (hf.image Prod.fst)).image a.ratEquiv).subset ?_
  intro x hx
  obtain ⟨x, rfl⟩ := a.ratEquiv.surjective x
  refine ⟨x, ?_, rfl⟩
  rcases (mem_locus_iff h a x).mp hx with h₀ | ⟨y, ne, eq⟩
  · exact Or.inl h₀
  · exact Or.inr ⟨(x, y), ⟨ne, eq⟩, rfl⟩

/-- On the chosen complex fibre the invariant locus is precisely the preimage
of the labelled nodes on the curve component. -/
theorem mem_locus_iff_node (x : D.ratPt) :
    a.ratEquiv x ∈ locus h σ ↔
      ∃ e, (planeMap (J.baseChange_plane_generates c d a h)).pt x =
        node (J.baseChange_plane_generates c d a h) e := by
  let g := J.baseChange_plane_generates c d a h
  rw [mem_locus_iff h a]
  constructor
  · rintro (h₀ | ⟨y, ne, eq⟩)
    · exact ⟨.inl ⟨x, h₀⟩, rfl⟩
    · exact ⟨.inr ⟨(planeMap g).pt x, x, y, ne, rfl, eq.symm⟩, rfl⟩
  · rintro ⟨j | z, hx⟩
    · exact Or.inl ((on_line_iff g x).mp ⟨linePoint g j, (linePoint_spec g j).trans hx.symm⟩)
    · obtain ⟨ne, h₁, h₂⟩ := double_spec g z
      right
      by_cases eq : x = first g z
      · exact ⟨_, eq.symm ▸ ne, hx.trans h₂.symm⟩
      · exact ⟨_, eq, hx.trans h₁.symm⟩

section Split

variable [Algebra K ℂ] (b : SFT.Cart (Sp.map (algebraMap K ℂ)) D C)

local instance : Fintype (J.baseChange b).ι := inferInstanceAs (Fintype J.ι)

/-- A field splitting the branch locus also contains the two affine coordinates
of every labelled node, including the coordinate of each attachment on the line. -/
theorem coords_mem (E : IntermediateField K ℂ)
    (split : ∀ x ∈ locus h (algebraMap K ℂ),
      ∃ y : C.pt (Sp.pt (algebraMap K E)), y.val.map E.val.toRingHom = x.val)
    (e : Label (J.baseChange_plane_generates c d b h)) (i : Fin 2) :
    coords (J.baseChange_plane_generates c d b h) e i ∈ E := by
  let g := J.baseChange_plane_generates c d b h
  let x := curvePoint g e
  obtain ⟨y, hy⟩ := split (b.ratEquiv x)
    ((mem_locus_iff_node h b x).mpr ⟨e, curvePoint_spec g e⟩)
  have val (s : C.X.Raw) : (b.ratEquiv x).val.eval s ∈ E := by
    rw [← hy, Scheme.pt.eval_map]
    exact Subtype.property _
  have v (a' : (Fin n → J.ι) → K) :
      x.val.eval ((J.baseChange b).planeSection ((algebraMap K ℂ) ∘ a')) ∈ E := by
    have eq := val (J.planeSection a')
    rw [J.baseChange_planeSection_eval a' b] at eq
    rw [(J.baseChange b).planeSection_eval]
    exact eq
  have u : x.val.eval (J.baseChange b).coord ∈ E := by
    rw [J.baseChange_coord_eval b]
    apply val
  fin_cases i
  · exact E.div_mem (v d) (v c)
  · exact E.div_mem u (v c)

end Split

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes
