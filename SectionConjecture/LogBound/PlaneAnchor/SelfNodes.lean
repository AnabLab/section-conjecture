import SectionConjecture.LogBound.PlaneAnchor.CentralSource
import SectionConjecture.LogBound.PlaneAnchor.NodeOrdinate

/-!
# The self-nodes of the central plane curve

Input to the node count of `pencil_lattice` (#5396). At the generic mark, the curve of a plane
spread is mapped to the plane by the plane map of one joining section over `ℂ`
(`Source.projection`). The two branches of a self-node are distinct points of the curve with the
same image (`PlaneSpread.over₀`, `PlaneSpread.hr`). So every self-node is a double value of that
plane map (`JoiningSection.Nodes.Double`).

The node with label `i` has the homogeneous coordinates `W.ν i = ![y, z, x]` with `z = 1`, and
the joining line is `y = 0`. The known facts about double values then give:

* `self_ordinate`: no self-node is on the joining line;
* `self_abscissa`: distinct self-nodes have distinct abscissae.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory PlaneEquation
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

section Branches

variable {R : Type} [CommRing R] {x : R →+* ℂ} (S : PlaneSpread R x) (e : S.o)
  (w : (SFT.base (Sp R)).pt (Sp.pt x))

/-- The two branches of a self-node have the same image in the plane. -/
private theorem branch_image :
    S.φ.an (Sp.pt x) ((S.r true e).an (Sp.pt x) w) =
      S.φ.an (Sp.pt x) ((S.r false e).an (Sp.pt x) w) :=
  DFunLike.congr_fun (SFT.an_comm (Sp.pt x) (S.hr e)) w

/-- The two branches of a self-node are distinct points of the curve, because the fibre test
over the node determines the branch of a point. -/
private theorem branch_ne :
    (S.r true e).an (Sp.pt x) w ≠ (S.r false e).an (Sp.pt x) w := by
  intro h
  obtain ⟨b, -, hb⟩ :=
    S.over₀ (.inl (.inl (.inl e))) w (.inl ((S.r true e).an (Sp.pt x) w)) rfl
  have h₁ : true = b := hb true rfl
  have h₂ : false = b := hb false (congrArg Sum.inl h.symm)
  exact Bool.false_ne_true (h₂.trans h₁.symm)

/-- The node with a self-node label is the image of its true branch. -/
private theorem self_node :
    planeNode S.φ S.ℓ S.r S.b S.k S.Q S.P S.jQ S.jP (.inl (.inl (.inl e))) w =
      S.φ.an (Sp.pt x) ((S.r true e).an (Sp.pt x) w) :=
  rfl

end Branches

/-- A double value of the plane map of a joining section, with a coordinate vector whose middle
entry is `1`: the ordinate is not zero and the abscissa is the one of `Nodes.coords`. -/
private theorem double_coords {C : SchFT ℂ} {P Q : C.ratPt} {n : ℕ} {J : JoiningSection C P Q n}
    [Fintype J.ι] {c u : (Fin n → J.ι) → ℂ} (h : (J.L ^ n).Generates (J.planeTriple c u))
    (T : RowSelection.Tests J c u) (V : RowSelection.Vertical J c u)
    (z : JoiningSection.Nodes.Double h) {v : Fin 3 → ℂ}
    (hv : PSpace.Rep (PSpace.relPt z.val) v) (h1 : v 1 = 1) :
    v 0 ≠ 0 ∧ v 2 = JoiningSection.Nodes.coords h (.inr z) 0 := by
  have s : PSpace.Rep (PSpace.relPt z.val) ![JoiningSection.Nodes.coords h (.inr z) 1, 1,
      JoiningSection.Nodes.coords h (.inr z) 0] :=
    JoiningSection.Nodes.coords_rep h T V (.inr z)
  have hy : v 0 * 1 = v 1 * JoiningSection.Nodes.coords h (.inr z) 1 := hv.cross s 0 1
  have hx : v 2 * 1 = v 1 * JoiningSection.Nodes.coords h (.inr z) 0 := hv.cross s 2 1
  rw [h1, mul_one, one_mul] at hy hx
  refine ⟨fun h0 => ?_, hx⟩
  obtain ⟨j, hj⟩ :=
    (JoiningSection.Nodes.ordinate_zero_iff h T V (.inr z)).mp (hy.symm.trans h0)
  cases hj

variable {H : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom} {d : ℕ}

/-- The plane coordinates of a point of the curve depend only on the underlying point, and not
on how the base point is written. -/
private theorem curve_congr (W : S.Source d) {s t : (Sp H.A).pt ℂ} {y : S.C.pt s} {z : S.C.pt t}
    (h : y.val = z.val) :
    (model W.a).incl ((W.m.hom.an s) (S.φ.an s y)) =
      (model W.a).incl ((W.m.hom.an t) (S.φ.an t z)) := by
  obtain rfl : s = t := y.property.symm.trans ((congrArg _ h).trans z.property)
  rw [Subtype.ext h]

/-- A point of the plane image is determined by its plane coordinates. -/
private theorem plane_injective (W : S.Source d) (s : (Sp H.A).pt ℂ) :
    Function.Injective fun z : S.Z.pt s => (model W.a).incl ((W.m.hom.an s) z) := by
  apply ((model W.a).injective_incl s).comp
  exact W.m.hom.pt_bijective.1

/-- At the generic mark, the node with label `i` is represented by the complex vector `ν i`. -/
private theorem node_rep (W : S.Source d) (i : ((S.o ⊕ S.a) ⊕ Unit) ⊕ Unit)
    (w : (SFT.base (Sp H.A)).pt (Sp.pt (H.loc s₀).toRingHom)) :
    PSpace.Rep ((model W.a).incl ((W.m.hom.an _)
      (planeNode S.φ S.ℓ S.r S.b S.k S.Q S.P S.jQ S.jP i w)))
      ((H.loc s₀).toRingHom ∘ W.ν i) := by
  have h := W.reps (Sp.pt (H.loc s₀).toRingHom) i w
  rwa [Sp.toRingHom_pt] at h

/-- The projection of the source, read at the generic mark on complex points only. The points of
the curve inject into the points of a complex curve with a joining section, and their plane
coordinates are the values of its plane map. This joining section passes the row tests and the
vertical condition. -/
private theorem exists_planeMap (W : S.Source d) :
    ∃ (C : SchFT ℂ) (P Q : C.ratPt) (J : JoiningSection C P Q 7) (_ : Fintype J.ι)
      (c u : (Fin 7 → J.ι) → ℂ) (h : (J.L ^ 7).Generates (J.planeTriple c u))
      (E : S.C.pt (Sp.pt (H.loc s₀).toRingHom) → C.ratPt),
      Function.Injective E ∧ RowSelection.Tests J c u ∧ RowSelection.Vertical J c u ∧
      ∀ y : S.C.pt (Sp.pt (H.loc s₀).toRingHom),
        (model W.a).incl ((W.m.hom.an _) (S.φ.an _ y)) =
          PSpace.relPt ((JoiningSection.planeMap h).pt (E y)) := by
  obtain ⟨K, _, _, _, _, _, _, M, c, u, hP, _, T, V, _, cD, bD, eq, hD⟩ := W.projection
  let _ := Fintype.ofFinite M.sectionJ.ι
  let b := SFT.cart M.C (Sp.map (algebraMap K ℂ))
  let F : Fintype (M.sectionJ.baseChange b).ι := inferInstanceAs (Fintype M.sectionJ.ι)
  have hs : (Sp.map (H.loc s₀).toRingHom).pt (Sp.pt (RingHom.id ℂ)) =
      Sp.pt (H.loc s₀).toRingHom := by
    rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp]
  refine ⟨M.C.baseChange (Sp.map (algebraMap K ℂ)), JoiningSection.pointOver b M.P,
    JoiningSection.pointOver b M.Q, M.sectionJ.baseChange b, F, algebraMap K ℂ ∘ c,
    algebraMap K ℂ ∘ u, M.sectionJ.baseChange_plane_generates c u b hP,
    fun y => b.ratEquiv.symm (bD.ptEquiv' eq ((cD.ptEquiv' hs).symm y)),
    b.ratEquiv.symm.injective.comp
      ((bD.ptEquiv' eq).injective.comp (cD.ptEquiv' hs).symm.injective), T, V, fun y => ?_⟩
  -- `y` lies under the point `(cD.ptEquiv' hs).symm y` of the common base change.
  have hx : cD.hom.pt ((cD.ptEquiv' hs).symm y).val = y.val :=
    congrArg Subtype.val ((cD.ptEquiv' hs).apply_symm_apply y)
  have hy : y.val = (cD.pt ((cD.ptEquiv' hs).symm y)).val := hx.symm
  exact (curve_congr W hy).trans (hD ((cD.ptEquiv' hs).symm y))

/-- All self-nodes are double values of the plane map of one joining section over `ℂ`. Their
ordinates are not zero, and their abscissae are those of the double values. -/
private theorem exists_double (W : S.Source d) :
    ∃ (C : SchFT ℂ) (P Q : C.ratPt) (J : JoiningSection C P Q 7) (_ : Fintype J.ι)
      (c u : (Fin 7 → J.ι) → ℂ) (h : (J.L ^ 7).Generates (J.planeTriple c u)),
      RowSelection.Tests J c u ∧ RowSelection.Vertical J c u ∧
      ∀ (e : S.o) (w : (SFT.base (Sp H.A)).pt (Sp.pt (H.loc s₀).toRingHom)),
        ∃ z : JoiningSection.Nodes.Double h,
          (model W.a).incl ((W.m.hom.an _)
            (planeNode S.φ S.ℓ S.r S.b S.k S.Q S.P S.jQ S.jP (.inl (.inl (.inl e))) w)) =
              PSpace.relPt z.val ∧
          (H.loc s₀).toRingHom (W.ν (.inl (.inl (.inl e))) 0) ≠ 0 ∧
          (H.loc s₀).toRingHom (W.ν (.inl (.inl (.inl e))) 2) =
            JoiningSection.Nodes.coords h (.inr z) 0 := by
  obtain ⟨C, P, Q, J, F, c, u, h, E, inj, T, V, hE⟩ := exists_planeMap W
  refine ⟨C, P, Q, J, F, c, u, h, T, V, fun e w => ?_⟩
  have h₁ := hE ((S.r true e).an _ w)
  have h₂ := hE ((S.r false e).an _ w)
  rw [← branch_image S e w] at h₂
  have same : (JoiningSection.planeMap h).pt (E ((S.r false e).an _ w)) =
      (JoiningSection.planeMap h).pt (E ((S.r true e).an _ w)) :=
    PSpace.relPt_injective (h₂.symm.trans h₁)
  obtain ⟨z, hz⟩ : ∃ z : JoiningSection.Nodes.Double h,
      (model W.a).incl ((W.m.hom.an _)
        (planeNode S.φ S.ℓ S.r S.b S.k S.Q S.P S.jQ S.jP (.inl (.inl (.inl e))) w)) =
          PSpace.relPt z.val := by
    refine ⟨⟨(JoiningSection.planeMap h).pt (E ((S.r true e).an _ w)),
      E ((S.r true e).an _ w), E ((S.r false e).an _ w), inj.ne (branch_ne S e w), rfl,
      same⟩, ?_⟩
    rw [self_node S e w]
    exact h₁
  have r := node_rep W (.inl (.inl (.inl e))) w
  rw [hz] at r
  exact ⟨z, hz, double_coords h T V z r (W.node.affine (.inl (.inl (.inl e))))⟩

/-- No self-node of the central curve is on the joining line `y = 0`: at the generic mark its
ordinate is not zero. -/
theorem self_ordinate (W : S.Source d) (e : S.o) :
    (H.loc s₀).toRingHom (W.ν (.inl (.inl (.inl e))) 0) ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hd⟩ := exists_double W
  obtain ⟨_, -, h0, -⟩ := hd e (SFT.basePt _)
  exact h0

/-- Distinct self-nodes of the central curve have distinct abscissae at the generic mark. -/
theorem self_abscissa (W : S.Source d) :
    Function.Injective fun e : S.o => (H.loc s₀).toRingHom (W.ν (.inl (.inl (.inl e))) 2) := by
  obtain ⟨_, _, _, _, _, _, _, h, T, V, hd⟩ := exists_double W
  intro e f hef
  have w : (SFT.base (Sp H.A)).pt (Sp.pt (H.loc s₀).toRingHom) := SFT.basePt _
  obtain ⟨z, hz, -, xz⟩ := hd e w
  obtain ⟨t, ht, -, xt⟩ := hd f w
  have hzt : (Sum.inr z : JoiningSection.Nodes.Label h) = Sum.inr t :=
    JoiningSection.Nodes.abscissa_injective h T V (xz.symm.trans (hef.trans xt))
  obtain rfl : z = t := Sum.inr.inj hzt
  have hn := plane_injective W (Sp.pt (H.loc s₀).toRingHom) (hz.trans ht.symm)
  exact Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (S.node₀ _ _ w hn)))

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
