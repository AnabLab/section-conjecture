import SectionConjecture.AbelianVarieties.Subvariety.Image
import SectionConjecture.AbelianVarieties.Subvariety.Relative
import SectionConjecture.AbelianVarieties.Subvariety.Vertical
import SectionConjecture.Foundations.LogHom
import SectionConjecture.LogBound.Extension.Hom
import SectionConjecture.Phase2.PoincareIdempotent
import SectionConjecture.Standard.DualRestriction
import SectionConjecture.Standard.IsogenyInverse
import SectionConjecture.Standard.LangSerreKummer

/-!
# Auxiliary steps for (eq:lonesep) (layerfinite.tex l.53–60)

The steps of `PartI.exists_kummer_separation` other than Lang–Serre:
* torsion points over an extension of the algebraically closed base are rational over the base,
  and multiplication by `m > 0` is onto on points over an algebraically closed extension;
* a point `P ∈ G(L)` lies in a translate `u + D(L)` of an abelian subvariety of least dimension,
  and then `P - u` lies in no translate of a proper abelian subvariety of `D`;
* if `P = (P₂, P₁)` satisfies no relation `N • P₁ = h(P₂) + c`, the identity component of
  `{a | (0, a) ∈ D}` has positive dimension.
-/

open CategoryTheory AlgebraicGeometry SAV
open scoped MonObj
open OAI.ArithmeticGeometry.OrdinaryLocus.Openness

namespace SectionConjecture.PartI

open AV

noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k]

/-- Torsion points over any field extension `K` of the algebraically closed field `k` are
rational over `k`: the kernel of `m_G` is finite over `k`, so a `K`-point of it lies over a
closed point, whose residue field is `k`. -/
theorem exists_map_eq_of_nsmul_eq_zero {G : AbVar k} {K : Type} [Field K] [Algebra k K]
    {m : ℕ} (hm : 0 < m) {T : G.Point K} (hT : m • T = 0) :
    ∃ x : G.Point k, G.map (Algebra.ofId k K) x = T := by
  have : IsFinite ((𝟙 G.sch) ^ m).left := Standard.isFinite_times G hm
  have : JacobsonSpace G.sch.left := LocallyOfFiniteType.jacobsonSpace G.sch.hom
  set φ := ((𝟙 G.sch) ^ m).left
  have hφ : φ (image T) = image (0 : G.Point k) := by
    have h1 : image (m • T) = φ (image T) := by
      change ((Additive.toMul T) ^ m).left _ = _
      rw [← Category.comp_id (Additive.toMul T), ← MonObj.comp_pow]
      rfl
    rw [← h1, hT, ← image_map (Algebra.ofId k K) (0 : G.Point k), map_zero]
  -- The point `image T` lies in a finite fibre, hence is closed.
  have hF : (φ ⁻¹' {image (0 : G.Point k)}).Finite := φ.finite_preimage_singleton _
  have hZ : closure {image T} ⊆ φ ⁻¹' {image (0 : G.Point k)} :=
    closure_minimal (Set.singleton_subset_iff.mpr hφ)
      ((isClosed_image 0).preimage φ.continuous)
  have hfin : (closure {image T} ∩ closedPoints G.sch.left).Finite :=
    (hF.subset hZ).subset Set.inter_subset_left
  have hcl : IsClosed (closure {image T} ∩ closedPoints G.sch.left) := by
    have h := hfin.isClosed_biUnion (f := fun z => ({z} : Set G.sch.left)) fun z hz => hz.2
    rwa [Set.biUnion_of_singleton] at h
  have hxc : IsClosed {image T} := by
    have h := closure_inter_closedPoints (X := G.sch.left) (Z := closure {image T})
      isClosed_closure
    rw [hcl.closure_eq] at h
    have hx : image T ∈ closedPoints G.sch.left :=
      (h.symm ▸ subset_closure (Set.mem_singleton _) :
        image T ∈ closure {image T} ∩ closedPoints G.sch.left).2
    exact hx
  obtain ⟨y, hy⟩ := exists_point_of_nonempty (G := G) (Set.singleton_nonempty _)
    hxc.isLocallyClosed
  refine ⟨y, ?_⟩
  -- The `k`-point `y` is a closed immersion through which `T` factors.
  let s := (Additive.toMul y).left
  have hs : s ≫ G.sch.hom = 𝟙 _ := by
    rw [Over.w (Additive.toMul y), spec_self]
  have : IsClosedImmersion (s ≫ G.sch.hom) := by rw [hs]; infer_instance
  have : IsClosedImmersion s := IsClosedImmersion.of_comp s G.sch.hom
  have : IsReduced (spec k K).left := inferInstanceAs (IsReduced (Spec (.of K)))
  have hr : Set.range (Additive.toMul T).left ⊆ Set.range s := by
    rintro _ ⟨z, rfl⟩
    refine ⟨(default : PrimeSpectrum k), ?_⟩
    rw [Subsingleton.elim (α := PrimeSpectrum K) z default]
    exact hy
  let g := OAI.AlgebraicGeometry.Albanese.Construction.ReducedFactor.factorThroughClosed s
    (Additive.toMul T).left hr
  have hg : g ≫ s = (Additive.toMul T).left :=
    OAI.AlgebraicGeometry.Albanese.Construction.ReducedFactor.factorThroughClosed_comp _ _ _
  have hg' : g = (spec k K).hom := by
    rw [← Category.comp_id g, ← hs, ← Category.assoc, hg, Over.w (Additive.toMul T)]
  have he : (specMap (Algebra.ofId k K)).left = (spec k K).hom := by
    rw [← Category.comp_id (specMap (Algebra.ofId k K)).left, ← spec_self,
      Over.w (specMap (Algebra.ofId k K))]
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change (specMap (Algebra.ofId k K)).left ≫ s = (Additive.toMul T).left
  rw [he, ← hg', hg]

/-- Multiplication by `m > 0` is onto on points over an algebraically closed extension `K` of
`k`: it is a finite surjective morphism, and the fibre over a `K`-point has a `K`-point. -/
theorem nsmul_surjective_extension (G : AbVar k) (K : Type) [Field K] [Algebra k K]
    [IsAlgClosed K] {m : ℕ} (hm : 0 < m) :
    Function.Surjective (fun x : G.Point K => m • x) := by
  have : Smooth G.sch.hom := smooth_of_grpObj G.sch.hom
  have : IsFinite ((𝟙 G.sch) ^ m).left := Standard.isFinite_times G hm
  have hs : Surjective ((𝟙 G.sch) ^ m).left :=
    (FieldMultiplicationFlat.Construction.surjective_flat_multiplication_of_isFinite G.sch m).1
  intro x
  obtain ⟨y, hy⟩ := lift_in_image ((𝟙 G.sch) ^ m) x (hs.surj (image x))
  refine ⟨y, Additive.toMul.injective ?_⟩
  change (Additive.toMul y) ^ m = Additive.toMul x
  rw [← Category.comp_id (Additive.toMul y), ← MonObj.comp_pow]
  exact hy

/-- The embedding of an abelian subvariety commutes with change of the field of values. -/
theorem _root_.SectionConjecture.AV.Subvariety.embed_map {G : AbVar k}
    (D : Subvariety G) {K M : Type} [Field K] [Algebra k K] [Field M] [Algebra k M]
    (e : K →ₐ[k] M) (y : D.variety.Point K) :
    D.embed (D.variety.map e y) = G.map e (D.embed y) := by
  change Additive.ofMul ((specMap e ≫ Additive.toMul y) ≫ D.varietyInclusion) =
    Additive.ofMul (specMap e ≫ Additive.toMul y ≫ D.varietyInclusion)
  rw [Category.assoc]

/-- A point `P ∈ G(L)` lies in a translate `u + D(L)`, `u ∈ G(k)`, of an abelian subvariety `D`
of least dimension (`D = G` is one such). Then `P - u`, as a point of `D`, lies in no translate
of a proper abelian subvariety of `D`, since that would be a smaller translate in `G`. -/
theorem exists_minimal_translate {G : AbVar k} {L : Type} [Field L] [Algebra k L]
    (P : G.Point L) :
    ∃ (D : Subvariety G) (u : G.Point k) (R : D.variety.Point L),
      D.embed R = P - G.map (Algebra.ofId k L) u ∧
      ∀ (B : Subvariety D.variety) (x : D.variety.Point k),
        image (R - D.variety.map (Algebra.ofId k L) x) ∈ B.carrier → D.variety.dim ≤ B.dim := by
  classical
  let S : Set (WithBot ℕ∞) := {e | ∃ (D : Subvariety G) (u : G.Point k)
    (R : D.variety.Point L), D.embed R = P - G.map (Algebra.ofId k L) u ∧ D.dim = e}
  have hS : S.Nonempty := by
    obtain ⟨R, hR⟩ := ((Subvariety.whole G).range_embed P).mpr (Set.mem_univ _)
    exact ⟨_, Subvariety.whole G, 0, R, by rw [hR, map_zero, sub_zero], rfl⟩
  obtain ⟨D, u, R, hR, hdim⟩ := wellFounded_lt.min_mem S hS
  refine ⟨D, u, R, hR, fun B x hB => ?_⟩
  have he : P - G.map (Algebra.ofId k L) (u + D.embed x) =
      D.embed (R - D.variety.map (Algebra.ofId k L) x) := by
    rw [map_sub, D.embed_map, hR, map_add]
    abel
  have hP : image (P - G.map (Algebra.ofId k L) (u + D.embed x)) ∈ (D.push B).carrier := by
    rw [he]
    exact ⟨_, hB, rfl⟩
  obtain ⟨R', hR'⟩ := ((D.push B).range_embed _).mpr hP
  have hmin := wellFounded_lt.not_lt_min S
    (show (D.push B).dim ∈ S from ⟨D.push B, u + D.embed x, R', hR', rfl⟩)
  rw [← hdim, D.push_dim] at hmin
  rw [D.variety_dim]
  exact not_lt.mp hmin

open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Closed.SubsetDimensionDrop in
/-- An abelian subvariety of nonpositive dimension has no rational point but `0`: its carrier is
irreducible, so the closed point `0` would otherwise be a proper closed subset of smaller
dimension. -/
theorem eq_zero_of_not_dim_pos {G : AbVar k} (C : Subvariety G) (hC : ¬0 < C.dim)
    {z : G.Point k} (hz : z ∈ C.points) : z = 0 := by
  by_contra hne
  have : IrreducibleSpace C.carrier := isIrreducible_iff_irreducibleSpace.mp C.irreducible
  let Z : Set C.carrier := Subtype.val ⁻¹' {image (0 : G.Point k)}
  have hZ : IsClosed Z := (isClosed_image 0).preimage continuous_subtype_val
  have hZu : Z ≠ Set.univ := by
    intro h
    have h' : (⟨image z, hz⟩ : C.carrier) ∈ Z := h ▸ Set.mem_univ _
    exact hne (image_injective h')
  have hd : topologicalKrullDim C.carrier ≤ ((0 : ℕ) : WithBot ℕ∞) := by
    rw [Nat.cast_zero]
    exact not_lt.mp hC
  have hlt := properClosed_topologicalKrullDim_lt Z hZ hZu 0 hd
  have : Nonempty Z := ⟨⟨⟨image 0, C.zero⟩, rfl⟩⟩
  have : Nonempty (TopologicalSpace.IrreducibleCloseds Z) := by
    obtain ⟨w⟩ := this
    exact ⟨⟨closure {w}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim Z := Order.krullDim_nonneg
  rw [Nat.cast_zero] at hlt
  exact (lt_irrefl _ (h0.trans_lt hlt))

/-- Some `n > 0` kills `{a | (0, a) ∈ D}` if its identity component has nonpositive
dimension (`Standard.exists_nsmul_mem_identityComponent`). -/
theorem exists_nsmul_vertical_eq_zero {A₁ A₂ : AbVar k} (D : Subvariety (A₂.prod A₁))
    (hC : ¬0 < (identityComponent D.vertical D.vertical_closed D.vertical_zero
      D.vertical_sub).dim) :
    ∃ n : ℕ, 0 < n ∧ ∀ a : A₁.Point k, prodPoint (0 : A₂.Point k) a ∈ D.points → n • a = 0 := by
  obtain ⟨n, hn, hnC⟩ := Standard.exists_nsmul_mem_identityComponent D.vertical_closed
    D.vertical_zero D.vertical_sub
  exact ⟨n, hn, fun a ha => eq_zero_of_not_dim_pos _ hC
    (hnC a ((D.mem_vertical a).mpr ha))⟩

/-- A represented map into an abelian subvariety factors through its abelian variety. -/
theorem exists_lift_of_represented {A G : AbVar k} (E : Subvariety G)
    {π : A.Point k →+ G.Point k} (hπ : Represented π) (hπE : ∀ y, π y ∈ E.points) :
    ∃ π' : A.Point k →+ E.variety.Point k, Represented π' ∧ ∀ y, E.embed (π' y) = π y := by
  obtain ⟨ρ, hρ⟩ := hπ
  have : IsReduced A.sch.left := inferInstanceAs (IsReduced A.toTC.toScheme)
  obtain ⟨ρ', hρ'⟩ := E.lift_of_points ρ fun p => by
    have h := hπE (Additive.ofMul p)
    rwa [show π (Additive.ofMul p) = Additive.ofMul (p ≫ ρ) from
      Additive.toMul.injective (hρ _)] at h
  let ρ'' : A.sch ⟶ E.variety.sch := ρ'
  have he (y : A.Point k) :
      E.embed (Additive.ofMul (Additive.toMul y ≫ ρ'') : E.variety.Point k) = π y := by
    apply Additive.toMul.injective
    change (Additive.toMul y ≫ ρ') ≫ E.inclusion = _
    rw [Category.assoc, hρ', hρ]
  refine ⟨AddMonoidHom.mk'
    (fun y : A.Point k => (Additive.ofMul (Additive.toMul y ≫ ρ'') : E.variety.Point k))
    fun x y => E.embed_injective ((he (x + y)).trans (((map_add π x y).trans
      (congrArg₂ (· + ·) (he x).symm (he y).symm)).trans (map_add E.embed _ _).symm)),
    ⟨ρ'', fun _ => rfl⟩,
    he⟩

/-- The relation on the points of `D ⊆ A₂ × A₁` if `{a | (0, a) ∈ D}` is killed by `n`: a
homomorphism `h : A₂ → A₁` and `N > 0` with `N • a = h(b)` for all `(b, a) ∈ D(k)`. Invert
`pr₁ : D → pr₁(D)` up to `n` (`Standard.exists_isogeny_inverse`) and project `A₂` onto
`pr₁(D)` up to `M` (`Phase2.exists_subvariety_idempotent`). -/
theorem exists_hom_of_vertical [CharZero k] {A₁ A₂ : AbVar k} (D : Subvariety (A₂.prod A₁))
    {n : ℕ} (hn : 0 < n)
    (hker : ∀ a : A₁.Point k, prodPoint (0 : A₂.Point k) a ∈ D.points → n • a = 0) :
    ∃ (N : ℕ) (h : A₂.sch ⟶ A₁.sch) (_ : IsMonHom h), 0 < N ∧ ∀ d : D.variety.Point k,
      N • (prodEquiv A₂ A₁ k (D.embed d)).2 = homPoint h k (prodEquiv A₂ A₁ k (D.embed d)).1 := by
  let e := (prodEquiv A₂ A₁ k).toAddMonoidHom
  let f : D.variety.Point k →+ A₂.Point k := (AddMonoidHom.fst _ _).comp (e.comp D.embed)
  have hef (x : D.variety.Point k) : Additive.toMul (f x) =
      Additive.toMul x ≫ (D.varietyInclusion ≫ CartesianMonoidalCategory.fst A₂.sch A₁.sch) := by
    change (Additive.toMul x ≫ D.varietyInclusion) ≫ _ = _
    exact Category.assoc _ _ _
  obtain ⟨E, hE⟩ := image_subgroup (K := k) _ hef
  obtain ⟨q, hq, hqs, hqe⟩ := lift_to_image hef E hE
  have hqker (x : D.variety.Point k) (hx : q x = 0) : n • x = 0 := by
    have hf : (e (D.embed x)).1 = 0 := by
      change f x = 0
      rw [← hqe, hx, map_zero]
    have hz : D.embed x = prodPoint 0 (e (D.embed x)).2 := by
      rw [← hf]
      exact ((prodEquiv A₂ A₁ k).symm_apply_apply _).symm
    have ha := hker _ (hz ▸ (D.range_embed _).mp ⟨x, rfl⟩)
    apply D.embed_injective
    rw [map_nsmul, hz, ← prodPoint_smul, smul_zero, ha, prodPoint_zero, map_zero]
  obtain ⟨g, hg, hgq⟩ := Standard.exists_isogeny_inverse hq hqs hn hqker
  obtain ⟨π, M, hπ, hM, hπE, hπM⟩ := Phase2.exists_subvariety_idempotent E
  obtain ⟨π', hπ', hπ'e⟩ := exists_lift_of_represented E hπ hπE
  let hf : A₂.Point k →+ A₁.Point k := (AddMonoidHom.snd _ _).comp (e.comp (D.embed.comp
    (g.comp π')))
  have hsnd : Represented ((AddMonoidHom.snd (A₂.Point k) (A₁.Point k)).comp e) :=
    ⟨CartesianMonoidalCategory.snd A₂.sch A₁.sch, fun _ => rfl⟩
  have hemb : Represented (D.embed (K := k)) := ⟨D.varietyInclusion, fun _ => rfl⟩
  have hrep : Represented hf :=
    Represented.comp (Represented.comp (Represented.comp hsnd hemb) hg) hπ'
  obtain ⟨φ, hφ⟩ := hrep
  have := Standard.IsogenyFactor.isMonHom_of_points hφ
  refine ⟨M * n, φ, this, Nat.mul_pos hM hn, fun d => ?_⟩
  have hb : (e (D.embed d)).1 = E.embed (q d) := (hqe d).symm
  have hπb : π' (e (D.embed d)).1 = M • q d := by
    apply E.embed_injective
    rw [hπ'e, map_nsmul, hb, hπM _ ((E.range_embed _).mp ⟨q d, rfl⟩)]
  have hφb : homPoint φ k (e (D.embed d)).1 = hf (e (D.embed d)).1 :=
    Additive.toMul.injective (hφ _).symm
  change (M * n) • (e (D.embed d)).2 = homPoint φ k (e (D.embed d)).1
  rw [hφb]
  change _ = (e (D.embed (g (π' (e (D.embed d)).1)))).2
  rw [hπb, map_nsmul, hgq, ← mul_smul, map_nsmul, map_nsmul]
  rfl

/-- The relation `N • a = h(b)` on the rational points of `D ⊆ A₂ × A₁` holds on the points
over every field, since both sides are morphisms from the reduced variety `D`
(`LogBound.Vertical.ext_over`). -/
theorem hom_relation_of_rational {A₁ A₂ : AbVar k} (D : Subvariety (A₂.prod A₁)) (N : ℕ)
    (h : A₂.sch ⟶ A₁.sch) [IsMonHom h]
    (hD : ∀ d : D.variety.Point k,
      N • (prodEquiv A₂ A₁ k (D.embed d)).2 = homPoint h k (prodEquiv A₂ A₁ k (D.embed d)).1)
    {L : Type} [Field L] [Algebra k L] (z : D.variety.Point L) :
    N • (prodEquiv A₂ A₁ L (D.embed z)).2 = homPoint h L (prodEquiv A₂ A₁ L (D.embed z)).1 := by
  let Ψ₁ : D.variety.sch ⟶ A₁.sch :=
    (D.varietyInclusion ≫ CartesianMonoidalCategory.snd A₂.sch A₁.sch) ^ N
  let Ψ₂ : D.variety.sch ⟶ A₁.sch :=
    D.varietyInclusion ≫ CartesianMonoidalCategory.fst A₂.sch A₁.sch ≫ h
  have hΨ {K : Type} [Field K] [Algebra k K] (w : D.variety.Point K) :
      Additive.toMul (N • (prodEquiv A₂ A₁ K (D.embed w)).2) = Additive.toMul w ≫ Ψ₁ ∧
      Additive.toMul (homPoint h K (prodEquiv A₂ A₁ K (D.embed w)).1) =
        Additive.toMul w ≫ Ψ₂ := by
    constructor
    · change ((Additive.toMul w ≫ D.varietyInclusion) ≫
        CartesianMonoidalCategory.snd A₂.sch A₁.sch) ^ N = _
      simp only [Ψ₁, MonObj.comp_pow]
      exact congrArg (· ^ N) (Category.assoc _ _ _)
    · change ((Additive.toMul w ≫ D.varietyInclusion) ≫
        CartesianMonoidalCategory.fst A₂.sch A₁.sch) ≫ h = _
      exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)
  have : IsReduced D.variety.sch.left := inferInstanceAs (IsReduced D.model.left)
  have hext : Ψ₁ = Ψ₂ := LogBound.Vertical.ext_over (L := k) Ψ₁ Ψ₂ fun p =>
    ((hΨ (Additive.ofMul p)).1.symm.trans (congrArg Additive.toMul (hD _))).trans
      (hΨ (Additive.ofMul p)).2
  exact Additive.toMul.injective
    ((hΨ z).1.trans ((congrArg (Additive.toMul z ≫ ·) hext).trans (hΨ z).2.symm))

/-- The nonvanishing step of (eq:lonesep) (layerfinite.tex l.53–60). Let `D ⊆ A₂ × A₁` be an
abelian subvariety with `(P₂, P₁) - u ∈ D(L)`, where `P₁` and `P₂` satisfy no relation
`N • P₁ = h(P₂) + c`. Then the identity component of `{a | (0, a) ∈ D}` has positive dimension.
Otherwise the kernel of `pr₁ : D → pr₁(D)` is killed by some `n`. Invert `pr₁` up to `n`
(`Standard.exists_isogeny_inverse`), and project `A₂` onto `pr₁(D)` up to some `M`
(`Phase2.exists_subvariety_idempotent`). This gives a homomorphism `h : A₂ → A₁` with
`n M • a = h(b)` for `(b, a) ∈ D(k)`, hence over `L`, and then `n M • P₁ = h(P₂) + c`. -/
theorem pos_dim_identityComponent_vertical [CharZero k] {A₁ A₂ : AbVar k} {L : Type} [Field L]
    [Algebra k L] (D : Subvariety (A₂.prod A₁)) (u : (A₂.prod A₁).Point k)
    (P₁ : A₁.Point L) (P₂ : A₂.Point L)
    (hD : image (prodPoint P₂ P₁ - (A₂.prod A₁).map (Algebra.ofId k L) u) ∈ D.carrier)
    (hrel : ∀ (N : ℕ) (h : A₂.sch ⟶ A₁.sch) [IsMonHom h] (c : A₁.Point k), 0 < N →
      N • P₁ ≠ homPoint h L P₂ + A₁.map (Algebra.ofId k L) c) :
    0 < (identityComponent D.vertical D.vertical_closed D.vertical_zero D.vertical_sub).dim := by
  by_contra hC
  obtain ⟨n, hn, hker⟩ := exists_nsmul_vertical_eq_zero D hC
  obtain ⟨N, h, hh, hN, hD'⟩ := exists_hom_of_vertical D hn hker
  obtain ⟨R, hR⟩ := (D.range_embed _).mpr hD
  have hL := hom_relation_of_rational D N h hD' R
  obtain ⟨⟨u₂, u₁⟩, rfl⟩ := (prodEquiv A₂ A₁ k).symm.surjective u
  rw [hR, map_sub, prodEquiv_symm, map_prodPoint, prodEquiv_prodPoint, prodEquiv_prodPoint]
    at hL
  simp only [Prod.fst_sub, Prod.snd_sub, map_sub, smul_sub] at hL
  refine hrel N h (N • u₁ - homPoint h k u₂) hN ?_
  rw [map_sub, map_nsmul, ← homPoint_map, ← sub_eq_iff_eq_add, sub_sub_eq_add_sub,
    add_sub_right_comm, hL, sub_add_cancel]

end

end SectionConjecture.PartI
