import SectionConjecture.Standard.MilnorPatchingLines
import SectionConjecture.Standard.ReducedCurve
import SectionConjecture.Standard.ReducedCurveExact
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IntegralClosedSupport
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Reduced curves that are trees of smooth curves

Let `X` be a reduced connected proper curve over an algebraically closed field `κ`, and
`ν_v : C_v → X` the normalizations of its components. If `h¹(𝒪_X) = Σ_v h¹(𝒪_{C_v})`, then `X` is a
tree of smooth curves (`ReducedCurve.IsTree`, `ReducedCurve.isTree`): it is built from one smooth
curve by gluing on one smooth curve at a time, each at one reduced point.

The proof removes a component `C` whose complement `X'` is connected, and compares `h¹`:
* `h1_add_h1_of_union`: `h¹(X') + h¹(X'') + dim Γ(X' ∩ X'') = h¹(X) + 1` for `X = X' ∪ X''`;
* `isIso_of_h1_eq`: a curve with the same `h¹` as its normalization is smooth.

Line bundles on a union at one point are pairs of line bundles
(`existsUnique_line_of_union`); so `Pic⁰` of a tree of smooth curves is the product of the
`Pic⁰(C_v)` (`Standard/ReducedCurvePicZero.lean`).
-/

noncomputable section

namespace SectionConjecture.ReducedCurve

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.IntegralClosedSupport

/-! ### The three goals -/

section Goals

variable {κ : Type} [Field κ] {X X' X'' : SchFT κ}

/-- (N2b.1 of the split of S1, #1977.) Let `X` be a reduced connected proper scheme over an
algebraically closed field `κ`, and `X', X''` two reduced connected closed subschemes that cover
`X` and whose intersection `Z = X' ×_X X''` is finite over `κ`. Then
`h¹(𝒪_{X'}) + h¹(𝒪_{X''}) + dim_κ Γ(Z, 𝒪_Z) = h¹(𝒪_X) + 1`.

Proof. As `X` is reduced and `X = X' ∪ X''`, the sequence
`0 → 𝒪_X → 𝒪_{X'} ⊕ 𝒪_{X''} → 𝒪_Z → 0` of sheaves on `X` is exact. Its cohomology sequence begins
with `0 → κ → κ ⊕ κ → Γ(Z, 𝒪_Z) → H¹(𝒪_X) → H¹(𝒪_{X'}) ⊕ H¹(𝒪_{X''}) → H¹(𝒪_Z)`: the global
functions of a reduced connected proper scheme over an algebraically closed field are the
constants (`Standard.h_free_zero_eq_one`). Finally `H¹(𝒪_Z) = 0`, as `Z` is affine.

openai/math has the tools in `AlgebraicGeometry/FunctionFieldBSD/CoherentSheaves/`: the dimensions
in the cohomology sequence of a short exact sequence (`ModSh.ShortExact.h_split`), and the
cohomology of the pushforward along an affine morphism (`ModSh.h_fwd`). I found the sequence of a
union of two closed subschemes neither there nor in Mathlib or TauCeti.

Proof: from `Standard.ReducedCurveExact.h_one_add_h_one_add_h_zero` and
`Standard.ReducedCurveExact.finrank_eq_h_zero`. -/
theorem h1_add_h1_of_union [IsAlgClosed κ] [IsProper X.π] [IsReduced X.X] [ConnectedSpace X.X]
    [IsReduced X'.X] [ConnectedSpace X'.X] [IsReduced X''.X] [ConnectedSpace X''.X]
    (i' : X' ⟶ X) (i'' : X'' ⟶ X) [IsClosedImmersion i'.hom] [IsClosedImmersion i''.hom]
    (hs : Set.range i'.hom.base ∪ Set.range i''.hom.base = Set.univ)
    {Z : SchFT κ} [IsFinite Z.π] (p' : Z ⟶ X') (p'' : Z ⟶ X'')
    (sq : IsPullback p'.hom p''.hom i'.hom i''.hom) :
    letI := ((Scheme.ΓSpecIso (.of κ)).inv ≫ Z.π.appTop).hom.toAlgebra
    h1 X' + h1 X'' + Module.finrank κ Γ(Z.X, ⊤) = h1 X + 1 := by
  have : IsProper X'.π := by rw [← i'.over]; infer_instance
  have : IsProper X''.π := by rw [← i''.over]; infer_instance
  have : IsFinite (p'.hom ≫ i'.hom ≫ X.π) := by rw [i'.over, p'.over]; infer_instance
  have h := Standard.ReducedCurveExact.h_one_add_h_one_add_h_zero X.π i'.hom i''.hom hs p'.hom
    p''.hom sq
  rw [i'.over, i''.over, p'.over] at h
  simp only [h1]
  rw [Standard.ReducedCurveExact.finrank_eq_h_zero Z.π, Standard.ReducedCurveH1.h_free_unit,
    Standard.ReducedCurveH1.h_free_unit, Standard.ReducedCurveH1.h_free_unit]
  exact h

/-- (N2b.2 of the split of S1, #1977.) Let `X` be a reduced connected proper curve over an
algebraically closed field `κ` with one irreducible component, and `ν : C → X` its normalization.
If `h¹(𝒪_X) = h¹(𝒪_C)`, then `ν` is an isomorphism.

Proof. In `0 → 𝒪_X → ν_* 𝒪_C → Q → 0` the cokernel `Q` has finite support, as `ν` is an isomorphism
over a dense open subset, and `H¹(X, ν_* 𝒪_C) = H¹(C, 𝒪_C)`, as `ν` is finite. The cohomology
sequence is `0 → κ → κ → H⁰(Q) → H¹(𝒪_X) → H¹(𝒪_C) → 0`, so `dim H⁰(Q) = h¹(𝒪_X) − h¹(𝒪_C) = 0`.
Hence `Q = 0`, and the finite morphism `ν` is an isomorphism. See R. Hartshorne, *Algebraic
Geometry*, Springer GTM 52, 1977, IV, Exercise 1.8.

For the cohomology see the lemmas of openai/math named in `h1_add_h1_of_union`. I found no
comparison of a curve with its normalization in Mathlib, TauCeti or openai/math.

Proof: from `Standard.ReducedCurveExact.isIso_of_h_eq` and
`Standard.spSections_bijective_of_isProper`. -/
theorem isIso_of_h1_eq [IsAlgClosed κ] [IsProper X.π] [IsReduced X.X] [ConnectedSpace X.X]
    (hd : topologicalKrullDim X.X = 1) {C : SmoothProjCurve κ} (ν : C.toSFT ⟶ X)
    (hν : IsNormalization (C := fun _ : Unit => C) fun _ => ν) (hh : h1 X = h1 C.toSFT) :
    IsIso ν := by
  have : IsIntegral C.toSFT.X :=
    GeometricallyIntegral.geometrically_isIntegral (𝟙 (Spec (.of κ))) (𝟙 C.toOver.left)
      C.toOver.hom (.of_horiz_isIso ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩)
  have : IsFinite ν.hom := hν.finite ()
  obtain ⟨U, hU, hoi, -⟩ := hν.birational
  have : IsOpenImmersion (ν.hom ∣_ U) := hoi ()
  have hsurj : Function.Surjective ν.hom.base := fun x => by
    obtain ⟨_, y, hy⟩ := hν.surjective x
    exact ⟨y, hy⟩
  have h0 : X.X.𝒪.self.h X.π 0 = C.toSFT.X.𝒪.self.h (ν.hom ≫ X.π) 0 := by
    rw [ν.over, ModSh.h_self_of_spSections _ (Standard.spSections_bijective_of_isProper _),
      ModSh.h_self_of_spSections _ (Standard.spSections_bijective_of_isProper _)]
  have h1' : X.X.𝒪.self.h X.π 1 = C.toSFT.X.𝒪.self.h (ν.hom ≫ X.π) 1 := by
    rw [ν.over, ← Standard.ReducedCurveH1.h_free_unit, ← Standard.ReducedCurveH1.h_free_unit]
    exact hh
  have := Standard.ReducedCurveExact.isIso_of_h_eq X.π hd ν.hom hsurj hU h0 h1'
  exact SFT.isIso_of_hom ν

open PicCore in
/-- (N2b.3 of the split of S1, #1977.) **Line bundles on a union at one point.** Let `X` be a
reduced scheme of finite type over a field `κ`, and `X', X''` two closed subschemes that cover `X`
and whose intersection `X' ×_X X''` is one reduced `κ`-rational point `p`. Let `T` be a scheme over
`κ`. Then line bundles `L'` on `X' × T` and `L''` on `X'' × T` that are trivial along `p × T` are
the restrictions of a unique line bundle on `X × T`, up to isomorphism.

Proof. `0 → 𝒪_X → 𝒪_{X'} ⊕ 𝒪_{X''} → κ(p) → 0` is exact, and stays exact on `X × T`, as `X × T` is
flat over `X`. So locally `X × T` is the spectrum of the fibre product
`𝒪_{X' × T} ×_{𝒪_{p × T}} 𝒪_{X'' × T}`, and line bundles on `X × T` are triples of line bundles on
`X' × T` and on `X'' × T` with an isomorphism of their restrictions to `p × T`: J. Milnor,
*Introduction to Algebraic K-Theory*, Princeton, 1971, §2. This gives existence. Two isomorphisms
of the restrictions differ by a unit on `T`; the unit extends to `X'' × T` through the projection
to `T`, so the triples are isomorphic. This gives uniqueness. See also S. Bosch, W. Lütkebohmert,
M. Raynaud, *Néron Models*, Springer, 1990, §9.2, Example 8.

Searched Mathlib, TauCeti and openai/math for gluing of line bundles or modules along closed
subschemes: nothing found. In openai/math a line bundle is a family of frames in the stalks
(`X.Line`), and `X.pic_eq` says when two of them are isomorphic.

Proof: from `Standard.MilnorPatching.exists_picMap_eq` and `picMap_eq_of_retraction`. -/
theorem existsUnique_line_of_union [IsReduced X.X] (i' : X' ⟶ X) (i'' : X'' ⟶ X)
    [IsClosedImmersion i'.hom] [IsClosedImmersion i''.hom]
    (hs : Set.range i'.hom.base ∪ Set.range i''.hom.base = Set.univ)
    (p' : star κ ⟶ X') (p'' : star κ ⟶ X'') (sq : IsPullback p'.hom p''.hom i'.hom i''.hom)
    {T : Over (Sp κ)} (L' : Lines X' T) (L'' : Lines X'' T) (h' : Based X' p' L')
    (h'' : Based X'' p'' L'') :
    ∃! M : Lines X T, restrictLine i' M = L' ∧ restrictLine i'' M = L'' := by
  have := Standard.MilnorPatching.isClosedImmersion_restrictObj i' T
  have := Standard.MilnorPatching.isClosedImmersion_restrictObj i'' T
  have sqT := Standard.MilnorPatching.isPullback_sliceLeft sq T
  have hu := Standard.MilnorPatching.ker_restrictObj_inf_ker_eq_bot
    (Standard.MilnorPatching.ker_inf_ker_eq_bot i'.hom i''.hom hs) T
  have h₁ : (sliceLeft X' p' T).picMap L' = 0 := h'
  have h₂ : (sliceLeft X'' p'' T).picMap L'' = 0 := h''
  obtain ⟨M, hM', hM''⟩ := Standard.MilnorPatching.exists_picMap_eq sqT hu L' L'' (h₁.trans h₂.symm)
  exact ⟨M, ⟨hM', hM''⟩, fun N hN => Standard.MilnorPatching.picMap_eq_of_retraction sqT hu
    (pullback.snd X''.π T.hom) (sliceLeft_snd p'' T) (hN.1.trans hM'.symm) (hN.2.trans hM''.symm)⟩

end Goals

/-! ### Trees of smooth curves -/

/-- `X`, with the morphisms `ν_v : C_v → X`, is **a tree of smooth curves**: either there is one
`C_v`, and it is `X`; or `X` is reduced and the union of two closed subschemes that meet in one
reduced rational point, one of which is a `C_{v₀}` and the other a tree of the other `C_v`. -/
inductive IsTree {κ : Type} [Field κ] : ∀ (X : SchFT κ) (V : Type) (C : V → SmoothProjCurve κ),
    (∀ v, (C v).toSFT ⟶ X) → Prop
  | single {X : SchFT κ} {V : Type} {C : V → SmoothProjCurve κ} {ν : ∀ v, (C v).toSFT ⟶ X}
    (v₀ : V) (hV : ∀ v, v = v₀) (h : IsIso (ν v₀)) : IsTree X V C ν
  | union {X X' : SchFT κ} {V : Type} {C : V → SmoothProjCurve κ} {ν : ∀ v, (C v).toSFT ⟶ X}
    (v₀ : V) (i' : X' ⟶ X) (ν' : ∀ v : {v // v ≠ v₀}, (C v).toSFT ⟶ X')
    (p' : PicCore.star κ ⟶ X') (p : PicCore.star κ ⟶ (C v₀).toSFT)
    (tree : IsTree X' {v // v ≠ v₀} (fun v => C v) ν') (reduced : IsReduced X.X)
    (comp : ∀ v, ν' v ≫ i' = ν v) (closed' : IsClosedImmersion i'.hom)
    (closed : IsClosedImmersion (ν v₀).hom)
    (cover : Set.range i'.hom.base ∪ Set.range (ν v₀).hom.base = Set.univ)
    (sq : IsPullback p'.hom p.hom i'.hom (ν v₀).hom) : IsTree X V C ν

variable {κ : Type} [Field κ] {X : SchFT κ} {V : Type} {C : V → SmoothProjCurve κ}
  {ν : ∀ v, (C v).toSFT ⟶ X}

/-- The normalizations of the components of a tree of smooth curves are closed immersions. -/
theorem IsTree.isClosedImmersion (h : IsTree X V C ν) (v : V) : IsClosedImmersion (ν v).hom := by
  induction h with
  | single v₀ hV h => obtain rfl := hV v; infer_instance
  | union v₀ i' ν' p' p _ _ comp closed' closed _ _ ih =>
    by_cases hv : v = v₀
    · subst hv; exact closed
    · have := ih ⟨v, hv⟩
      rw [← comp ⟨v, hv⟩]
      exact inferInstanceAs (IsClosedImmersion ((ν' ⟨v, hv⟩).hom ≫ i'.hom))

/-! ### Closed unions of components -/

private lemma krullDim_eq (C : SmoothProjCurve κ) : topologicalKrullDim C.toSFT.X = 1 :=
  C.dim_eq_one

private instance (C : SmoothProjCurve κ) : IsIntegral C.toSFT.X :=
  GeometricallyIntegral.geometrically_isIntegral (𝟙 (Spec (.of κ))) (𝟙 C.toOver.left) C.toOver.hom
    (.of_horiz_isIso ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩)

/-- A finite morphism is injective on specializations. -/
private lemma eq_of_specializes {Y Z : Scheme.{0}} (f : Y ⟶ Z) [IsFinite f] {a b : Y} (h : a ⤳ b)
    (hab : f.base a = f.base b) : a = b :=
  (f.isDiscrete_preimage_singleton (f.base b)).eq_of_specializes h hab rfl

/-- A smooth projective curve has a specialization `η ⤳ y`, `y ≠ η`, where `η` is generic. -/
private lemma exists_ne_genericPoint (C : SmoothProjCurve κ) :
    ∃ y : C.toSFT.X, y ≠ genericPoint C.toSFT.X := by
  by_contra! h
  have : Subsingleton C.toSFT.X := ⟨fun a b => (h a).trans (h b).symm⟩
  have h0 := topologicalKrullDim_zero_of_discreteTopology C.toSFT.X
  rw [krullDim_eq] at h0
  exact absurd h0 (not_le_of_gt zero_lt_one)

/-- The target of a finite morphism from a curve has two points `a ⤳ b`, `a ≠ b`. -/
private lemma one_le_krullDim {Y : SchFT κ} {C : SmoothProjCurve κ} (f : C.toSFT ⟶ Y)
    [IsFinite f.hom] : 1 ≤ topologicalKrullDim Y.X := by
  obtain ⟨y, hy⟩ := exists_ne_genericPoint C
  have hs := genericPoint_specializes y
  rw [Scheme.topologicalKrullDim_eq, Order.one_le_krullDim_iff]
  refine ⟨f.hom.base y, f.hom.base (genericPoint _), lt_iff_le_not_ge.mpr
    ⟨Scheme.le_iff_specializes.mpr (hs.map f.hom.continuous), fun e => hy ?_⟩⟩
  exact (eq_of_specializes f.hom hs
    ((hs.map f.hom.continuous).antisymm (Scheme.le_iff_specializes.mp e)).eq).symm

private lemma noetherianSpace (Y : SchFT κ) : TopologicalSpace.NoetherianSpace Y.X := by
  have := LocallyOfFiniteType.isLocallyNoetherian Y.π
  have : CompactSpace Y.X := QuasiCompact.compactSpace_of_compactSpace Y.π
  have : IsNoetherian Y.X := {}
  infer_instance

/-- Every point of a noetherian scheme is a specialization of a point of a given dense open
subset. -/
private lemma exists_specializes_mem {Y : Scheme.{0}} [TopologicalSpace.NoetherianSpace Y]
    {U : Y.Opens} (hU : Dense (U : Set Y)) (x : Y) : ∃ u ∈ U, u ⤳ x := by
  obtain ⟨o, ho, hne, hle⟩ :=
    TopologicalSpace.NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
      (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x)
  obtain ⟨u, huo, hu⟩ := hU.inter_open_nonempty o ho hne
  obtain ⟨g, hg⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := x))
    isClosed_irreducibleComponent
  exact ⟨g, (hg.specializes (hle huo)).mem_open U.2 hu, hg.specializes mem_irreducibleComponent⟩

/-- The normalization of a component meets every dense open subset. -/
private lemma nonempty_preimage (hd : topologicalKrullDim X.X = 1) {U : X.X.Opens}
    (hU : Dense (U : Set X.X)) {C : SmoothProjCurve κ} (f : C.toSFT ⟶ X) [IsFinite f.hom] :
    f.hom.base (genericPoint C.toSFT.X) ∈ U := by
  have := noetherianSpace X
  obtain ⟨y, hy⟩ := exists_ne_genericPoint C
  have hs := genericPoint_specializes y
  obtain ⟨u, hu, hux⟩ := exists_specializes_mem hU (f.hom.base (genericPoint C.toSFT.X))
  rw [Scheme.topologicalKrullDim_eq] at hd
  rcases Order.krullDim_le_one_iff.mp hd.le (f.hom.base (genericPoint C.toSFT.X)) with h | h
  · refine absurd (eq_of_specializes f.hom hs ?_) hy.symm
    have h1 := Scheme.le_iff_specializes.mpr (hs.map f.hom.continuous)
    exact ((Scheme.le_iff_specializes.mp (h h1)).antisymm
      (Scheme.le_iff_specializes.mp h1)).eq.symm
  · have h1 := Scheme.le_iff_specializes.mpr hux
    exact ((Scheme.le_iff_specializes.mp (h h1)).antisymm hux).eq ▸ hu

/-- If `g ≫ i` is an open immersion and `i` a monomorphism, then `g` is an open immersion. -/
private lemma isOpenImmersion_of_mono {X Y Z : Scheme.{0}} (g : X ⟶ Y) (i : Y ⟶ Z) [Mono i]
    [IsOpenImmersion (g ≫ i)] : IsOpenImmersion g := by
  have sq : IsPullback (𝟙 X) g (g ≫ i) i :=
    ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst) (by simp)
      (fun s => by rw [← cancel_mono i, Category.assoc, s.condition])
      (fun s m h _ => by simpa using h)⟩⟩
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq inferInstance

/-- Some of the normalizations are the normalizations of the components of their union. -/
private lemma IsNormalization.of_isClosedImmersion [Fintype V] (hd : topologicalKrullDim X.X = 1)
    (hν : IsNormalization ν) {X' : SchFT κ} (i' : X' ⟶ X) [IsClosedImmersion i'.hom]
    {W : Type} [Fintype W] (S : W → V) (hS : Function.Injective S)
    (ν' : ∀ w, (C (S w)).toSFT ⟶ X') (comp : ∀ w, ν' w ≫ i' = ν (S w))
    (hs : ∀ x : X'.X, ∃ w y, (ν' w).hom.base y = x) :
    IsNormalization (C := fun w => C (S w)) ν' := by
  have hc (w) : (ν' w).hom ≫ i'.hom = (ν (S w)).hom := congrArg SFT.Hom.hom (comp w)
  have hcb (w) (y) : i'.hom.base ((ν' w).hom.base y) = (ν (S w)).hom.base y := by
    rw [← hc]; rfl
  have hf (v) : IsFinite (ν v).hom := hν.finite v
  obtain ⟨U, hU, ho, hdis⟩ := hν.birational
  refine ⟨fun w => ?_, hs, i'.hom ⁻¹ᵁ U, ?_, fun w => ?_, fun v w y z e hy => ?_⟩
  · have : IsFinite ((ν' w).hom ≫ i'.hom) := by rw [hc]; infer_instance
    exact IsFinite.of_comp _ i'.hom
  · intro x
    obtain ⟨w, y, rfl⟩ := hs x
    have hg : (ν' w).hom.base (genericPoint _) ∈ i'.hom ⁻¹ᵁ U := by
      change i'.hom.base _ ∈ U
      rw [hcb]
      exact nonempty_preimage hd hU (ν (S w))
    exact ((genericPoint_specializes y).map (ν' w).hom.continuous).mem_closed isClosed_closure
      (subset_closure hg)
  · have : IsOpenImmersion (((ν' w).hom ≫ i'.hom) ∣_ U) := by rw [hc]; exact ho _
    rw [morphismRestrict_comp] at this
    exact @isOpenImmersion_of_mono _ _ _ _ (i'.hom ∣_ U) _ this
  · refine hS (hdis _ _ y z ?_ ?_)
    · rw [← hcb, ← hcb, e]
    · rw [← hcb]; exact hy

/-- The union of the components `C_v`, `v ∈ W`, as a reduced closed subscheme of `X`. -/
private lemma exists_union [Fintype V] (hν : IsNormalization ν) {W : Type} [Finite W] (S : W → V) :
    ∃ (X' : SchFT κ) (i' : X' ⟶ X) (ν' : ∀ w, (C (S w)).toSFT ⟶ X'), IsClosedImmersion i'.hom ∧
      IsReduced X'.X ∧ (∀ w, ν' w ≫ i' = ν (S w)) ∧ (∀ x : X'.X, ∃ w y, (ν' w).hom.base y = x) ∧
      Set.range i'.hom.base = ⋃ w, Set.range (ν (S w)).hom.base := by
  have hf (v) : IsFinite (ν v).hom := hν.finite v
  let Z : TopologicalSpace.Closeds X.X := ⟨⋃ w, Set.range (ν (S w)).hom.base,
    isClosed_iUnion_of_finite fun w => (ν (S w)).hom.isClosedMap.isClosed_range⟩
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  have hI : IsClosedImmersion I.subschemeι := inferInstance
  have hS : IsSFT (I.subschemeι ≫ X.π) := {}
  let X' : SchFT κ := { X := I.subscheme, π := I.subschemeι ≫ X.π }
  let i' : X' ⟶ X := SFT.Hom.mk I.subschemeι rfl
  have hi : IsClosedImmersion i'.hom := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have hr : Set.range i'.hom.base = ⋃ w, Set.range (ν (S w)).hom.base :=
    I.range_subschemeι.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal Z)
  have hl (w) := SFT.exists_lift_of_reduced (ν (S w)) i'
    (hr ▸ Set.subset_iUnion (fun w => Set.range (ν (S w)).hom.base) w)
  choose ν' hν' using hl
  refine ⟨X', i', ν', hi, vanishingIdeal_subscheme_reduced Z, hν', fun x => ?_, hr⟩
  obtain ⟨w, y, hy⟩ := Set.mem_iUnion.mp (hr ▸ Set.mem_range_self x)
  refine ⟨w, y, i'.hom.isClosedEmbedding.injective ?_⟩
  rw [← hy, ← hν' w]
  rfl

private lemma isConnected_comp (ν : ∀ v, (C v).toSFT ⟶ X) (v : V) :
    _root_.IsConnected (Set.range (ν v).hom.base) :=
  _root_.isConnected_range (ν v).hom.continuous

/-- If there is more than one component, then there is one such that the union of the others is
connected. -/
private lemma exists_isConnected [Fintype V] [Nontrivial V] [ConnectedSpace X.X]
    (hν : IsNormalization ν) :
    ∃ v₀ : V, _root_.IsConnected (⋃ w : {v // v ≠ v₀}, Set.range (ν w).hom.base) := by
  have hf (v) : IsFinite (ν v).hom := hν.finite v
  let R (v : V) : Set X.X := Set.range (ν v).hom.base
  let G : SimpleGraph V := SimpleGraph.fromRel fun v w => (R v ∩ R w).Nonempty
  have hR {v w} (h : G.Adj v w) : (R v ∩ R w).Nonempty :=
    ((SimpleGraph.fromRel_adj ..).mp h).2.elim id fun h => Set.inter_comm .. ▸ h
  have hG : G.Connected := by
    have : Nonempty V := inferInstance
    refine ⟨fun a b => ?_⟩
    by_contra hab
    -- The components reachable from `a`, and the others, are disjoint closed sets covering `X`.
    let A : Set X.X := ⋃ v : {v // G.Reachable a v}, R v
    let B : Set X.X := ⋃ v : {v // ¬ G.Reachable a v}, R v
    have hA : IsClosed A :=
      isClosed_iUnion_of_finite fun v => (ν v).hom.isClosedMap.isClosed_range
    have hB : IsClosed B :=
      isClosed_iUnion_of_finite fun v => (ν v).hom.isClosedMap.isClosed_range
    have hu : (Set.univ : Set X.X) ⊆ A ∪ B := fun x _ => by
      obtain ⟨v, y, rfl⟩ := hν.surjective x
      by_cases hv : G.Reachable a v
      · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨v, hv⟩, y, rfl⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨v, hv⟩, y, rfl⟩)
    have hne (v : V) : (R v).Nonempty := (isConnected_comp ν v).nonempty
    obtain ⟨x, -, hxA, hxB⟩ := isPreconnected_closed_iff.mp isPreconnected_univ A B hA hB hu
      (by
        obtain ⟨x, hx⟩ := hne a
        exact ⟨x, trivial, Set.mem_iUnion.mpr ⟨⟨a, .refl a⟩, hx⟩⟩)
      (by
        obtain ⟨x, hx⟩ := hne b
        exact ⟨x, trivial, Set.mem_iUnion.mpr ⟨⟨b, hab⟩, hx⟩⟩)
    obtain ⟨⟨v, hv⟩, hxv⟩ := Set.mem_iUnion.mp hxA
    obtain ⟨⟨w, hw⟩, hxw⟩ := Set.mem_iUnion.mp hxB
    exact hw (hv.trans (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj ..).mpr
      ⟨fun e => hw (e ▸ hv), Or.inl ⟨x, hxv, hxw⟩⟩)))
  obtain ⟨v₀, h₀⟩ := hG.exists_connected_induce_compl_singleton_of_finite_nontrivial
  have : Nonempty {v // v ≠ v₀} := h₀.nonempty
  refine ⟨v₀, _root_.IsConnected.iUnion_of_reflTransGen (fun w => isConnected_comp ν w)
    fun a b => ?_⟩
  exact Relation.ReflTransGen.mono (fun x y h => hR h) _ _
    ((SimpleGraph.reachable_iff_reflTransGen (G := G.induce {v₀}ᶜ) a b).mp (h₀.preconnected a b))

/-- A point outside a dense open subset of a curve is closed. -/
private lemma eq_of_not_mem (hd : topologicalKrullDim X.X = 1) {U : X.X.Opens}
    (hU : Dense (U : Set X.X)) {x x' : X.X} (hx : x ∉ U) (h : x ⤳ x') : x = x' := by
  have := noetherianSpace X
  obtain ⟨u, hu, hux⟩ := exists_specializes_mem hU x
  rw [Scheme.topologicalKrullDim_eq] at hd
  rcases Order.krullDim_le_one_iff.mp hd.le x with hm | hm
  · exact (h.antisymm (Scheme.le_iff_specializes.mp (hm (Scheme.le_iff_specializes.mpr h)))).eq
  · exact absurd ((Scheme.le_iff_specializes.mp
      (hm (Scheme.le_iff_specializes.mpr hux))).mem_open U.2 hu) hx

/-- The intersection of two different components is finite over `κ`. -/
private lemma isFinite_of_disjoint (hd : topologicalKrullDim X.X = 1) [IsProper X.π]
    {U : X.X.Opens} (hU : Dense (U : Set X.X)) {Z : SchFT κ} (j : Z ⟶ X) [IsClosedImmersion j.hom]
    (hj : ∀ z, j.hom.base z ∉ U) : IsFinite Z.π := by
  have := LocallyOfFiniteType.isLocallyNoetherian Z.π
  have := noetherianSpace Z
  have h0 : topologicalKrullDim Z.X ≤ 0 := by
    rw [Scheme.topologicalKrullDim_eq]
    refine Order.krullDim_nonpos_iff_forall_isMax.mpr fun a b hab => ?_
    have h := Scheme.le_iff_specializes.mp hab
    rw [j.hom.isClosedEmbedding.injective (eq_of_not_mem hd hU (hj b) (h.map j.hom.continuous))]
  have := IsLocallyArtinian.of_topologicalKrullDim_le_zero h0
  have : Finite Z.X := finite_of_compact_of_discrete
  have : IsProper Z.π := by rw [← j.over]; infer_instance
  exact IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩

/-- A finite nonempty scheme over `κ` has `dim_κ Γ(Z, 𝒪_Z) ≥ 1`, with equality only for
`Spec κ`. -/
private lemma one_le_finrank (Z : SchFT κ) [IsFinite Z.π] [Nonempty Z.X] :
    letI := ((Scheme.ΓSpecIso (.of κ)).inv ≫ Z.π.appTop).hom.toAlgebra
    1 ≤ Module.finrank κ Γ(Z.X, ⊤) ∧ (Module.finrank κ Γ(Z.X, ⊤) = 1 → IsIso Z.π) := by
  let := ((Scheme.ΓSpecIso (.of κ)).inv ≫ Z.π.appTop).hom.toAlgebra
  have : IsAffine Z.X := isAffine_of_isAffineHom Z.π
  have hf : ((Scheme.ΓSpecIso (.of κ)).inv ≫ Z.π.appTop).hom.Finite := by
    rw [CommRingCat.hom_comp]
    exact Z.π.finite_appTop.comp
      (RingHom.Finite.of_surjective _
        (Scheme.ΓSpecIso (.of κ)).symm.commRingCatIsoToRingEquiv.surjective)
  have : Module.Finite κ Γ(Z.X, ⊤) := hf
  have : Nontrivial Γ(Z.X, ⊤) := by
    have : Nonempty (⊤ : Z.X.Opens) := ⟨⟨Classical.arbitrary Z.X, trivial⟩⟩
    infer_instance
  refine ⟨Module.finrank_pos, fun h => ?_⟩
  have hb : Function.Bijective ((Scheme.ΓSpecIso (.of κ)).inv ≫ Z.π.appTop).hom :=
    Module.Free.bijective_algebraMap_of_finrank_eq_one h
  have h1 : IsIso ((Scheme.ΓSpecIso (.of κ)).inv ≫ Z.π.appTop) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hb
  have h2 : IsIso Z.π.appTop := IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (.of κ)).inv _
  exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (arrowIsoSpecΓOfIsAffine Z.π)).mpr (inferInstanceAs (IsIso (Spec.map Z.π.appTop)))

/-- Two reduced connected closed subschemes `X', X''` that cover `X` and meet outside a dense open
subset satisfy `h¹(𝒪_{X'}) + h¹(𝒪_{X''}) ≤ h¹(𝒪_X)`, with equality only if they meet in one reduced
rational point. -/
private lemma h1_add_h1_le [IsAlgClosed κ] [IsProper X.π] [IsReduced X.X] [ConnectedSpace X.X]
    (hd : topologicalKrullDim X.X = 1) {U : X.X.Opens} (hU : Dense (U : Set X.X))
    {X' X'' : SchFT κ} [IsReduced X'.X] [ConnectedSpace X'.X] [IsReduced X''.X]
    [ConnectedSpace X''.X] (i' : X' ⟶ X) (i'' : X'' ⟶ X) [IsClosedImmersion i'.hom]
    [IsClosedImmersion i''.hom] (hs : Set.range i'.hom.base ∪ Set.range i''.hom.base = Set.univ)
    (hdis : ∀ a b, i'.hom.base a = i''.hom.base b → i'.hom.base a ∉ U) :
    h1 X' + h1 X'' ≤ h1 X ∧ (h1 X' + h1 X'' = h1 X →
      ∃ (p' : PicCore.star κ ⟶ X') (p'' : PicCore.star κ ⟶ X''),
        IsPullback p'.hom p''.hom i'.hom i''.hom) := by
  let Z : SchFT κ := { X := pullback i'.hom i''.hom, π := pullback.fst i'.hom i''.hom ≫ X'.π }
  let q' : Z ⟶ X' := SFT.Hom.mk (pullback.fst i'.hom i''.hom) rfl
  let q'' : Z ⟶ X'' := SFT.Hom.mk (pullback.snd i'.hom i''.hom) (by
    change _ = pullback.fst i'.hom i''.hom ≫ X'.π
    rw [← i''.over, ← i'.over, ← Category.assoc, ← Category.assoc, pullback.condition])
  have sq : IsPullback q'.hom q''.hom i'.hom i''.hom := .of_hasPullback _ _
  have hq : IsClosedImmersion (q' ≫ i').hom :=
    inferInstanceAs (IsClosedImmersion (pullback.fst i'.hom i''.hom ≫ i'.hom))
  have hZ : IsFinite Z.π := isFinite_of_disjoint hd hU (q' ≫ i') fun z =>
    hdis (q'.hom.base z) (q''.hom.base z) (by
      change (q'.hom ≫ i'.hom).base z = (q''.hom ≫ i''.hom).base z
      rw [sq.w])
  have hne : Nonempty Z.X := by
    obtain ⟨x, -, ⟨a, ha⟩, b, hb⟩ := isPreconnected_closed_iff.mp
      (isPreconnected_univ (α := X.X)) _ _
      i'.hom.isClosedEmbedding.isClosed_range i''.hom.isClosedEmbedding.isClosed_range hs.ge
      (by simpa using! Set.range_nonempty i'.hom.base)
      (by simpa using! Set.range_nonempty i''.hom.base)
    obtain ⟨z, -⟩ := Scheme.Pullback.exists_preimage_pullback a b (ha.trans hb.symm)
    exact ⟨z⟩
  have e := h1_add_h1_of_union i' i'' hs q' q'' sq
  obtain ⟨e₁, e₂⟩ := one_le_finrank Z
  refine ⟨by omega, fun h => ?_⟩
  have hπ : IsIso Z.π := e₂ (by omega)
  refine ⟨SFT.Hom.mk (inv Z.π ≫ q'.hom) ?_, SFT.Hom.mk (inv Z.π ≫ q''.hom) ?_, ?_⟩
  · rw [Category.assoc, q'.over]; exact IsIso.inv_hom_id _
  · rw [Category.assoc, q''.over]; exact IsIso.inv_hom_id _
  · exact sq.of_iso (asIso Z.π) (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      (by simp) (by simp)

/-- The union `X'` of some of the components of `X`, if it is connected, is a reduced connected
proper curve with the corresponding normalizations. -/
private lemma exists_union' [Fintype V] [IsProper X.π] (hd : topologicalKrullDim X.X = 1)
    (hν : IsNormalization ν) {W : Type} [Fintype W] [Nonempty W] (S : W → V)
    (hS : Function.Injective S) (hW : _root_.IsConnected (⋃ w, Set.range (ν (S w)).hom.base)) :
    ∃ (X' : SchFT κ) (i' : X' ⟶ X) (ν' : ∀ w, (C (S w)).toSFT ⟶ X'), IsClosedImmersion i'.hom ∧
      IsReduced X'.X ∧ (∀ w, ν' w ≫ i' = ν (S w)) ∧
      Set.range i'.hom.base = ⋃ w, Set.range (ν (S w)).hom.base ∧ ConnectedSpace X'.X ∧
      IsProper X'.π ∧ topologicalKrullDim X'.X = 1 ∧
      IsNormalization (C := fun w => C (S w)) ν' := by
  obtain ⟨X', i', ν', hi, hr, hc, hs, hR⟩ := exists_union hν S
  have hN := hν.of_isClosedImmersion hd i' S hS ν' hc hs
  have hf := hN.finite (Classical.arbitrary W)
  refine ⟨X', i', ν', hi, hr, hc, hR, ?_, ?_, ?_, hN⟩
  · have e := i'.hom.isClosedEmbedding.isEmbedding.toHomeomorph
    have := isConnected_iff_connectedSpace.mp (hR ▸ hW)
    exact e.symm.surjective.connectedSpace e.symm.continuous
  · rw [← i'.over]; infer_instance
  · exact le_antisymm (hd ▸ i'.hom.isClosedEmbedding.isInducing.topologicalKrullDim_le)
      (one_le_krullDim (ν' (Classical.arbitrary W)))

/-- **A component that can be removed.** If `h¹(𝒪_X) = Σ_v h¹(𝒪_{C_v})` and `X` has more than one
component, then `X` is the union of some `C_{v₀}` and the union `X'` of the other components; they
meet in one reduced rational point, and `X'` satisfies the same hypotheses. -/
private lemma exists_removable [IsAlgClosed κ] [Fintype V] [DecidableEq V] [Nontrivial V]
    [IsProper X.π] [IsReduced X.X] [ConnectedSpace X.X] (hd : topologicalKrullDim X.X = 1)
    (hν : IsNormalization ν) (hh : h1 X = ∑ v, h1 (C v).toSFT) :
    ∃ (v₀ : V) (X' : SchFT κ) (i' : X' ⟶ X) (ν' : ∀ v : {v // v ≠ v₀}, (C v).toSFT ⟶ X')
      (p' : PicCore.star κ ⟶ X') (p : PicCore.star κ ⟶ (C v₀).toSFT),
      IsClosedImmersion i'.hom ∧ IsClosedImmersion (ν v₀).hom ∧ (∀ v, ν' v ≫ i' = ν v) ∧
      Set.range i'.hom.base ∪ Set.range (ν v₀).hom.base = Set.univ ∧
      IsPullback p'.hom p.hom i'.hom (ν v₀).hom ∧
      IsReduced X'.X ∧ ConnectedSpace X'.X ∧ IsProper X'.π ∧ topologicalKrullDim X'.X = 1 ∧
      IsNormalization (C := fun v : {v // v ≠ v₀} => C v) ν' ∧
      h1 X' = ∑ v : {v // v ≠ v₀}, h1 (C v).toSFT := by
  obtain ⟨v₀, hv₀⟩ := exists_isConnected hν
  obtain ⟨w₀, hw₀⟩ := exists_ne v₀
  have : Nonempty {v // v ≠ v₀} := ⟨⟨w₀, hw₀⟩⟩
  -- `X'` is the union of the other components, and `X''` the component `v₀`.
  obtain ⟨X', i', ν', hi', hr', hc', hR', hcon', hp', hd', hN'⟩ :=
    exists_union' hd hν (fun v : {v // v ≠ v₀} => v.1) Subtype.val_injective hv₀
  obtain ⟨X'', i'', ν'', hi'', hr'', hc'', hR'', hcon'', hp'', hd'', hN''⟩ :=
    exists_union' hd hν (fun _ : Unit => v₀) (fun _ _ _ => rfl) (by
      rw [Set.iUnion_const]; exact isConnected_comp ν v₀)
  rw [Set.iUnion_const] at hR''
  have hu : Set.range i'.hom.base ∪ Set.range i''.hom.base = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨v, y, rfl⟩ := hν.surjective x
    by_cases hv : v = v₀
    · subst hv
      exact Or.inr (hR'' ▸ ⟨y, rfl⟩)
    · exact Or.inl (hR' ▸ Set.mem_iUnion.mpr ⟨⟨v, hv⟩, y, rfl⟩)
  obtain ⟨U, hU, -, hdis⟩ := hν.birational
  obtain ⟨e₁, e₂⟩ := h1_add_h1_le hd hU i' i'' hu fun a b hab ha => by
    obtain ⟨⟨v, hv⟩, y, hy⟩ := Set.mem_iUnion.mp (hR' ▸ Set.mem_range_self a)
    obtain ⟨y', hy'⟩ : i''.hom.base b ∈ Set.range (ν v₀).hom.base := hR'' ▸ Set.mem_range_self b
    exact hv (hdis v v₀ y y' (hy.trans (hab.trans hy'.symm)) (hy ▸ ha))
  have e₃ := sum_h1_le hd' ν' hN'
  have e₄ := sum_h1_le hd'' ν'' hN''
  have e₅ : ∑ v, h1 (C v).toSFT = h1 (C v₀).toSFT + ∑ v : {v // v ≠ v₀}, h1 (C v).toSFT :=
    Fintype.sum_eq_add_sum_subtype_ne (fun v => h1 (C v).toSFT) v₀
  rw [Fintype.sum_unique] at e₄
  obtain ⟨p', p'', sq⟩ := e₂ (by omega)
  have hiso : IsIso (ν'' ()) := isIso_of_h1_eq hd'' (ν'' ()) hN'' (by omega)
  have hc₀ : (ν'' ()).hom ≫ i''.hom = (ν v₀).hom := congrArg SFT.Hom.hom (hc'' ())
  refine ⟨v₀, X', i', ν', p', p'' ≫ inv (ν'' ()), hi', ?_, hc', hR'' ▸ hu, ?_, hr', hcon', hp',
    hd', hN', by omega⟩
  · rw [← hc₀]; infer_instance
  · refine sq.of_iso (Iso.refl _) (Iso.refl _) (asIso (inv (ν'' ())).hom) (Iso.refl _)
      (by simp) (by simp) (by simp) ?_
    simp [← hc₀]

/-- **A reduced curve with `h¹(𝒪_X) = Σ_v h¹(𝒪_{C_v})` is a tree of smooth curves.** Here `X` is a
reduced connected proper curve over an algebraically closed field `κ`, and `ν_v : C_v → X` are the
normalizations of its components.

Proof. Remove a component `C_{v₀}` whose complement in the graph of components is connected, and
let `X'` be the union of the others and `X''` the image of `C_{v₀}`. By `h1_add_h1_of_union` and
N2a (`sum_h1_le`), `h¹(𝒪_X) = h¹(𝒪_{X'}) + h¹(𝒪_{X''}) + dim Γ(X' ∩ X'') − 1 ≥ Σ_v h¹(𝒪_{C_v})`.
Equality holds, so `X' ∩ X''` is one reduced point, `X'` satisfies the hypotheses again, and
`C_{v₀} → X''` is an isomorphism (`isIso_of_h1_eq`). -/
theorem isTree [IsAlgClosed κ] [Fintype V] [IsProper X.π] [IsReduced X.X] [ConnectedSpace X.X]
    (hd : topologicalKrullDim X.X = 1) (hν : IsNormalization ν)
    (hh : h1 X = ∑ v, h1 (C v).toSFT) : IsTree X V C ν := by
  classical
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing X V with
  | _ n ih =>
    rcases subsingleton_or_nontrivial V with hV | hV
    · obtain ⟨v₀, -⟩ := hν.surjective (Classical.arbitrary X.X)
      have hc : Function.Injective fun _ : Unit => v₀ := fun _ _ _ => rfl
      have : IsClosedImmersion (𝟙 X : X ⟶ X).hom := inferInstanceAs (IsClosedImmersion (𝟙 X.X))
      have hN := hν.of_isClosedImmersion hd (𝟙 X) _ hc (fun _ => ν v₀)
        (fun _ => Category.comp_id _) fun x => by
          obtain ⟨v, y, hy⟩ := hν.surjective x
          obtain rfl := Subsingleton.elim v v₀
          exact ⟨(), y, hy⟩
      refine .single v₀ (fun v => Subsingleton.elim v v₀) (isIso_of_h1_eq hd (ν v₀) hN ?_)
      rw [hh, Fintype.sum_eq_single v₀ fun v hv => absurd (Subsingleton.elim v v₀) hv]
    · obtain ⟨v₀, X', i', ν', p', p, hi', hi, hc, hu, sq, hr, hcon, hp', hd', hN, hh'⟩ :=
        exists_removable hd hν hh
      exact .union v₀ i' ν' p' p
        (ih _ (hn ▸ Fintype.card_subtype_lt (x := v₀) (by simp)) hd' hN hh' rfl)
        inferInstance hc hi' hi hu sq

/-- An automorphism `α` of a tree of smooth curves with `ν_v ≫ α = ν_v` maps every other component
to a component different from `C_v`. -/
theorem exists_comp_eq_of_comp_eq (h : IsTree X V C ν) (hd : topologicalKrullDim X.X = 1)
    (hν : IsNormalization ν) (α : X ⟶ X) [IsIso α] {v w : V} (hα : ν v ≫ α = ν v) (hw : w ≠ v) :
    ∃ w', w' ≠ v ∧ ∃ β : (C w).toSFT ⟶ (C w').toSFT, ν w ≫ α = β ≫ ν w' := by
  obtain ⟨w', z, hz⟩ := hν.surjective ((ν w ≫ α).hom.base (genericPoint (C w).toSFT.X))
  have := h.isClosedImmersion w'
  obtain ⟨β, hβ⟩ := SFT.exists_lift_of_reduced (ν w ≫ α) (ν w') (by
    rintro _ ⟨y, rfl⟩
    exact ((genericPoint_specializes y).map (ν w ≫ α).hom.continuous).mem_closed
      (ν w').hom.isClosedEmbedding.isClosed_range ⟨z, hz⟩)
  refine ⟨w', ?_, β, hβ.symm⟩
  rintro rfl
  obtain ⟨U, hU, -, hdis⟩ := hν.birational
  have := hν.finite w
  have hinj : Function.Injective α.hom.base := α.hom.homeomorph.injective
  refine hw (hdis w w' (genericPoint _) z (hinj ?_) (nonempty_preimage hd hU (ν w)))
  have e : (ν w' ≫ α).hom.base z = (ν w').hom.base z := by rw [hα]
  exact hz.symm.trans e.symm

end SectionConjecture.ReducedCurve
