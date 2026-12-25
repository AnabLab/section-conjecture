import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Image
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.IsogenyProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Rigid
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.DescProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.HopProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Projective
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Rep
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Tangent
import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Instance
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Representation
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced

/-!
# Albanese morphisms from the dual of the abelian part of Pic⁰

For a pointed variety with a represented Pic⁰, the dual of its abelian
part has the Albanese universal property. This supplies the factorization
in Milne, *Jacobian Varieties*, Proposition 6.1 for curves of positive
genus, and the same proof includes genus zero. The argument also allows
nonreduced Picard schemes in positive characteristic.
-/

namespace SectionConjecture.JacobianExistence
open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.AGp
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

variable {k K : Type} [Field k] [Field K]

/-- An abelian subvariety with the same underlying space. -/
structure IsAbPart {C E : AGp (Sp k)} (i : C ⟶ E) : Prop where
  ab : C.AbVar
  closed : IsClosedImmersion i.alg.hom
  surj : Surjective i.alg.hom

/-- A proper geometrically connected group has a surjective abelian subvariety. -/
lemma exists_abPart (E : AGp (Sp k)) [IsProper E.alg.π] [GeometricallyConnected E.alg.π] :
    ∃ (C : AGp (Sp k)) (i : C ⟶ E), IsAbPart i := by
  obtain ⟨Q, f, hQ, hf, hinj⟩ := exists_av_quotient E
  obtain ⟨n, g, hn, -, hgf⟩ := IsogenyTheory.quasiInv hf
  obtain ⟨C, q, i, hqi, hC, -, -, hi⟩ := IsogenyTheory.image hQ g
  -- g is surjective: f is injective and g ≫ f = n • 𝟙 Q is surjective
  have hg : Surjective g.alg.hom := by
    have hs : Surjective (g ≫ f).alg.hom := by
      rw [hgf]; exact (DualTheory.mul hQ n hn).surj
    refine ⟨fun y => ?_⟩
    obtain ⟨z, hz⟩ := hs.surj (f.alg.hom y)
    exact ⟨z, f.alg.hom.injective (by simpa [comp_alg, SFT.comp_hom] using hz)⟩
  refine ⟨C, i, hC, hi, ?_⟩
  rw [← hqi, comp_alg, SFT.comp_hom] at hg
  exact Surjective.of_comp q.alg.hom i.alg.hom

/-- The abelian part remains an abelian part after any field extension. -/
lemma IsAbPart.base {C E : AGp (Sp k)} {i : C ⟶ E} (h : IsAbPart i) {u : Sp K ⟶ Sp k}
    {C' E' : AGp (Sp K)} (a : Cart u C' C) (b : Cart u E' E) : IsAbPart (a.liftMap b i) where
  ab := h.ab.of_cart a
  closed := MorphismProperty.of_isPullback (a.comm_liftMap b i).alg.pb h.closed
  surj := MorphismProperty.of_isPullback (a.comm_liftMap b i).alg.pb h.surj

/-- A map from a reduced scheme to a group factors through its abelian part. -/
lemma IsAbPart.exists_alg_lift {C D : AGp (Sp k)} {i : C ⟶ D} (hi : IsAbPart i)
    {Z : SchFT k} [IsReduced Z.X] (φ : Z ⟶ D.alg) : ∃ a : Z ⟶ C.alg, a ≫ i.alg = φ := by
  have := hi.closed
  have := hi.surj
  have : IsIso (pullback.fst φ.hom i.alg.hom) :=
    isIso_of_isClosedImmersion_of_surjective _
  let l := inv (pullback.fst φ.hom i.alg.hom) ≫ pullback.snd φ.hom i.alg.hom
  have hl : l ≫ i.alg.hom = φ.hom := by
    dsimp only [l]
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  exact ⟨⟨l, by rw [← i.alg.over, ← Category.assoc, hl, φ.over]⟩, SFT.Hom.ext hl⟩

/-- Abelian varieties are reduced, so maps to `E` lift through `C`. -/
lemma IsAbPart.factor {C E B : AGp (Sp k)} {i : C ⟶ E} (h : IsAbPart i) (hB : B.AbVar)
    (φ : B ⟶ E) : ∃ φ' : B ⟶ C, φ' ≫ i = φ := by
  have := h.closed
  have := hB.smooth
  have : IsReduced B.alg.X := Smooth.isReduced B.alg.π
  obtain ⟨q, hq⟩ := h.exists_alg_lift φ.alg
  have hadd : B.IsAdditive C q :=
    IsAdditive.of_comp q i.alg (alg_isAdditive i) (by rw [hq]; exact alg_isAdditive φ)
  exact ⟨B.ofAlg C q hadd, alg_injective (by erw [comp_alg, ofAlg_alg, hq])⟩

/-- Maps with values in the abelian part are determined after inclusion. -/
lemma IsAbPart.cancel {C E B : AGp (Sp k)} {i : C ⟶ E} (h : IsAbPart i) {a b : B ⟶ C}
    (e : a ≫ i = b ≫ i) : a = b := by
  have := h.closed
  apply alg_injective
  apply SFT.Hom.ext
  apply (cancel_mono i.alg.hom).mp
  have := congrArg (fun f => f.alg.hom) e
  simpa only [comp_alg, SFT.comp_hom] using this

attribute [local implicit_reducible] SFT.prod SFT.baseChange
variable {X Y Z : SchFT k}

private noncomputable def swapLines : Lines X (PicCore.over Y) →+ Lines Y (PicCore.over X) :=
  (pullbackSymmetry Y.π X.π).hom.picMap

private lemma swap_swap' (L : Lines X (PicCore.over Y)) : swapLines (swapLines L) = L := by
  change (pullbackSymmetry X.π Y.π).hom.picMap ((pullbackSymmetry Y.π X.π).hom.picMap L) = L
  rw [Scheme.Hom.picMap_picMap, show (pullbackSymmetry X.π Y.π).hom ≫
    (pullbackSymmetry Y.π X.π).hom = 𝟙 _ from pullback.hom_ext (by simp) (by simp)]
  simp

private lemma swap_specialize (g : Z ⟶ Y) (L : Lines X (PicCore.over Y)) :
    swapLines (specializeLine X (toOver g) L) = restrictLine g (swapLines L) := by
  simp only [swapLines, specializeLine, restrictLine, Scheme.Hom.picMap_picMap]
  congr 2
  exact pullback.hom_ext (by simp; erw [changeParam_fst, restrictObj_snd]; simp)
    (by simp; erw [changeParam_snd, restrictObj_fst]; simp)

private lemma swap_restrict (g : Z ⟶ X) (L : Lines X (PicCore.over Y)) :
    swapLines (restrictLine g L) = specializeLine Y (toOver g) (swapLines L) := by
  rw [← swap_swap' (specializeLine Y (toOver g) (swapLines L)), swap_specialize, swap_swap']

private lemma atBase_swap (y : star k ⟶ Y) (L : Lines X (PicCore.over Y)) :
    atBase y (swapLines L) = atRat y L := by
  simp only [atBase, swapLines, atRat, fiber, Scheme.Hom.picMap_picMap]
  congr 2
  exact pullback.hom_ext (by simp; erw [sliceLeft_snd, fiberObj_fst]; rfl)
    (by simp; erw [sliceLeft_fst, fiberObj_snd]; rfl)

private lemma atRat_swap (x : star k ⟶ X) (L : Lines X (PicCore.over Y)) :
    atRat x (swapLines L) = atBase x L := by rw [← atBase_swap, swap_swap']

private lemma specialize_point_eq_zero (y : star k ⟶ Y) (L : Lines X (PicCore.over Y)) :
    specializeLine X (toOver y) L = 0 ↔ atRat y L = 0 := by
  rw [← fiberEquiv_specialize]
  exact (EmbeddingLike.map_eq_zero_iff (f := fiberEquiv (.id X))).symm

private lemma biSwap_eq {A D : AGp (Sp k)} (P : Bi A D) :
    P.swap = swapLines (X := A.alg) (Y := D.alg) P := by
  apply Bi.ext
  intro W s y x
  rw [Bi.eval_swap, Bi.eval, Bi.eval, swapLines, Scheme.Hom.picMap_picMap,
    Sec.hom_tup, Sec.hom_tup]
  exact congrArg (fun f => Scheme.Hom.picMap f P) (pullback.hom_ext
    (by simp; erw [pullback.lift_fst, pullback.lift_snd])
    (by simp; erw [pullback.lift_snd, pullback.lift_fst]))

private lemma biPull_left {A B D : AGp (Sp k)} (P : Bi A D) (f : B ⟶ A) :
    P.pull f (𝟙 _) = restrictLine f.alg (T := PicCore.over D.alg) P := by
  have e : P.pull f (𝟙 _) = (P.swap.pull (𝟙 _) f).swap := by
    apply Bi.ext; intros; simp only [Bi.eval_pull, Bi.eval_swap]
  rw [e, biSwap_eq, Bi.pull_right, swap_specialize, biSwap_eq, swap_swap']

variable {x : star k ⟶ X} {D : AGp (Sp k)} {P : Lines X (PicCore.over D.alg)}

private lemma rep_zero (r : RepresentsZero X x D P) :
    specializeLine X (toOver D.zeroHom) P = 0 := by
  have h := map_zero (r.evaluate (PicCore.over (star k)))
  change specializeLine X (secOver D (PicCore.over (star k)) 0) P = 0 at h
  have e : secOver D (PicCore.over (star k)) 0 = toOver D.zeroHom :=
    Over.OverMorphism.ext (Sec.zero_sec_hom.trans (Category.id_comp _))
  rwa [e] at h

private lemma rep_inj (r : RepresentsZero X x D P) {f g : Z ⟶ D.alg}
    (h : specializeLine X (toOver f) P = specializeLine X (toOver g) P) : f = g :=
  SFT.Hom.ext (congrArg Over.Hom.left
    ((r.universal _ (Neutral.specialize r.neutral (toOver g))
      (r.based.specialize (toOver g))).unique h rfl))

private lemma zeroHom_comp {A B : AGp (Sp k)} (f : A ⟶ B) : A.zeroHom ≫ f.alg = B.zeroHom := by
  apply SFT.Hom.ext
  have h := congrArg Sec.hom (map_zero (Sec.map f (s := 𝟙 (Sp k))))
  rw [Sec.map_hom, Sec.zero_sec_hom, Sec.zero_sec_hom, Category.id_comp, Category.id_comp] at h
  exact h

set_option maxHeartbeats 230000 in
private theorem compat_adj {C J A B : AGp (Sp k)} {P₁ : Lines X (PicCore.over C.alg)}
    {Q : Bi C J} {R : Bi A B} (b : X ⟶ J.alg)
    (hb : specializeLine C.alg (toOver b) Q = swapLines P₁)
    (ψ : J ⟶ A) (χ : B ⟶ C) (h : R.swap.pull (𝟙 _) ψ = Q.pull χ (𝟙 _)) :
    specializeLine B.alg (toOver (b ≫ ψ.alg)) R.swap =
        swapLines (specializeLine X (toOver χ.alg) P₁) := by
  have e := (specializeLine_specializeLine (toOver b) (toOver ψ.alg) R.swap).symm
  refine e.trans ?_
  have h' := (R.swap.pull_right ψ).symm
  have h₂ : specializeLine B.alg (toOver ψ.alg) R.swap = restrictLine (T := PicCore.over J.alg) χ.alg Q := by
    exact h'.trans (h.trans (biPull_left Q χ))
  rw [h₂, specialize_restrict, hb, swap_specialize]

set_option maxHeartbeats 220000 in
private theorem pointed_map [GeometricallyConnected X.π] {E C J : AGp (Sp k)}
    {P : Lines X (PicCore.over E.alg)} (r : RepresentsZero X x E P) {i : C ⟶ E}
    {Q : Bi C J} (q : IsDual C J Q) :
    ∃ b : X ⟶ J.alg, x ≫ b = J.zeroHom ∧
      specializeLine C.alg (toOver b) Q =
        swapLines (specializeLine X (toOver i.alg) P) := by
  let P₁ : Lines X (PicCore.over C.alg) := specializeLine X (toOver i.alg) P
  have hb₁ : Based X x P₁ := r.based.specialize _
  have h0 : atRat C.zeroHom P₁ = 0 := by
    dsimp only [P₁]
    rw [atRat_specialize, zeroHom_comp]
    exact (specialize_point_eq_zero _ _).mp (rep_zero r)
  have hx0 : atRat x (swapLines P₁) = 0 := (atRat_swap x P₁).trans hb₁
  obtain ⟨b', hb', -⟩ := q.rep.universal (T := PicCore.over X) (swapLines P₁)
    (neutral_of_conn (y := x) hx0) ((atBase_swap C.zeroHom P₁).trans h0)
  let b : X ⟶ J.alg := ⟨b'.left, Over.w b'⟩
  have hb : specializeLine C.alg (toOver b) Q = swapLines P₁ := hb'
  refine ⟨b, ?_, hb⟩
  · apply rep_inj q.rep
    change specializeLine C.alg (toOver x ≫ toOver b) Q = _
    rw [← specializeLine_specializeLine, hb, (specialize_point_eq_zero x (swapLines P₁)).mpr hx0]
    exact (rep_zero q.rep).symm

set_option maxHeartbeats 400000 in
private theorem compat_key {C J A B : AGp (Sp k)} {P₁ : Lines X (PicCore.over C.alg)}
    {Q : Bi C J} {R : Bi A B} (d : IsDual A B R) (b : X ⟶ J.alg) (f : X ⟶ A.alg)
    (hb : specializeLine C.alg (toOver b) Q = swapLines P₁)
    (ψ : J ⟶ A) (χ : B ⟶ C) (h : R.swap.pull (𝟙 _) ψ = Q.pull χ (𝟙 _)) :
      b ≫ ψ.alg = f ↔ specializeLine X (toOver χ.alg) P₁ = restrictLine (T := PicCore.over B.alg) f R := by
  have e₁ := compat_adj (R := R) b hb ψ χ h
  have e₂ : specializeLine B.alg (toOver f) R.swap = swapLines (restrictLine (T := PicCore.over B.alg) f R) := by
      rw [swap_restrict, biSwap_eq]
  constructor
  · intro w
    have he := e₁.symm.trans ((congrArg (fun g : X ⟶ A.alg => specializeLine B.alg (toOver g) R.swap) w).trans e₂)
    simpa only [swap_swap'] using congrArg swapLines he
  · intro w
    exact rep_inj d.swap.rep (e₁.trans ((congrArg swapLines w).trans e₂.symm))

set_option maxHeartbeats 400000 in
/-- The pointed Albanese property by duality (cf. Milne, *Jacobian Varieties*, Prop. 6.1).
If `E` represents Pic⁰ of `(X,x)` and `C ⊂ E` is its abelian part, the dual of `C`
is the Albanese variety of `(X,x)`. Its map classifies the transposed restriction
of the universal family. -/
theorem pointed_albanese_with_family [GeometricallyConnected X.π] {E C J : AGp (Sp k)}
    {P : Lines X (PicCore.over E.alg)} (r : RepresentsZero X x E P) {i : C ⟶ E} (hi : IsAbPart i)
    {Q : Bi C J} (q : IsDual C J Q) :
    ∃ b : X ⟶ J.alg, x ≫ b = J.zeroHom ∧
      specializeLine C.alg (toOver b) Q =
        (pullbackSymmetry C.alg.π X.π).hom.picMap (specializeLine X (toOver i.alg) P) ∧
      ∀ A : AGp (Sp k), A.AbVar →
        ∀ f : X ⟶ A.alg, x ≫ f = A.zeroHom → ∃! ψ : J ⟶ A, b ≫ ψ.alg = f := by
  obtain ⟨b, hb0, hb⟩ := pointed_map r (i := i) q
  let P₁ : Lines X (PicCore.over C.alg) := specializeLine X (toOver i.alg) P
  refine ⟨b, hb0, hb, ?_⟩
  intro A hA f hf
  obtain ⟨B, R, d⟩ := DualTheory.exists_dual hA
  -- `ψ` and `χ` adjoint: `ψ` factors `f` iff `χ` pulls `P₁` to `f^* R`.
  obtain ⟨φ, hφ⟩ := d.rep.exists_compatible r hf
  obtain ⟨χ, rfl⟩ := hi.factor d.right φ
  have hχ : specializeLine X (toOver χ.alg) P₁ = restrictLine (T := PicCore.over B.alg) f R := by
    rw [Compatible, comp_alg] at hφ
    exact (specializeLine_specializeLine (toOver χ.alg) (toOver i.alg) P).trans hφ
  obtain ⟨ψ, hψ, -⟩ := d.swap.adjoint q χ
  refine ⟨ψ, (compat_key d b f hb ψ χ hψ).mpr hχ, fun ψ' hψ' => ?_⟩
  obtain ⟨χ', hχ', -⟩ := q.swap.adjoint d ψ'
  have hadj : R.swap.pull (𝟙 _) ψ' = Q.pull χ' (𝟙 _) := by
    apply Bi.ext
    intro W s y z
    have := congrArg (fun F : Bi J B => F.eval z y) hχ'
    simpa only [Bi.eval_pull, Bi.eval_swap] using this.symm
  have e : χ' = χ := by
    apply hi.cancel
    apply r.hom_ext
    rw [comp_alg, comp_alg]
    exact (specializeLine_specializeLine (toOver χ'.alg) (toOver i.alg) P).symm.trans
      ((((compat_key d b f hb ψ' χ' hadj).mp hψ').trans hχ.symm).trans (specializeLine_specializeLine (toOver χ.alg) (toOver i.alg) P))
  subst e
  apply d.swap.rep.hom_ext
  rw [← Bi.pull_right, ← Bi.pull_right, hadj, hψ]

/-- The pointed Albanese property by duality (cf. Milne, *Jacobian Varieties*, Prop. 6.1).
If `E` represents Pic⁰ of `(X,x)` and `C ⊂ E` is its abelian part, the dual of `C`
is the Albanese variety of `(X,x)`. -/
theorem pointed_albanese [GeometricallyConnected X.π] {E C J : AGp (Sp k)}
    {P : Lines X (PicCore.over E.alg)} (r : RepresentsZero X x E P) {i : C ⟶ E} (hi : IsAbPart i)
    {Q : Bi C J} (q : IsDual C J Q) :
    ∃ b : X ⟶ J.alg, x ≫ b = J.zeroHom ∧ ∀ A : AGp (Sp k), A.AbVar →
      ∀ f : X ⟶ A.alg, x ≫ f = A.zeroHom → ∃! ψ : J ⟶ A, b ≫ ψ.alg = f := by
  obtain ⟨b, hb, _, hfac⟩ := pointed_albanese_with_family r hi q
  exact ⟨b, hb, hfac⟩

section AbelMap

/-- If the inclusion of the abelian part has a section as a morphism of schemes, it is an
isomorphism, so the group is an abelian variety. -/
private theorem IsAbPart.abVar_of_section {C D : AGp (Sp k)} [IsProper D.alg.π]
    [GeometricallyConnected D.alg.π] {i : C ⟶ D} (hi : IsAbPart i) (s : D.alg ⟶ C.alg)
    (hs : s ≫ i.alg = 𝟙 D.alg) : D.AbVar := by
  have := hi.closed
  have hs' : s.hom ≫ i.alg.hom = 𝟙 D.alg.X := by
    have h := congrArg SFT.Hom.hom hs
    rwa [SFT.comp_hom, SFT.id_hom] at h
  have hinv : i.alg.hom ≫ s.hom = 𝟙 C.alg.X := by
    apply (cancel_mono i.alg.hom).mp
    rw [Category.assoc, hs', Category.comp_id, Category.id_comp]
  have : IsIso i.alg.hom := ⟨⟨s.hom, hinv, hs'⟩⟩
  have := hi.ab.smooth
  have e : inv i.alg.hom ≫ C.alg.π = D.alg.π :=
    (IsIso.inv_comp_eq _).mpr i.alg.over.symm
  have hsm : Smooth D.alg.π := by
    rw [← e]
    infer_instance
  exact { toGood := ⟨hsm, inferInstance⟩, projective := proper_projective D }

/-- Let `D` with the family `P` represent `Pic⁰` of a smooth pointed scheme `(Y, q)`, and let
`α : Y → D` be a pointed map. If `P` is the restriction along `α` of a family `R` on `D × D`
that is algebraically trivial on the fibres and trivial along zero, then `D` is an abelian
variety.

Let `i : C → D` be the abelian part and `J` the dual of `C`. The map `α` factors as `i ∘ a`,
since `Y` is reduced. Pullback along `a` is a homomorphism `ψ : J → D`, and the restriction of
`R` along `i` is classified by a map `θ : D → J`. Then `ψ ∘ θ` classifies the restriction of `R`
along `α`, which is `P`, so `ψ ∘ θ = 1`. As `ψ` factors through `i`, the closed immersion `i`
has a section. -/
theorem abVar_of_restrictLine_eq {Y : SchFT k} [Smooth Y.π] {q : star k ⟶ Y}
    {D : AGp (Sp k)} [IsProper D.alg.π] [GeometricallyConnected D.alg.π]
    {P : Lines Y (PicCore.over D.alg)} (r : RepresentsZero Y q D P)
    {α : Y ⟶ D.alg} (hα : q ≫ α = D.zeroHom)
    {R : Lines D.alg (PicCore.over D.alg)} (hb : PicCore.Based D.alg D.zeroHom R)
    (hn : PicCore.Neutral D.alg R) (h : restrictLine α R = P) : D.AbVar := by
  obtain ⟨C, i, hi⟩ := exists_abPart D
  -- `Y` is reduced, so `α` factors through the abelian part.
  have : IsReduced Y.X := Smooth.isReduced Y.π
  obtain ⟨a, ha⟩ := hi.exists_alg_lift α
  have ha₀ : q ≫ a = C.zeroHom := by
    have := hi.closed
    have e : (q ≫ a) ≫ i.alg = C.zeroHom ≫ i.alg := by
      rw [Category.assoc, ha, hα, zeroHom_comp]
    have e' := congrArg SFT.Hom.hom e
    apply SFT.Hom.ext
    apply (cancel_mono i.alg.hom).mp
    simpa only [SFT.comp_hom] using e'
  obtain ⟨J, Q, hJ, s⟩ : ∃ (J : AGp (Sp k)) (Q : Lines C.alg (PicCore.over J.alg)),
      J.AbVar ∧ RepresentsZero C.alg C.zeroHom J Q := by
    obtain ⟨J, Q, d⟩ := DualTheory.exists_dual hi.ab
    exact ⟨J, Q, d.right, d.rep⟩
  -- Pullback along `a` gives `ψ : J ⟶ D`, which factors through `i`.
  obtain ⟨ψ, hψ₀⟩ := s.exists_compatible r ha₀
  have hψ : specializeLine Y (toOver ψ.alg) P = restrictLine a Q := hψ₀
  obtain ⟨ψ', hψ'⟩ := hi.factor hJ ψ
  have hfac : ψ'.alg ≫ i.alg = ψ.alg := by rw [← hψ', comp_alg]
  -- The restriction of `R` along `i` is classified by `θ : D ⟶ J`.
  obtain ⟨θ₀, hθ₀, -⟩ := s.universal (restrictLine i.alg R)
    (PicCore.Neutral.restrict hn i.alg) (PicCore.Based.restrict (zeroHom_comp i) hb)
  let θ : D.alg ⟶ J.alg := ⟨θ₀.left, Over.w θ₀⟩
  have hθ : specializeLine C.alg (toOver θ) Q = restrictLine i.alg R := hθ₀
  -- `θ ≫ ψ` classifies `P`, so it is the identity.
  have hid : θ ≫ ψ.alg = 𝟙 D.alg := by
    apply rep_inj r
    change specializeLine Y (toOver θ ≫ toOver ψ.alg) P = _
    rw [← specializeLine_specializeLine, hψ, specialize_restrict, hθ,
      restrictLine_restrictLine, ha, h]
    exact (specializeLine_id P).symm
  -- Hence `θ ≫ ψ'` is a section of `i`.
  refine hi.abVar_of_section (θ ≫ ψ'.alg) ?_
  rw [Category.assoc, hfac, hid]

/-- Let `D` and `J` be dual abelian varieties. If `θ : D ⟶ J` has a section `φ : J ⟶ D`, then
`φ` is a two-sided inverse of `θ`. Since `D` and `J` have the same dimension, both maps are
isogenies, and their degrees have product one. -/
private theorem comp_eq_id_of_isDual {D J : AGp (Sp k)} {Q : Bi D J} (hQ : IsDual D J Q)
    {θ : D ⟶ J} {φ : J ⟶ D} (h : φ ≫ θ = 𝟙 J) : θ ≫ φ = 𝟙 D := by
  have hdim : J.dim = D.dim := DualTheory.dim hQ
  -- `θ` is surjective, since it has a section
  have hs : Surjective (φ ≫ θ).alg.hom := by
    rw [h, AGp.id_alg, SFT.id_hom]
    infer_instance
  rw [AGp.comp_alg, SFT.comp_hom] at hs
  have hθs : Surjective θ.alg.hom := Surjective.of_comp φ.alg.hom θ.alg.hom
  have hθ : AGp.Isogeny θ :=
    IsogenyTheory.of_surjective hQ.left hQ.right θ hθs hdim.ge
  -- `φ` is finite, since `φ ≫ θ` is finite and `θ` is separated
  have := hθ.finite
  have hf : IsFinite (φ ≫ θ).alg.hom := by
    rw [h, AGp.id_alg, SFT.id_hom]
    infer_instance
  rw [AGp.comp_alg, SFT.comp_hom] at hf
  have hφf : IsFinite φ.alg.hom := IsFinite.of_comp φ.alg.hom θ.alg.hom
  have hφ : AGp.Isogeny φ :=
    IsogenyTheory.of_finite hQ.right hQ.left φ hφf hdim.ge
  -- the degrees multiply to one, so `θ` is an isomorphism
  have hdeg : φ.degree * θ.degree = 1 := by
    rw [← hφ.degree_comp hθ, h]
    exact (AGp.Isogeny.of_isIso (𝟙 J)).isIso_iff.mp inferInstance
  have : IsIso θ := hθ.isIso_iff.mpr (Nat.dvd_one.mp (Dvd.intro_left φ.degree hdeg))
  rw [← cancel_mono θ, Category.assoc, h, Category.comp_id, Category.id_comp]

/-- An abelian variety is its own abelian part. -/
private lemma isAbPart_id {D : AGp (Sp k)} (hD : D.AbVar) : IsAbPart (𝟙 D) := by
  refine ⟨hD, ?_, ?_⟩ <;> rw [AGp.id_alg, SFT.id_hom] <;> infer_instance

/-- Suppose that `α` sends the base point to zero and that, for every dual `J` of `Pic⁰`, the
pointed map `Y ⟶ J` classified by the transposed universal family factors through `α`. Then `α`
has the pointed Albanese property. The factorization `θ : D ⟶ J` has a section by the Albanese
property of `J`, so it is an isomorphism, and the universal property transfers along it. -/
private theorem existsUnique_comp_eq_of_factor {Y : SchFT k} [GeometricallyConnected Y.π]
    {q : star k ⟶ Y} {D : AGp (Sp k)} {P : Lines Y (PicCore.over D.alg)}
    (r : RepresentsZero Y q D P) (hD : D.AbVar) {α : Y ⟶ D.alg} (hα : q ≫ α = D.zeroHom)
    (h : ∀ (J : AGp (Sp k)) (Q : Bi D J), IsDual D J Q → ∀ b : Y ⟶ J.alg, q ≫ b = J.zeroHom →
      specializeLine D.alg (toOver b) Q = (pullbackSymmetry D.alg.π Y.π).hom.picMap P →
        ∃ θ : D ⟶ J, α ≫ θ.alg = b) :
    ∀ A : AGp (Sp k), A.AbVar → ∀ f : Y ⟶ A.alg, q ≫ f = A.zeroHom →
      ∃! ψ : D ⟶ A, α ≫ ψ.alg = f := by
  obtain ⟨J, Q, hQ⟩ := DualTheory.exists_dual hD
  obtain ⟨b, hb0, hb, hfac⟩ := pointed_albanese_with_family r (isAbPart_id hD) hQ
  have hid : specializeLine Y (toOver (𝟙 D : D ⟶ D).alg) P = P := by
    rw [AGp.id_alg]
    exact specializeLine_id _
  have hP := congrArg (pullbackSymmetry D.alg.π Y.π).hom.picMap hid
  obtain ⟨θ, hθ⟩ := h J Q hQ b hb0 (hb.trans hP)
  obtain ⟨φ, hφ, -⟩ := hfac D hD α hα
  have hφ' : b ≫ φ.alg = α := hφ
  -- `φ ≫ θ` and `𝟙 J` both fix `b`, so they agree
  have h₁ : b ≫ (φ ≫ θ).alg = b := by
    rw [AGp.comp_alg, ← Category.assoc, hφ', hθ]
  have h₂ : b ≫ (𝟙 J : J ⟶ J).alg = b := by
    rw [AGp.id_alg, Category.comp_id]
  have hφθ : φ ≫ θ = 𝟙 J := (hfac J hQ.right b hb0).unique h₁ h₂
  have hθφ : θ ≫ φ = 𝟙 D := comp_eq_id_of_isDual hQ hφθ
  -- Transfer the universal property of `b` along `θ`
  intro A hA f hf
  obtain ⟨g, hg, huniq⟩ := hfac A hA f hf
  have hg' : b ≫ g.alg = f := hg
  have hθg : α ≫ (θ ≫ g).alg = f := by
    rw [AGp.comp_alg, ← Category.assoc, hθ, hg']
  refine ⟨θ ≫ g, hθg, fun ψ hψ ↦ ?_⟩
  have hψ' : α ≫ ψ.alg = f := hψ
  have hφψ : b ≫ (φ ≫ ψ).alg = f := by
    rw [AGp.comp_alg, ← Category.assoc, hφ', hψ']
  rw [← huniq (φ ≫ ψ) hφψ, ← Category.assoc, hθφ, Category.id_comp]

/-- The line bundle class on the square of a commutative group scheme associated to `M`,
given by `m^* M - p₁^* M - p₂^* M` for the group law `m`. -/
noncomputable def polarLine (D : AGp (Sp k)) (M : D.alg.X.Pic) :
    Lines D.alg (PicCore.over D.alg) :=
  Scheme.Hom.picMap (X := pullback D.alg.π D.alg.π) D.addHom.hom M -
    (pullback.fst D.alg.π D.alg.π).picMap M - (pullback.snd D.alg.π D.alg.π).picMap M

private lemma eval_polarLine {D : AGp (Sp k)} (M : D.alg.X.Pic) {W : Scheme.{0}}
    {s : W ⟶ Sp k} (x y : Sec D s) :
    Bi.eval (polarLine D M) x y =
      (x + y).hom.picMap M - x.hom.picMap M - y.hom.picMap M := by
  rw [Bi.eval, polarLine, map_sub, map_sub, Scheme.Hom.picMap_picMap,
    Scheme.Hom.picMap_picMap, Scheme.Hom.picMap_picMap, Sec.hom_tup,
    pullback.lift_fst, pullback.lift_snd]
  rfl

private lemma swapLines_polarLine (D : AGp (Sp k)) (M : D.alg.X.Pic) :
    swapLines (polarLine D M) = polarLine D M := by
  rw [← biSwap_eq (A := D) (D := D)]
  apply Bi.ext
  intro W s x y
  rw [Bi.eval_swap, eval_polarLine, eval_polarLine, add_comm y x, sub_right_comm]

private lemma exists_specializeLine_eq_polar {D J : AGp (Sp k)} {Q : Bi D J}
    (hQ : IsDual D J Q) (M : D.alg.X.Pic) :
    ∃ θ : D ⟶ J, specializeLine D.alg (toOver θ.alg) Q = polarLine D M := by
  obtain ⟨θ, hθ⟩ := DualTheory.polar hQ M
  refine ⟨θ, ?_⟩
  rw [← Bi.pull_right]
  apply Bi.ext
  intro W s x y
  rw [Bi.eval_pull, Sec.map_id, hθ, eval_polarLine]

/-- **The pointed Albanese property from a polar family.** Let `D` with the family `P` represent
`Pic⁰` of `(Y, q)`, and let `α : Y ⟶ D` send `q` to zero. If `α` pulls the family
`m^* M - p₁^* M - p₂^* M` of a line bundle class `M` on `D` back to `P`, then `α` has the pointed
Albanese property. The family is symmetric, so for every dual `J` of `D` the homomorphism `D ⟶ J`
that classifies it carries `α` to the pointed map `Y ⟶ J`
(cf. Milne, *Jacobian Varieties*, Proposition 6.1 and Theorem 6.6). -/
theorem pointed_albanese_of_polar {Y : SchFT k} [Smooth Y.π] [GeometricallyConnected Y.π]
    {q : star k ⟶ Y} {D : AGp (Sp k)} [IsProper D.alg.π] [GeometricallyConnected D.alg.π]
    {P : Lines Y (PicCore.over D.alg)} (r : RepresentsZero Y q D P) {α : Y ⟶ D.alg}
    (hα : q ≫ α = D.zeroHom) (M : D.alg.X.Pic)
    (hR : restrictLine α (polarLine D M) = P) :
    ∀ A : AGp (Sp k), A.AbVar → ∀ f : Y ⟶ A.alg, q ≫ f = A.zeroHom →
      ∃! ψ : D ⟶ A, α ≫ ψ.alg = f := by
  let R := polarLine D M
  have hs : swapLines (X := D.alg) (Y := D.alg) R = R := swapLines_polarLine D M
  -- `R` is trivial on `{0} × D`, because `P` is trivial on `{q} × D`
  have hb : Based D.alg D.zeroHom R := by
    rw [based_iff, ← hα, ← atBase_restrict, show restrictLine α R = P from hR]
    exact r.based
  -- By symmetry `R` is trivial on `D × {0}`, so it is algebraically trivial on the fibres
  have h0 : atRat D.zeroHom R = 0 := by
    have h := atRat_swap (X := D.alg) (Y := D.alg) D.zeroHom R
    rw [hs] at h
    exact h.trans hb
  have hn : Neutral D.alg R := neutral_of_conn (y := D.zeroHom) h0
  have hD : D.AbVar := abVar_of_restrictLine_eq r hα hb hn hR
  refine existsUnique_comp_eq_of_factor r hD hα fun J Q hQ b _ hb' ↦ ?_
  have hbP : specializeLine D.alg (toOver b) Q = swapLines P := hb'
  obtain ⟨θ, hθ⟩ : ∃ θ : D ⟶ J, specializeLine D.alg (toOver θ.alg) Q = R :=
    exists_specializeLine_eq_polar hQ M
  -- `α ≫ θ` and `b` classify the same family on `D × Y`
  have h₁ : specializeLine D.alg (toOver (α ≫ θ.alg)) Q = specializeLine D.alg (toOver α) R := by
    rw [← hθ]
    exact (specializeLine_specializeLine (X := D.alg) (toOver α) (toOver θ.alg) Q).symm
  have h₂ : swapLines P = specializeLine D.alg (toOver α) R := by
    rw [← hR, swap_restrict, hs]
  exact ⟨θ, rep_inj hQ.rep (h₁.trans (h₂.symm.trans hbP.symm))⟩

end AbelMap

open scoped CategoryTheory.MonObj

private lemma specialize_constant_swap {C : SchFT k} (y : star k ⟶ X)
    (P₁ : Lines X (PicCore.over C)) :
    specializeLine C (toOver (X.toBase ≫ y)) (swapLines P₁) =
      swapLines (twist X (atBase y P₁)) := by
  simp only [specializeLine, swapLines, twist, atBase, Scheme.Hom.picMap_picMap]
  congr 2
  apply pullback.hom_ext <;>
    simp only [Category.assoc, pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd]
  · erw [changeParam_snd, sliceLeft_fst]
    change pullback.snd C.π X.π ≫ X.π ≫ y.hom =
      (pullbackSymmetry C.π X.π).hom ≫ pullback.snd X.π C.π ≫ C.π ≫ y.hom
    rw [pullbackSymmetry_hom_comp_snd_assoc]
    exact (pullback.condition_assoc _).symm
  · erw [changeParam_fst, sliceLeft_snd]
    simp

private lemma specialize_div {C J : AGp (Sp k)} {Q : Bi C J} (q : IsDual C J Q)
    (a b : PicCore.over X ⟶ PicCore.over J.alg) :
    letI : GrpObj (PicCore.over J.alg) := J.overGrp
    specializeLine C.alg (a / b) Q = specializeLine C.alg a Q - specializeLine C.alg b Q := by
  let : GrpObj (PicCore.over J.alg) := J.overGrp
  let e : Sec J X.π ≃+ Additive (PicCore.over X ⟶ PicCore.over J.alg) := Sec.pushOver
  let f := (q.rep.evaluate (PicCore.over X)).comp e.symm.toAddMonoidHom
  have hf (g : PicCore.over X ⟶ PicCore.over J.alg) :
      f (Additive.ofMul g) = specializeLine C.alg g Q := by
    change specializeLine C.alg ((secOver J (PicCore.over X)) (e.symm (Additive.ofMul g))) Q = _
    congr 2
  rw [← hf (a / b), ← hf a, ← hf b]
  change f (Additive.ofMul a - Additive.ofMul b) = _
  exact map_sub f _ _

/-- The pointed Albanese morphism translates when its defining Picard family is
renormalized at another rational point. This is the change-of-base-point identity
in Milne, *Jacobian Varieties*, §2. -/
theorem pointed_map_translate {C J : AGp (Sp k)} {Q : Bi C J} (q : IsDual C J Q)
    (y : star k ⟶ X) {P₁ P₁' : Lines X (PicCore.over C.alg)} {b b' : X ⟶ J.alg}
    (hb : specializeLine C.alg (toOver b) Q = (pullbackSymmetry C.alg.π X.π).hom.picMap P₁)
    (hb' : specializeLine C.alg (toOver b') Q = (pullbackSymmetry C.alg.π X.π).hom.picMap P₁')
    (hy : y ≫ b' = J.zeroHom)
    (hP : ∃ M : (PicCore.over C.alg).left.Pic, P₁' = P₁ - twist X M) :
    letI : GrpObj (PicCore.over J.alg) := J.overGrp
    toOver b' = toOver b / toOver (X.toBase ≫ y ≫ b) := by
  change specializeLine C.alg (toOver b) Q = swapLines P₁ at hb
  change specializeLine C.alg (toOver b') Q = swapLines P₁' at hb'
  let : GrpObj (PicCore.over J.alg) := J.overGrp
  obtain ⟨M, hM⟩ := hP
  have hyP : atBase y P₁' = 0 := by
    rw [← atRat_swap y P₁']
    apply (specialize_point_eq_zero y _).mp
    rw [← hb', specializeLine_specializeLine,
      show toOver y ≫ toOver b' = toOver (y ≫ b') from rfl, hy]
    exact rep_zero q.rep
  have hM' : atBase y P₁ = M := by
    rw [hM, map_sub, atBase_twist] at hyP
    exact sub_eq_zero.mp hyP
  have hconstant : specializeLine C.alg (toOver (X.toBase ≫ y ≫ b)) Q =
      swapLines (twist X M) := by
    rw [← Category.assoc X.toBase y b,
      show toOver ((X.toBase ≫ y) ≫ b) = toOver (X.toBase ≫ y) ≫ toOver b from rfl,
      ← specializeLine_specializeLine, hb, specialize_constant_swap, hM']
  have he : specializeLine C.alg (toOver b') Q =
      specializeLine C.alg (toOver b / toOver (X.toBase ≫ y ≫ b)) Q := by
    rw [specialize_div q, hb, hb', hconstant, hM, map_sub]
  exact (q.rep.universal _ (Neutral.specialize q.rep.neutral _)
    (q.rep.based.specialize (toOver b'))).unique rfl he.symm

end SectionConjecture.JacobianExistence
