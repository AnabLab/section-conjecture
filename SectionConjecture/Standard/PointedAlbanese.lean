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

/-- Abelian varieties are reduced, so maps to `E` lift through `C`. -/
lemma IsAbPart.factor {C E B : AGp (Sp k)} {i : C ⟶ E} (h : IsAbPart i) (hB : B.AbVar)
    (φ : B ⟶ E) : ∃ φ' : B ⟶ C, φ' ≫ i = φ := by
  have := h.closed
  have := h.surj
  have := hB.smooth
  have : IsReduced B.alg.X := Smooth.isReduced B.alg.π
  have : IsIso (pullback.fst φ.alg.hom i.alg.hom) :=
    isIso_of_isClosedImmersion_of_surjective _
  let l := inv (pullback.fst φ.alg.hom i.alg.hom) ≫ pullback.snd φ.alg.hom i.alg.hom
  have hl : l ≫ i.alg.hom = φ.alg.hom := by
    dsimp only [l]
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  let q : B.alg ⟶ C.alg := ⟨l, by rw [← i.alg.over, ← Category.assoc, hl, φ.alg.over]⟩
  have hq : q ≫ i.alg = φ.alg := SFT.Hom.ext hl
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
