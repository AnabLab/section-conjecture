import SectionConjecture.Standard.CoverSpecialization.ClosedFiber
import OAI.AlgebraicGeometry.Picard.Homomorphisms.Affine
import OAI.NumberTheory.Transcendence.Geo.RET.Spread
import OAI.NumberTheory.Transcendence.Geo.Spread.Models
import OAI.NumberTheory.Transcendence.Proofs.GeometricComparisons
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Finite étale covers of a proper scheme under extension of the base field

Let `k` be a separably closed field, `K` an algebraically closed extension and `X` proper over
`k`. Every finite étale cover of `X_K` is the base change of a finite étale cover of `X`
(Stacks Project, Tag 0A49).

* `Extends b r`: the finite étale cover `r` of the source of `b` is the base change along `b` of
  a finite étale cover of the target.
* `exists_finiteEtale_stage`: finite étale covers descend from the limit of a tower.
* `extends_of_isPurelyInseparable`: the purely inseparable case, by the relative Frobenius.
* `extends_of_isAlgClosed`: the case where `k` is algebraically closed. The cover is defined over
  a finitely generated subalgebra `B` of `K`, which has a `k`-point `t`. Over a valuation ring of
  `K` which dominates `t`, the cover and its specialization at `t` have the same closed fibre,
  so they agree.
-/

namespace SectionConjecture.Standard.CoverSpecialization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence (StrictHenselian)

/-- The cover `r : P ⟶ X'` extends along `b : X' ⟶ X`: it is the base change of a finite étale
cover of `X`. -/
def Extends {X X' P : Scheme.{0}} (b : X' ⟶ X) (r : P ⟶ X') : Prop :=
  ∃ (Y : Scheme.{0}) (q : Y ⟶ X) (_ : IsFinite q) (_ : Etale q) (j : P ⟶ Y), IsPullback j r q b

/-- Extending along a composite, in two steps. -/
theorem Extends.trans {X X' X'' P Y : Scheme.{0}} {b : X' ⟶ X} {c : X'' ⟶ X'} {r : P ⟶ X''}
    {q : Y ⟶ X'} {j : P ⟶ Y} (h : IsPullback j r q c) (hq : Extends b q) :
    Extends (c ≫ b) r := by
  obtain ⟨Z, p, h₁, h₂, l, hl⟩ := hq
  exact ⟨Z, p, h₁, h₂, j ≫ l, h.paste_horiz hl⟩

section Tower

open OAI.NumberTheory.Transcendence.Spread OAI.NumberTheory.Transcendence

attribute [local instance] spreads_finite

/-- Finite étale covers of the limit of a tower descend to a finite stage. -/
theorem exists_finiteEtale_stage {I : Type} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    (X : Tower (WithTop I)) [X.Good] {P : Scheme.{0}} (r : P ⟶ X.obj ⊤) [IsFinite r] [Etale r] :
    ∃ c : I, Extends (X.map (le_top (a := (c : WithTop I)))) r := by
  have : BasicFacts.{0} := .assembled
  let S : SFT (X.obj ⊤) := { X := P, π := r, sft := { } }
  have hfp : IsFP S.π := show IsFP r from { }
  have hs : Spreads (@IsFinite.{0} ⊓ @Etale.{0} : MorphismProperty Scheme.{0}) :=
    ⟨fun hf hl hp ↦ (hf.spread _ hl hp.1).and (hf.spread _ hl hp.2)⟩
  obtain ⟨c, Y, hY, ⟨e⟩⟩ := (sft_descends X S hfp
    (@IsFinite.{0} ⊓ @Etale.{0} : MorphismProperty Scheme.{0})
    ⟨‹IsFinite r›, ‹Etale r›⟩).exists
  refine ⟨c, Y.X, Y.π, hY.1, hY.2, e.hom.hom ≫ pullback.fst _ _, ?_⟩
  refine .of_iso (IsPullback.of_hasPullback Y.π (X.map le_top))
    ((SFT.forget _).mapIso e).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp)
    (by simp)
  · exact (SFT.inv_hom_hom_assoc e _).symm
  · exact (Category.comp_id _).trans e.inv.over.symm

/-- Finite étale covers of a base change `X ×_B S_∞` to the limit of a tower of schemes over `B`
descend to some `X ×_B S_c`. -/
theorem exists_finiteEtale_stage_of_base {I : Type} [Preorder I] [Nonempty I]
    [IsDirectedOrder I] (S : Tower (WithTop I)) [S.Good] {B X X' P : Scheme.{0}}
    (g : ∀ i, S.obj i ⟶ B) (hg : S.Natural (Tower.const _ B) g) (f : X ⟶ B) [QuasiCompact f]
    [QuasiSeparated f] {i : X' ⟶ X} {f' : X' ⟶ S.obj ⊤} (h : IsPullback i f' f (g ⊤))
    (r : P ⟶ X') [IsFinite r] [Etale r] :
    ∃ (c : I) (b : X' ⟶ pullback f (g c)), b ≫ pullback.fst _ _ = i ∧
      b ≫ pullback.snd _ _ = f' ≫ S.map le_top ∧ Extends b r := by
  let T := Tower.pb (Tower.cartesian_const f).natural hg
  have hT : T.Cartesian S (fun j ↦ pullback.snd f (g j)) :=
    Tower.Cartesian.pb_snd hg (Tower.cartesian_const f)
  have : T.Good := hT.good_of_qcqs
    (fun j ↦ inferInstanceAs (QuasiCompact (pullback.snd f (g j))))
    (fun j ↦ inferInstanceAs (QuasiSeparated (pullback.snd f (g j))))
  let e : X' ≅ T.obj ⊤ := h.isoPullback
  obtain ⟨c, Y, q, h₁, h₂, j, hj⟩ := exists_finiteEtale_stage T (r ≫ e.hom)
  have hw := Tower.natural_pb_fst (Tower.cartesian_const f).natural hg
    (le_top (a := (c : WithTop I)))
  refine ⟨c, e.hom ≫ T.map le_top, ?_, ?_, Y, q, h₁, h₂, j, ?_⟩
  · rw [Category.assoc]
    exact (congrArg (e.hom ≫ ·) hw).trans (by simp [e])
  · rw [Category.assoc]
    exact (congrArg (e.hom ≫ ·) (hT.w le_top)).trans (by simp [e])
  · exact .of_iso hj (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp)

/-- A finite étale cover of a base change `X_K` is defined over a finitely generated
subalgebra. -/
theorem exists_finiteEtale_subalgebra {k K : Type} [CommRing k] [CommRing K] [Algebra k K]
    {X X' P : Scheme.{0}} (f : X ⟶ Spec (.of k)) [QuasiCompact f] [QuasiSeparated f]
    {i : X' ⟶ X} {f' : X' ⟶ Spec (.of K)}
    (h : IsPullback i f' f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (r : P ⟶ X') [IsFinite r] [Etale r] :
    ∃ B : Subalgebra k K, B.FG ∧ ∃ b : X' ⟶ pullback f (Spec.map (CommRingCat.ofHom
        (algebraMap k B))), b ≫ pullback.fst _ _ = i ∧
      b ≫ pullback.snd _ _ = f' ≫ Spec.map (CommRingCat.ofHom B.val.toRingHom) ∧
      Extends b r := by
  let R := RingTower.fg k K
  let α : ∀ j, (CommRingCat.of k) ⟶ R.obj j := WithTop.recTopCoe
    (CommRingCat.ofHom (algebraMap k K))
    (fun s ↦ CommRingCat.ofHom (algebraMap k (Algebra.adjoin k (s : Set K))))
  have hα : ∀ ⦃i j⦄ (h : i ≤ j), α i ≫ R.map h = α j := by
    intro i j hij
    induction j using WithTop.recTopCoe with
    | top =>
      induction i using WithTop.recTopCoe with
      | top => exact (congrArg (_ ≫ ·) (R.map_refl _)).trans (Category.comp_id _)
      | coe i => rfl
    | coe j =>
      induction i using WithTop.recTopCoe with
      | top => exact (WithTop.not_top_le_coe j hij).elim
      | coe i => rfl
  obtain ⟨c, b, h₁, h₂, h₃⟩ := exists_finiteEtale_stage_of_base R.spec
    (B := Spec (.of k)) (fun j ↦ Spec.map (α j)) (fun i j hij ↦ by
      change Spec.map _ ≫ Spec.map _ = _ ≫ 𝟙 _
      rw [← Spec.map_comp, hα, Category.comp_id]) f h r
  exact ⟨Algebra.adjoin k (c : Set K), ⟨c, rfl⟩, b, h₁, h₂, h₃⟩

end Tower

/-- The base change of a cover along a composite, in two steps. -/
theorem isPullback_lift {X' Z W P Y : Scheme.{0}} {q : Y ⟶ W} {b : Z ⟶ W} {c : X' ⟶ Z}
    {r : P ⟶ X'} {j : P ⟶ Y} (h : IsPullback j r q (c ≫ b)) :
    IsPullback (pullback.lift j (r ≫ c) (by rw [h.w, Category.assoc])) r (pullback.snd q b) c :=
  IsPullback.of_right (h₁₂ := pullback.fst q b) (h₂₂ := b) (v₁₃ := q)
    (by rwa [pullback.lift_fst]) (pullback.lift_snd ..) (IsPullback.of_hasPullback q b)

/-- Being the base change of a cover only depends on the cover up to isomorphism. -/
theorem isPullback_comp_iso {X X' P Y Y' : Scheme.{0}} {q : Y ⟶ X} {b : X' ⟶ X}
    {r : P ⟶ X'} {j : P ⟶ Y} (h : IsPullback j r q b) (e : Y ≅ Y') (q' : Y' ⟶ X)
    (he : e.hom ≫ q' = q) : IsPullback (j ≫ e.hom) r q' b :=
  .of_iso h (Iso.refl _) e (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp [he]) (by simp)

/-- The cover pulled back along two morphisms which agree on the closed fibre. -/
theorem exists_iso_pullback_of_eq {R κ : Type} [CommRing R] [StrictHenselian R] [Field κ]
    [IsSepClosed κ] (ρ : R →+* κ) [IsLocalHom ρ] {X X₀ W Y : Scheme.{0}} (f : X ⟶ Spec (.of R))
    [IsProper f] {i : X₀ ⟶ X} {f₀ : X₀ ⟶ Spec (.of κ)}
    (h : IsPullback i f₀ f (Spec.map (CommRingCat.ofHom ρ)))
    (q : Y ⟶ W) [IsFinite q] [Etale q] (b₁ b₂ : X ⟶ W) (hb : i ≫ b₁ = i ≫ b₂) :
    ∃ e : pullback q b₁ ≅ pullback q b₂, e.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  have h₁ := isPullback_lift (IsPullback.of_hasPullback q (i ≫ b₁))
  have h₂ : IsPullback (pullback.fst q (i ≫ b₁)) (pullback.snd q (i ≫ b₁)) q (i ≫ b₂) :=
    hb ▸ IsPullback.of_hasPullback q (i ≫ b₁)
  obtain ⟨e, he, -⟩ :=
      (controlsCovers_closedFiber ρ f h).exists_iso (pullback.snd q b₁) (pullback.snd q b₂)
    h₁ (isPullback_lift h₂) (Iso.refl _) (Category.id_comp _)
  exact ⟨e, he⟩

section Frobenius

open OAI.AlgebraicGeometry.Picard.Homomorphisms

variable (p : ℕ) (hp : p.Prime)

/-- The iterated absolute Frobenius. -/
noncomputable def frobeniusPow (X : Scheme.{0}) (hX : (p : Γ(X, ⊤)) = 0) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n + 1 => Frobenius.Construction.absoluteFrobenius p hp X hX ≫ frobeniusPow X hX n

theorem frobeniusPow_naturality {X Y : Scheme.{0}} (hX : (p : Γ(X, ⊤)) = 0)
    (hY : (p : Γ(Y, ⊤)) = 0) (f : X ⟶ Y) (n : ℕ) :
    frobeniusPow p hp X hX n ≫ f = f ≫ frobeniusPow p hp Y hY n := by
  induction n with
  | zero => simp [frobeniusPow]
  | succ n ih =>
    rw [frobeniusPow, frobeniusPow, Category.assoc, ih, ← Category.assoc,
      Frobenius.Construction.absoluteFrobenius_naturality p hp hX hY f, Category.assoc]

theorem isPullback_frobeniusPow {X Y : Scheme.{0}} (hX : (p : Γ(X, ⊤)) = 0)
    (hY : (p : Γ(Y, ⊤)) = 0) (f : X ⟶ Y) [Etale f] (n : ℕ) :
    IsPullback (frobeniusPow p hp X hX n) f f (frobeniusPow p hp Y hY n) := by
  induction n with
  | zero =>
    simp only [frobeniusPow]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  | succ n ih =>
    exact (Etale.Construction.absoluteFrobenius_square_isPullback_of_etale p hp hY f).paste_horiz
      ih

theorem frobeniusPow_spec (R : Type) [CommRing R] (hR : (p : R) = 0)
    (h : (p : Γ(Spec (.of R), ⊤)) = 0) (n : ℕ) (φ : R →+* R) (hφ : ∀ x, φ x = x ^ p ^ n) :
    frobeniusPow p hp (Spec (.of R)) h n = Spec.map (CommRingCat.ofHom φ) := by
  induction n generalizing φ with
  | zero =>
    have : φ = RingHom.id R := RingHom.ext fun x ↦ by simp [hφ]
    subst this
    exact Spec.map_id _ |>.symm
  | succ n ih =>
    let ψ : R →+* R := (Frobenius.Construction.powerRingHom p hp R hR) ^ n
    have hψ : ∀ x, ψ x = x ^ p ^ n := by
      intro x
      simp only [ψ]
      clear * -
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih,
          Frobenius.Construction.powerRingHom_apply, ← pow_mul, pow_succ]
    rw [frobeniusPow, ih ψ hψ, Affine.Construction.absoluteFrobenius_spec p hp R hR,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext x
    simp [hψ, hφ, pow_succ, pow_mul]

include hp in
/-- Finite étale covers descend along a base change `k → B` with `B^{p^n} ⊆ k`: the cover of
`X_B` is its own Frobenius twist, which comes from `X`. -/
theorem extends_of_pow_mem {k B : Type} [CommRing k] [CommRing B] (hk : (p : k) = 0)
    (α : k →+* B) (n : ℕ) (φ : B →+* k) (hφ : ∀ b, α (φ b) = b ^ p ^ n)
    (hφ' : ∀ a, φ (α a) = a ^ p ^ n) {X Y : Scheme.{0}} (f : X ⟶ Spec (.of k))
    (q : Y ⟶ pullback f (Spec.map (CommRingCat.ofHom α))) [IsFinite q] [Etale q] :
    Extends (pullback.fst _ _) q := by
  have hB : (p : B) = 0 := by rw [← map_natCast α, hk, map_zero]
  have hSk := Affine.Construction.prime_eq_zero_spec p k hk
  have hSB := Affine.Construction.prime_eq_zero_spec p B hB
  have hX := Frobenius.Construction.prime_eq_zero_of_map p hSk f
  let XB := pullback f (Spec.map (CommRingCat.ofHom α))
  have hXB' : (p : Γ(XB, ⊤)) = 0 :=
    Frobenius.Construction.prime_eq_zero_of_map p hX (pullback.fst _ _)
  have hY := Frobenius.Construction.prime_eq_zero_of_map p hXB' q
  let g : X ⟶ XB := pullback.lift (frobeniusPow p hp X hX n)
    (f ≫ Spec.map (CommRingCat.ofHom φ)) (by
      rw [frobeniusPow_naturality p hp hX hSk, Category.assoc, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp,
        frobeniusPow_spec p hp k hk hSk n (φ.comp α) (fun a ↦ hφ' a)])
  have hg : pullback.fst _ _ ≫ g = frobeniusPow p hp XB hXB' n := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, frobeniusPow_naturality p hp hXB' hX]
    · rw [Category.assoc, pullback.lift_snd, frobeniusPow_naturality p hp hXB' hSB,
        frobeniusPow_spec p hp B hB hSB n (α.comp φ) (fun b ↦ hφ b), ← Category.assoc,
        pullback.condition, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  refine ⟨pullback q g, pullback.snd q g, inferInstance, inferInstance,
    pullback.lift (frobeniusPow p hp Y hY n) (q ≫ pullback.fst _ _) ?_, ?_⟩
  · rw [Category.assoc, hg, frobeniusPow_naturality p hp hY hXB']
  · refine IsPullback.of_right (h₁₂ := pullback.fst q g) (h₂₂ := g) (v₁₃ := q) ?_ ?_
      (IsPullback.of_hasPullback q g)
    · rw [pullback.lift_fst, hg]
      exact isPullback_frobeniusPow p hp hY hXB' q n
    · rw [pullback.lift_snd]

end Frobenius

/-- **Purely inseparable extensions** do not change finite étale covers. -/
theorem extends_of_isPurelyInseparable {k K : Type} [Field k] [Field K] [Algebra k K]
    [IsPurelyInseparable k K] {X X' P : Scheme.{0}} (f : X ⟶ Spec (.of k)) [QuasiCompact f]
    [QuasiSeparated f] {i : X' ⟶ X} {f' : X' ⟶ Spec (.of K)}
    (h : IsPullback i f' f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (r : P ⟶ X') [IsFinite r] [Etale r] : Extends i r := by
  obtain ⟨p, hp⟩ := ExpChar.exists k
  rcases hp with _ | ⟨hp⟩
  · have hb : Function.Bijective (algebraMap k K) :=
      IsPurelyInseparable.bijective_algebraMap_of_isSeparable k K
    have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
      have : IsIso (CommRingCat.ofHom (algebraMap k K)) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr hb
      infer_instance
    have : IsIso i := h.isIso_fst_of_isIso
    exact ⟨P, r ≫ i, inferInstance, inferInstance, 𝟙 P, IsPullback.of_horiz_isIso ⟨by simp⟩⟩
  have : ExpChar k p := .prime hp
  obtain ⟨B, hB, b, h₁, h₂, Y, q, _, _, j, hj⟩ := exists_finiteEtale_subalgebra f h r
  rw [← h₁]
  refine Extends.trans hj ?_
  obtain ⟨s, hs⟩ := hB
  let E := IntermediateField.adjoin k (s : Set K)
  have hBE : B ≤ E.toSubalgebra := hs ▸ IntermediateField.algebra_adjoin_le_adjoin k _
  have : FiniteDimensional k E := IntermediateField.finiteDimensional_adjoin fun x _ ↦
    (IsPurelyInseparable.isIntegral' k x)
  let φ : B →+* k := (IsPurelyInseparable.iterateFrobenius k E p le_rfl).comp
    (Subalgebra.inclusion hBE).toRingHom
  refine extends_of_pow_mem p hp (CharP.cast_eq_zero k p) (algebraMap k B)
    (IsPurelyInseparable.exponent k E) φ (fun b ↦ ?_) (fun a ↦ ?_) f q
  · apply Subalgebra.inclusion_injective hBE
    rw [map_pow]
    exact IsPurelyInseparable.algebraMap_iterateFrobenius (L := E) k p le_rfl _
  · exact IsPurelyInseparable.iterateFrobenius_algebraMap (K := k) (L := E) p le_rfl a

/-- A ring homomorphism to a field maps to a valuation ring of the field, with center a given
prime containing the kernel. -/
theorem exists_valuationSubring_comap {B K : Type*} [CommRing B] [Field K] (φ : B →+* K)
    (𝔮 : Ideal B) [𝔮.IsPrime] (h : RingHom.ker φ ≤ 𝔮) :
    ∃ (V : ValuationSubring K) (g : B →+* V), (∀ b, (g b : K) = φ b) ∧
      (IsLocalRing.maximalIdeal V).comap g = 𝔮 := by
  let l : Localization.AtPrime 𝔮 →+* K := IsLocalization.lift (M := 𝔮.primeCompl) (g := φ)
    fun y ↦ IsUnit.mk0 _ fun h0 ↦ y.2 (h h0)
  obtain ⟨V, hV, hl⟩ := IsLocalRing.exists_factor_valuationRing l
  let l' : Localization.AtPrime 𝔮 →+* V := l.codRestrict V.toSubring hV
  refine ⟨V, l'.comp (algebraMap B _), fun b ↦ ?_, ?_⟩
  · exact IsLocalization.lift_eq _ _
  · rw [← Ideal.comap_comap]
    exact (congrArg _ (((IsLocalRing.local_hom_TFAE l').out 1 5).mp hl)).trans
      (Localization.AtPrime.under_maximalIdeal)

/-- A nonzero finitely generated algebra over an algebraically closed field has a point. -/
theorem exists_algHom_of_isAlgClosed (k B : Type*) [Field k] [IsAlgClosed k] [CommRing B]
    [Nontrivial B] [Algebra k B] [Algebra.FiniteType k B] : Nonempty (B →ₐ[k] k) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let := Ideal.Quotient.field m
  have : Module.Finite k (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
  let e := AlgEquiv.ofBijective (Algebra.ofId k (B ⧸ m))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := B ⧸ m))
  exact ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)⟩

/-- **Extensions of algebraically closed fields** do not change finite étale covers of proper
schemes. -/
theorem extends_of_isAlgClosed {k K : Type} [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K]
    [Algebra k K] {X X' P : Scheme.{0}} (f : X ⟶ Spec (.of k)) [IsProper f]
    {i : X' ⟶ X} {f' : X' ⟶ Spec (.of K)}
    (h : IsPullback i f' f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (r : P ⟶ X') [IsFinite r] [Etale r] : Extends i r := by
  obtain ⟨B, hB, b, h₁, h₂, Y, q, _, _, j, hj⟩ := exists_finiteEtale_subalgebra f h r
  have : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).mp hB
  obtain ⟨t⟩ := exists_algHom_of_isAlgClosed k B
  have : (RingHom.ker t.toRingHom).IsPrime := RingHom.ker_isPrime _
  obtain ⟨V, g, hg, hgt⟩ := exists_valuationSubring_comap B.val.toRingHom (RingHom.ker t.toRingHom)
    (fun x hx ↦ by
      have : x = 0 := Subtype.ext hx
      rw [this]; exact Ideal.zero_mem _)
  have : StrictHenselian V := OAI.NumberTheory.Transcendence.Deep.strictHenselian_val V
  let kV : k →+* V := g.comp (algebraMap k B)
  let XB := pullback f (Spec.map (CommRingCat.ofHom (algebraMap k B)))
  let XV := pullback f (Spec.map (CommRingCat.ofHom kV))
  let ρ := IsLocalRing.residue V
  -- the section of `X_B → X` at the point `t`
  let s : X ⟶ XB := pullback.lift (𝟙 X) (f ≫ Spec.map (CommRingCat.ofHom t.toRingHom)) (by
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, Category.id_comp,
      show t.toRingHom.comp (algebraMap k B) = RingHom.id k from RingHom.ext t.commutes]
    exact (Category.comp_id f).symm.trans (congrArg (f ≫ ·) (Spec.map_id _)).symm)
  let b₁ : XV ⟶ XB := pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom g)) (by
      rw [pullback.condition, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp])
  let c : X' ⟶ XV := pullback.lift i (f' ≫ Spec.map (CommRingCat.ofHom V.subtype)) (by
    rw [h.w, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 3
    ext x
    exact (hg (algebraMap k B x)).symm)
  have hc₁ : c ≫ b₁ = b := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, h₁]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, h₂, Category.assoc,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 3
      ext x
      exact hg _
  have hb : pullback.fst (pullback.snd _ _ : XV ⟶ _) (Spec.map (CommRingCat.ofHom ρ)) ≫ b₁ =
      pullback.fst (pullback.snd _ _ : XV ⟶ _) (Spec.map (CommRingCat.ofHom ρ)) ≫
        pullback.fst _ _ ≫ s := by
    apply pullback.hom_ext
    · simp only [Category.assoc, b₁, s, pullback.lift_fst, Category.comp_id]
    · simp only [Category.assoc, b₁, s, pullback.lift_snd]
      rw [pullback.condition_assoc, pullback.condition_assoc, pullback.condition_assoc]
      simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 3
      ext x
      change ρ (g x) = ρ (g (algebraMap k B (t x)))
      rw [← sub_eq_zero, ← map_sub, ← map_sub, IsLocalRing.residue_eq_zero_iff]
      change _ ∈ (IsLocalRing.maximalIdeal V).comap g
      rw [hgt]
      simp [RingHom.mem_ker]
  obtain ⟨e, he⟩ := exists_iso_pullback_of_eq ρ (pullback.snd _ _ : XV ⟶ _)
    (IsPullback.of_hasPullback _ _) q b₁ (pullback.fst _ _ ≫ s) hb
  have hP := isPullback_lift (c := c) (b := b₁) (hc₁.symm ▸ hj)
  have hP' := (isPullback_comp_iso hP e _ he).paste_horiz
      (isPullback_lift (IsPullback.of_hasPullback q (pullback.fst _ _ ≫ s)))
  rw [show c ≫ pullback.fst _ _ = i from pullback.lift_fst ..] at hP'
  exact ⟨_, pullback.snd q s, inferInstance, inferInstance, _, hP'⟩

/-- **Finite étale covers of a proper scheme over a separably closed field** `k` do not change
under extension to an algebraically closed field `K` (Stacks Project, Tag 0A49). -/
theorem extends_of_isSepClosed {k K : Type} [Field k] [IsSepClosed k] [Field K] [IsAlgClosed K]
    [Algebra k K] {X X' P : Scheme.{0}} (f : X ⟶ Spec (.of k)) [IsProper f]
    {i : X' ⟶ X} {f' : X' ⟶ Spec (.of K)}
    (h : IsPullback i f' f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (r : P ⟶ X') [IsFinite r] [Etale r] : Extends i r := by
  let E := algebraicClosure k K
  have : IsAlgClosure k E := algebraicClosure.isAlgClosure k K
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed k
  have : IsPurelyInseparable k E := isSepClosed_iff_isPurelyInseparable_algebraicClosure k E |>.mp
    inferInstance
  let XE := pullback f (Spec.map (CommRingCat.ofHom (algebraMap k E)))
  let c : X' ⟶ XE := pullback.lift i (f' ≫ Spec.map (CommRingCat.ofHom (algebraMap E K))) (by
    rw [h.w, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq])
  have hc : c ≫ pullback.fst _ _ = i := pullback.lift_fst ..
  have hcE : IsPullback c f' (pullback.snd _ _ : XE ⟶ _)
      (Spec.map (CommRingCat.ofHom (algebraMap E K))) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst _ _)
      (h₂₂ := Spec.map (CommRingCat.ofHom (algebraMap k E))) (v₁₃ := f) ?_ (pullback.lift_snd ..)
      (IsPullback.of_hasPullback _ _)
    rwa [hc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  obtain ⟨Y, q, _, _, j, hj⟩ := extends_of_isAlgClosed (pullback.snd _ _ : XE ⟶ _) hcE r
  rw [← hc]
  exact Extends.trans hj (extends_of_isPurelyInseparable f (IsPullback.of_hasPullback _ _) q)

end SectionConjecture.Standard.CoverSpecialization
