import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Localization.Away.Basic
import SectionConjecture.Standard.ConnectedFibres.LocalCriterion

/-!
# Generic flatness

Let `R` be a Noetherian domain, `A` a finitely generated `R`-algebra and `M` a finite `A`-module.
Then `M` becomes flat over `R` after inverting a non-zero element of `R`; see
[Stacks, Tag 051R]. The proof is by induction on the number of variables of a polynomial ring: a
finite `A[X]`-module is an increasing union of finite `A`-modules whose successive quotients are
isomorphic from some point on.
-/

open TensorProduct

universe u

namespace SectionConjecture.Standard.ConnectedFibres

/-- An extension of flat modules is flat. -/
theorem flat_of_exact {R M' M M'' : Type u} [CommRing R] [AddCommGroup M'] [Module R M']
    [AddCommGroup M] [Module R M] [AddCommGroup M''] [Module R M''] (f : M' →ₗ[R] M)
    (g : M →ₗ[R] M'') (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) [Module.Flat R M'] [Module.Flat R M''] : Module.Flat R M := by
  refine Module.Flat.iff_rTensor_injective'.mpr fun J => (injective_iff_map_eq_zero _).mpr
    fun x hx => ?_
  have h1 : g.lTensor J x = 0 :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := M'') J.subtype J.injective_subtype (by
      rw [map_zero, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, hx, map_zero])
  obtain ⟨y, rfl⟩ := (lTensor_exact J hfg hg x).mp h1
  have h2 : J.subtype.rTensor M' y = 0 :=
    LinearMap.lTensor_injective_of_exact_of_flat g hg f hf hfg R (by
      rw [map_zero, ← hx, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
        LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor])
  rw [Module.Flat.rTensor_preserves_injective_linearMap (M := M') J.subtype J.injective_subtype
    (h2.trans (map_zero _).symm), map_zero]

/-- An increasing union of flat submodules is flat. -/
theorem flat_of_iUnion {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (G : ℕ → Type u) [∀ n, AddCommGroup (G n)] [∀ n, Module R (G n)] [∀ n, Module.Flat R (G n)]
    (g : ∀ n, G n →ₗ[R] M) (hg : ∀ n, Function.Injective (g n))
    (hmono : Monotone fun n => LinearMap.range (g n)) (htop : ∀ x, ∃ n, x ∈ LinearMap.range (g n)) :
    Module.Flat R M := by
  refine Module.Flat.iff_forall_isTrivialRelation.mpr fun {l r x} hx => ?_
  choose n hn using fun i => htop (x i)
  have hN (i) : x i ∈ LinearMap.range (g (Finset.univ.sup n)) :=
    hmono (Finset.le_sup (Finset.mem_univ i)) (hn i)
  choose y hy using hN
  have h0 : ∑ i, r i • y i = 0 := hg _ (by
    rw [map_sum, map_zero, ← hx]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hy])
  obtain ⟨k, a, z, h1, h2⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero h0
  exact ⟨k, a, fun j => g _ (z j), fun i => by rw [← hy, h1, map_sum]; simp, h2⟩

variable {R : Type u} [CommRing R]

/-- The `R`-module `M` becomes flat whenever `f` is inverted. -/
def FlatAway (f : R) (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∀ (L : Type u) [CommRing L] [Algebra R L], IsUnit (algebraMap R L f) → Module.Flat L (L ⊗[R] M)

theorem FlatAway.of_dvd {f g : R} (hfg : f ∣ g) {M : Type u} [AddCommGroup M] [Module R M]
    (h : FlatAway f M) : FlatAway g M := fun L _ _ hg =>
  h L (isUnit_of_dvd_unit (map_dvd (algebraMap R L) hfg) hg)

theorem FlatAway.of_equiv {f : R} {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (e : M ≃ₗ[R] N) (h : FlatAway f M) : FlatAway f N := fun L _ _ hf =>
  have := h L hf
  .of_linearEquiv (e.symm.baseChange R L N M)

theorem flatAway_iff {f : R} {M : Type u} [AddCommGroup M] [Module R M] :
    FlatAway f M ↔ Module.Flat (Localization.Away f) (Localization.Away f ⊗[R] M) := by
  refine ⟨fun h => h _ (IsLocalization.Away.algebraMap_isUnit f), fun h L _ _ hf => ?_⟩
  let i3 : Algebra (Localization.Away f) L := (IsLocalization.Away.lift f hf).toAlgebra
  have i4 : IsScalarTower R (Localization.Away f) L := .of_algebraMap_eq fun x =>
    (IsLocalization.Away.lift_eq f hf x).symm
  exact .of_linearEquiv (AlgebraTensorModule.cancelBaseChange R (Localization.Away f) L L M).symm

theorem FlatAway.of_exact {f : R} {M' M M'' : Type u} [AddCommGroup M'] [Module R M']
    [AddCommGroup M] [Module R M] [AddCommGroup M''] [Module R M''] (i : M' →ₗ[R] M)
    (p : M →ₗ[R] M'') (hi : Function.Injective i) (hip : Function.Exact i p)
    (hp : Function.Surjective p) (h' : FlatAway f M') (h'' : FlatAway f M'') : FlatAway f M := by
  rw [flatAway_iff] at h' h'' ⊢
  have : Module.Flat R (Localization.Away f) := IsLocalization.flat _ (.powers f)
  exact flat_of_exact (i.baseChange _) (p.baseChange _)
    (Module.Flat.lTensor_preserves_injective_linearMap i hi)
    (lTensor_exact _ hip hp) (LinearMap.lTensor_surjective _ hp)

theorem FlatAway.of_iUnion {f : R} {M : Type u} [AddCommGroup M] [Module R M]
    (W : ℕ → Submodule R M) (hW : Monotone W) (htop : ∀ x, ∃ n, x ∈ W n)
    (h : ∀ n, FlatAway f (W n)) : FlatAway f M := by
  simp only [flatAway_iff] at h ⊢
  have : Module.Flat R (Localization.Away f) := IsLocalization.flat _ (.powers f)
  have hmono : Monotone fun n => LinearMap.range ((W n).subtype.baseChange (Localization.Away f)) :=
      by
    intro m n hmn
    have : (W m).subtype = (W n).subtype.comp (Submodule.inclusion (hW hmn)) := rfl
    dsimp only
    rw [this, LinearMap.baseChange_comp]
    exact LinearMap.range_comp_le_range _ _
  refine flat_of_iUnion (fun n => Localization.Away f ⊗[R] W n)
    (fun n => (W n).subtype.baseChange _)
    (fun n => Module.Flat.lTensor_preserves_injective_linearMap _ (W n).injective_subtype)
    hmono fun x => ?_
  induction x with
  | tmul a x =>
    obtain ⟨n, hn⟩ := htop x
    exact ⟨n, a ⊗ₜ ⟨x, hn⟩, rfl⟩
  | add x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨max m n, add_mem (hmono (le_max_left m n) hm) (hmono (le_max_right m n) hn)⟩

/-- Generic flatness holds for finite `A`-modules. -/
def GenericFlat (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    [Module.Finite A M], ∃ f : R, f ≠ 0 ∧ FlatAway f M

theorem genericFlat_self [IsDomain R] [IsNoetherianRing R] : GenericFlat R R := by
  intro M _ i₁ i₂ ht hM
  obtain rfl : i₁ = i₂ := by
    refine Module.ext' _ _ fun r x => ?_
    have := ht.smul_assoc r 1 x
    rw [smul_eq_mul, mul_one, @one_smul _ _ _ i₁.toMulAction] at this
    exact this
  clear ht
  induction hM using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R with
  | subsingleton N => exact ⟨1, one_ne_zero, fun L _ _ _ => inferInstance⟩
  | quotient N p e =>
    by_cases hp : p.1 = ⊥
    · refine ⟨1, one_ne_zero, .of_equiv ((Submodule.quotEquivOfEqBot p.1 hp).symm.trans
        e.symm) fun L _ _ _ => inferInstance⟩
    · obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
      refine ⟨f, hf0, .of_equiv e.symm fun L _ _ hL => ?_⟩
      have : Subsingleton (L ⊗[R] (R ⧸ p.1)) := by
        rw [subsingleton_iff_forall_eq 0]
        intro x
        induction x with
        | tmul a x =>
          have h1 : f • x = 0 := by
            obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (p.1.mul_mem_right x hf)
          obtain ⟨a, rfl⟩ : ∃ b, f • b = a := by
            obtain ⟨u, hu⟩ := hL
            exact ⟨↑u⁻¹ * a, by rw [Algebra.smul_def, ← hu, Units.mul_inv_cancel_left]⟩
          rw [smul_tmul, h1, tmul_zero]
        | add x y hx hy => rw [hx, hy, add_zero]
      infer_instance
  | exact N₁ N₂ N₃ i p hi hp hip h₁ h₃ =>
    obtain ⟨f, hf, h₁⟩ := h₁
    obtain ⟨g, hg, h₃⟩ := h₃
    exact ⟨f * g, mul_ne_zero hf hg, .of_exact i p hi hip hp (h₁.of_dvd (dvd_mul_right f g))
      (h₃.of_dvd (dvd_mul_left g f))⟩

theorem GenericFlat.of_surjective {A A' : Type u} [CommRing A] [Algebra R A] [CommRing A']
    [Algebra R A'] (φ : A →ₐ[R] A') (hφ : Function.Surjective φ) (h : GenericFlat R A) :
    GenericFlat R A' := by
  intro M _ _ _ _ _
  let : Algebra A A' := φ.toAlgebra
  let : Module A M := Module.compHom M φ.toRingHom
  have : IsScalarTower A A' M := ⟨fun a b m => by
    change (φ a * b) • m = φ a • b • m
    rw [mul_smul]⟩
  have : IsScalarTower R A M := ⟨fun r a m => by
    change φ (r • a) • m = r • φ a • m
    rw [map_smul, smul_assoc]⟩
  have : Module.Finite A A' := .of_surjective (Algebra.linearMap A A') hφ
  have : Module.Finite A M := .trans A' M
  exact h M

theorem FlatAway.of_exact' {A : Type u} [CommRing A] [Algebra R A] {f : R} {M' M M'' W : Type u}
    [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M']
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup M''] [Module A M''] [AddCommGroup W] [Module A W] [Module R W]
    [IsScalarTower R A W] (i : M' →ₗ[A] M)
    (p : M →ₗ[A] M'') (hi : Function.Injective i) (hip : Function.Exact i p)
    (hp : Function.Surjective p) (e : W ≃ₗ[A] M'') (h' : FlatAway f M') (h'' : FlatAway f W) :
    FlatAway f M := by
  let p' : M →ₗ[A] W := e.symm.toLinearMap.comp p
  refine .of_exact (i.restrictScalars R) (p'.restrictScalars R) hi (fun x => ?_)
    (e.symm.surjective.comp hp) h' h''
  exact (e.symm.map_eq_zero_iff).trans (hip x)

theorem FlatAway.of_sup {A : Type u} [CommRing A] [Algebra R A] {M W : Type u} [AddCommGroup M]
    [Module A M] [Module R M] [IsScalarTower R A M] [AddCommGroup W] [Module A W] [Module R W]
    [IsScalarTower R A W] {P P' : Submodule A M} {t : W →ₗ[A] M} (hP : P' = P ⊔ LinearMap.range t)
    {f : R} (h1 : FlatAway f P) (h2 : FlatAway f (W ⧸ P.comap t)) : FlatAway f P' := by
  have hle : P ≤ P' := hP ▸ le_sup_left
  let ι : W →ₗ[A] P' ⧸ P.submoduleOf P' := (P.submoduleOf P').mkQ.comp (t.codRestrict P'
    fun x => (hP ▸ le_sup_right : LinearMap.range t ≤ P') ⟨x, rfl⟩)
  have hι : Function.Surjective ι := by
    intro x
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨a, ha, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.mp (hP ▸ hx)
    refine ⟨b, (Submodule.Quotient.eq _).mpr ?_⟩
    change t b - (a + t b) ∈ P
    rw [sub_add_cancel_right]
    exact neg_mem ha
  have hιK : LinearMap.ker ι = P.comap t := by
    ext x
    exact Submodule.Quotient.mk_eq_zero _
  let e : (W ⧸ P.comap t) ≃ₗ[A] P' ⧸ P.submoduleOf P' :=
    (Submodule.quotEquivOfEq _ _ hιK.symm).trans (ι.quotKerEquivOfSurjective hι)
  have hex : Function.Exact (Submodule.inclusion hle) (P.submoduleOf P').mkQ := fun x => by
    refine (Submodule.Quotient.mk_eq_zero _).trans ⟨fun hx => ⟨⟨x.1, hx⟩, rfl⟩, ?_⟩
    rintro ⟨y, rfl⟩
    exact y.2
  exact .of_exact' (Submodule.inclusion hle) (P.submoduleOf P').mkQ
    (Submodule.inclusion_injective _) hex (Submodule.mkQ_surjective _) e h1 h2

/-- Generic flatness passes from `A` to `A[X]`. -/
theorem GenericFlat.polynomial [IsDomain R] {A : Type u} [CommRing A] [IsNoetherianRing A]
    [Algebra R A] (h : GenericFlat R A) : GenericFlat R (Polynomial A) := by
  intro M _ _ _ _ hM
  let : Module A M := Module.compHom M (Polynomial.C : A →+* Polynomial A)
  have t1 : IsScalarTower A (Polynomial A) M := ⟨fun a b m => by
    change (a • b) • m = Polynomial.C a • b • m
    rw [Polynomial.smul_eq_C_mul, mul_smul]⟩
  have t2 : IsScalarTower R A M := ⟨fun r a m => by
    change Polynomial.C (r • a) • m = r • Polynomial.C a • m
    rw [← Polynomial.smul_C, smul_assoc]⟩
  let T : M →ₗ[A] M :=
    { toFun := fun m => (Polynomial.X : Polynomial A) • m
      map_add' := smul_add _
      map_smul' := fun a m => smul_comm _ _ _ }
  obtain ⟨s, hs⟩ := hM.fg_top
  let W : Submodule A M := Submodule.span A s
  have hWf : Module.Finite A W := Module.Finite.span_finset A s
  -- the filtration
  obtain ⟨G, hG0, hG⟩ : ∃ G : ℕ → Submodule A M, G 0 = ⊥ ∧
      ∀ n, G (n + 1) = G n ⊔ W.map (T ^ n) :=
    ⟨fun n => Nat.rec ⊥ (fun n P => P ⊔ W.map (T ^ n)) n, rfl, fun _ => rfl⟩
  have hGm : Monotone G := monotone_nat_of_le_succ fun n => hG n ▸ le_sup_left
  have hGT (n) : (G n).map T ≤ G (n + 1) := by
    induction n with
    | zero => rw [hG0, Submodule.map_bot]; exact bot_le
    | succ n ih =>
      rw [hG, Submodule.map_sup, hG (n + 1)]
      refine sup_le_sup ih ?_
      rw [← Submodule.map_comp, pow_succ']
      rfl
  have htop (x : M) : ∃ n, x ∈ G n := by
    have hx : x ∈ Submodule.span (Polynomial A) (s : Set M) := hs ▸ Submodule.mem_top
    have hle : W ≤ G 1 := by
      rw [← zero_add 1, hG, pow_zero]; exact le_sup_of_le_right (Submodule.map_id W).ge
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨1, hle (Submodule.subset_span hx)⟩
    | zero => exact ⟨0, zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨n, hn⟩ := hy
      exact ⟨max m n, add_mem (hGm (le_max_left m n) hm) (hGm (le_max_right m n) hn)⟩
    | smul p x _ hx =>
      obtain ⟨n, hn⟩ := hx
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        obtain ⟨m, hm⟩ := hp
        obtain ⟨n, hn⟩ := hq
        exact ⟨max m n, by
          rw [add_smul]
          exact add_mem (hGm (le_max_left m n) hm) (hGm (le_max_right m n) hn)⟩
      | monomial k a =>
        have (k : ℕ) : (T ^ k) x ∈ G (n + k) := by
          induction k with
          | zero => exact hn
          | succ k ih =>
            rw [pow_succ']
            exact hGT _ (Submodule.mem_map_of_mem ih)
        refine ⟨n + k, ?_⟩
        have h1 (k : ℕ) : (T ^ k) x = (Polynomial.X ^ k : Polynomial A) • x := by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', pow_succ', mul_smul, ← ih]
            rfl
        have h2 : Polynomial.monomial k a • x = a • (T ^ k) x := by
          rw [h1, ← Polynomial.C_mul_X_pow_eq_monomial, mul_smul]
          rfl
        rw [h2]
        exact Submodule.smul_mem _ _ (this k)
  -- the kernels of `W → M ⧸ G n`
  let K : ℕ → Submodule A W := fun n => (G n).comap ((T ^ n).comp W.subtype)
  have hK : Monotone K := monotone_nat_of_le_succ fun n x hx => by
    change (T ^ (n + 1)) x.1 ∈ G (n + 1)
    rw [pow_succ']
    exact hGT n (Submodule.mem_map_of_mem hx)
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian A W) ⟨K, hK⟩
  choose f hf0 hf using fun n => h (W ⧸ K n)
  let g := ∏ n ∈ Finset.range (N + 1), f n
  have hg (n) : FlatAway g (W ⧸ K n) := by
    by_cases hn : n ≤ N
    · exact (hf n).of_dvd (Finset.dvd_prod_of_mem f (Finset.mem_range_succ_iff.mpr hn))
    · have : K N = K n := hN n (le_of_not_ge hn)
      rw [← this]
      exact (hf N).of_dvd (Finset.dvd_prod_of_mem f (Finset.mem_range_succ_iff.mpr le_rfl))
  refine ⟨g, Finset.prod_ne_zero_iff.mpr fun n _ => hf0 n, ?_⟩
  refine FlatAway.of_iUnion (fun n => (G n).restrictScalars R) hGm htop fun n => ?_
  induction n with
  | zero =>
    have : Subsingleton ((G 0).restrictScalars R) := by
      change Subsingleton (G 0)
      rw [hG0]
      infer_instance
    exact fun L _ _ _ => inferInstance
  | succ n ih =>
    refine FlatAway.of_sup (P := G n) (t := (T ^ n).comp W.subtype) ?_ ih (hg n)
    rw [hG, LinearMap.range_comp, Submodule.range_subtype]

/-- **Generic flatness** [Stacks, Tag 051R], for a finitely generated algebra. -/
theorem genericFlat_of_finiteType [IsDomain R] [IsNoetherianRing R] (A : Type u) [CommRing A]
    [Algebra R A] [Algebra.FiniteType R A] : GenericFlat R A := by
  have h (n : ℕ) : GenericFlat R (MvPolynomial (Fin n) R) := by
    induction n with
    | zero =>
      exact genericFlat_self.of_surjective (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.toAlgHom
        (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm.surjective
    | succ n ih =>
      exact ih.polynomial.of_surjective (MvPolynomial.finSuccEquiv R n).symm.toAlgHom
        (MvPolynomial.finSuccEquiv R n).symm.surjective
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹_›
  exact (h n).of_surjective φ hφ

end SectionConjecture.Standard.ConnectedFibres
