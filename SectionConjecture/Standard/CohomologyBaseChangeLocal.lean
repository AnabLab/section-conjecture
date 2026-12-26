import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FiberBC
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutPush
import Mathlib.RingTheory.LocalRing.Module

/-!
# Cohomology and base change over a local ring that need not be noetherian

Let `A` be a local ring with residue field `k` and let `X` be a complex of `A`-modules which is the
derived base change along `R → A` of a complex with finite cohomology over a noetherian ring `R`;
for example `X = RΓ(𝒳_A, 𝒪)` for a proper flat scheme `𝒳` over `R`. The main result,
`LocalBaseChange.surjective_H_zero`, says when a map `X → Y` with finite flat cokernel is onto on
`H⁰`, if `H⁰` of `Y ⊗ k` is one-dimensional and `H¹` of `Y ⊗ k` vanishes. It is applied to
`𝒪 → 𝒪(D)` for a relative divisor `D` in `SectionConjecture.Standard.HypersurfaceRigidity`.

The proof does not descend `Y` to a noetherian ring. By peeling off the cohomology of `X` in high
degrees (openai/math's `Cx.Peel`) it reduces to linear algebra over `A`
(`LocalBaseChange.ker_le_of_residue`). Compare EGA III₂, 7.7.5 and 7.7.10.
-/

noncomputable section

open scoped TensorProduct
open Function OAI.NumberTheory.Transcendence IsLocalRing

namespace SectionConjecture.LocalBaseChange

/-- An element of `M` dies in the fibre `k ⊗ M` exactly when it lies in `𝔪 M`. -/
lemma one_tmul_eq_zero_iff {A M : Type} [CommRing A] [IsLocalRing A] [AddCommGroup M]
    [Module A M] (x : M) :
    (1 : ResidueField A) ⊗ₜ[A] x = 0 ↔ x ∈ (maximalIdeal A • ⊤ : Submodule A M) := by
  have := (IsBC.tensor A (ResidueField A) M).eq_zero_iff_of_surjective residue_surjective x
  rw [← ker_residue]
  exact this

/-- Let `Q → G → F` be a complex of finite modules over a local ring `A` with residue field `k`,
where `G` and `F` are free. If `k ⊗ Q → k ⊗ G → k ⊗ F` is exact and `E ⊆ ker (Q → G)` maps onto
the kernel of `k ⊗ Q → k ⊗ G`, then `E = ker (Q → G)`. (`A` need not be noetherian.) -/
theorem ker_le_of_residue {A : Type} [CommRing A] [IsLocalRing A]
    {Q G F : Type} [AddCommGroup Q] [Module A Q] [Module.Finite A Q]
    [AddCommGroup G] [Module A G] [Module.Finite A G] [Module.Free A G]
    [AddCommGroup F] [Module A F] [Module.Finite A F] [Module.Free A F]
    (ψ : Q →ₗ[A] G) (c : G →ₗ[A] F) (hc : c ∘ₗ ψ = 0)
    (h₁ : ∀ g, c g ∈ (maximalIdeal A • ⊤ : Submodule A F) →
      ∃ q, g - ψ q ∈ (maximalIdeal A • ⊤ : Submodule A G))
    (E : Submodule A Q) (hE : E ≤ LinearMap.ker ψ)
    (h₂ : ∀ q, ψ q ∈ (maximalIdeal A • ⊤ : Submodule A G) →
      ∃ e ∈ E, q - e ∈ (maximalIdeal A • ⊤ : Submodule A Q)) :
    LinearMap.ker ψ ≤ E := by
  set I := maximalIdeal A
  let C := G ⧸ LinearMap.range ψ
  let c' : C →ₗ[A] F := (LinearMap.range ψ).liftQ c (by
    rintro _ ⟨q, rfl⟩; exact LinearMap.congr_fun hc q)
  -- `c'` is injective modulo the maximal ideal, so it is split injective
  have hinj : Injective (c'.lTensor (ResidueField A)) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective A C (ResidueField A) residue_surjective z
    obtain ⟨g, rfl⟩ := Submodule.mkQ_surjective _ x
    have hcg : c g ∈ (I • ⊤ : Submodule A F) := by
      have : (1 : ResidueField A) ⊗ₜ[A] c g = 0 := hz
      exact (one_tmul_eq_zero_iff _).mp this
    obtain ⟨q, hq⟩ := h₁ g hcg
    have : (LinearMap.range ψ).mkQ g ∈ (I • ⊤ : Submodule A C) := by
      have e : (LinearMap.range ψ).mkQ g = (LinearMap.range ψ).mkQ (g - ψ q) := by
        rw [map_sub, sub_eq_self.mpr]
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨q, rfl⟩
      rw [e]
      have := Submodule.mem_map_of_mem (f := (LinearMap.range ψ).mkQ) hq
      rw [Submodule.map_smul''] at this
      exact Submodule.smul_mono le_rfl le_top this
    exact (one_tmul_eq_zero_iff _).mpr this
  obtain ⟨r, hr⟩ := (split_injective_iff_lTensor_residueField_injective c').mpr hinj
  have : Module.Projective A C := Module.Projective.of_split c' r hr
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (LinearMap.range ψ).mkQ LinearMap.id
    (Submodule.mkQ_surjective _)
  -- so the image of `ψ` is a direct summand of `G`
  let π : G →ₗ[A] LinearMap.range ψ :=
    (LinearMap.id - s ∘ₗ (LinearMap.range ψ).mkQ).codRestrict _ (fun g => by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
      have := LinearMap.congr_fun hs ((LinearMap.range ψ).mkQ g)
      simp only [LinearMap.sub_apply, map_sub, LinearMap.id_apply, LinearMap.comp_apply] at this ⊢
      rw [this, sub_self])
  have hπ : π ∘ₗ (LinearMap.range ψ).subtype = LinearMap.id := by
    ext ⟨g, hg⟩
    have : (LinearMap.range ψ).mkQ g = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hg
    simp [π, this, -Submodule.mkQ_apply]
  have : Module.Projective A (LinearMap.range ψ) := Module.Projective.of_split _ π hπ
  obtain ⟨t, ht⟩ := Module.projective_lifting_property ψ.rangeRestrict LinearMap.id
    ψ.surjective_rangeRestrict
  -- and the kernel is a direct summand of `Q`
  let p : Q →ₗ[A] LinearMap.ker ψ :=
    (LinearMap.id - t ∘ₗ ψ.rangeRestrict).codRestrict _ (fun q => by
      have := congrArg Subtype.val (LinearMap.congr_fun ht (ψ.rangeRestrict q))
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.id_apply,
        LinearMap.comp_apply] at this ⊢
      exact sub_eq_zero.mpr this.symm)
  have hp (q : Q) (hq : ψ q = 0) : (p q : Q) = q := by
    have : ψ.rangeRestrict q = 0 := Subtype.ext hq
    simp [p, this]
  have hfg : (LinearMap.ker ψ).FG := by
    have : Surjective p := fun q => ⟨q, Subtype.ext (hp _ q.2)⟩
    exact Module.Finite.iff_fg.mp (Module.Finite.of_surjective p this)
  refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg
    (IsLocalRing.maximalIdeal_le_jacobson ⊥) fun q hq => ?_
  obtain ⟨e, he, hqe⟩ := h₂ q (by rw [LinearMap.mem_ker.mp hq]; exact zero_mem _)
  have h := Submodule.mem_map_of_mem (f := (LinearMap.ker ψ).subtype ∘ₗ p) hqe
  rw [Submodule.map_smul''] at h
  have e1 : ((LinearMap.ker ψ).subtype ∘ₗ p) (q - e) = q - e :=
    hp _ (by rw [map_sub, LinearMap.mem_ker.mp hq, LinearMap.mem_ker.mp (hE he), sub_self])
  rw [e1] at h
  have e2 : Submodule.map ((LinearMap.ker ψ).subtype ∘ₗ p) ⊤ ≤ LinearMap.ker ψ := by
    rintro _ ⟨x, -, rfl⟩; exact (p x).2
  rw [← add_sub_cancel e q]
  exact Submodule.add_mem_sup he (Submodule.smul_mono le_rfl e2 h)

/-! ### Complexes -/

section Cx

open Cx

variable {R A : Type} [CommRing R] [CommRing A] {σ : R →+* A}

/-- A commutative square of complexes gives commutative squares on cohomology. -/
lemma H_square {X X' W W' : Cx.{0}} {β : X ⟶ₖ X'} {γ : W ⟶ₖ W'}
    {a : X ⟶ₖ W} {b : X' ⟶ₖ W'} (w : γ.comp a = b.comp β) (i) (x : X.H i) :
    γ.H i (a.H i x) = b.H i (β.H i x) :=
  (DFunLike.congr_fun (γ.comp_H a i) x).symm.trans
    ((DFunLike.congr_fun (congrArg (fun f => f.H i) w) x).trans
      (DFunLike.congr_fun (b.comp_H β i) x))

/-- Peeling a finite top cohomology module commutes with derived base change: the base change of
the peel is a peel. -/
lemma exists_peel {P X : Cx.{0}} [P.Scalar R] [X.Scalar R] {n : ℤ} {u : P ⟶ₖ X}
    [Fact (u.Linear R)] (p : Peel R n u) (hn : ∀ j, n < j → Subsingleton (X.H j))
    {X' : Cx.{0}} [X'.Scalar A] {α : X ⟶ₖ X'} (hα : α.RBC σ) :
    ∃ (P' : Cx.{0}) (_ : P'.Scalar A) (u' : P' ⟶ₖ X') (_ : Fact (u'.Linear A)),
      Peel A n u' ∧ ∃ γ : cone u ⟶ₖ cone u', γ.RBC σ := by
  have semi : (α.comp u).Semilinear σ := by
    intro i r x
    exact (congrArg (α.f i) ((Fact.out : u.Linear R) i r x)).trans (hα.semilinear i r _)
  obtain ⟨P', _, a, u', term, lin, w⟩ := semi.exists_extend
  have : Fact (u'.Linear A) := ⟨lin⟩
  have r := term.rbc p.isLE p.flat
  have ha (i) : IsBC σ (a.H i) := by
    refine r.isBC i (.inr fun j _ => ?_)
    by_cases hj : j = n
    · subst j; have := p.free; infer_instance
    have := p.vanish j hj
    infer_instance
  refine ⟨P', _, u', this, ⟨fun i hi => ?_, fun i => ?_, ?_, ?_, fun i hi => ?_, ?_⟩,
    _, cone.rbc_map w r hα⟩
  · have := p.isLE i hi
    exact (term i).subsingleton_target
  · have := p.flat i
    let := σ.toAlgebra
    obtain ⟨e, -⟩ := (term i).exists_equiv rfl
    exact Module.Flat.of_linearEquiv e.symm
  · have := p.free
    let := σ.toAlgebra
    obtain ⟨e, -⟩ := (ha n).exists_equiv rfl
    exact Module.Free.of_equiv e
  · have := p.finite
    exact (ha n).finite
  · have := p.vanish i hi
    exact (ha i).subsingleton_target
  · have hX : IsBC σ (α.H n) :=
      hα.isBC n (.inr fun j hj => have := hn j hj; inferInstance)
    intro y
    induction y using hX.induction with
    | smul s x =>
      obtain ⟨z, rfl⟩ := p.surjective x
      refine ⟨s • a.H n z, ?_⟩
      rw [lin.H_smul]
      congr 1
      exact (DFunLike.congr_fun (u'.comp_H a n) z).symm.trans
        ((DFunLike.congr_fun (congrArg (fun f => f.H n) w) z).trans
          (DFunLike.congr_fun (α.comp_H u n) z))
    | add _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add ..⟩

/-- openai/math's `Cx.Peel.bc`, with its compatibility with `u` and with the connecting maps. -/
lemma exists_bc {P X : Cx.{0}} [P.Scalar R] [X.Scalar R] {n : ℤ} {u : P ⟶ₖ X}
    [Fact (u.Linear R)] (p : Peel R n u) {X' : Cx.{0}} [X'.Scalar A] {β : X ⟶ₖ X'}
    (hβ : β.RBC σ) :
    ∃ (P' : Cx.{0}) (_ : P'.Scalar A) (u' : P' ⟶ₖ X') (_ : Fact (u'.Linear A))
      (a : P ⟶ₖ P') (γ : cone u ⟶ₖ cone u'),
      (∀ i, IsBC σ (a.H i)) ∧ (∀ i : ℤ, i ≠ n → Subsingleton (P'.H i)) ∧ γ.RBC σ ∧
      (∀ i x, β.H i (u.H i x) = u'.H i (a.H i x)) ∧
      (∀ i x, γ.H i ((cone.ι u).H i x) = (cone.ι u').H i (β.H i x)) ∧
      ∀ (i j : ℤ) (h : i + 1 = j) (x : (cone u).H i),
        cone.δ u' h (γ.H i x) = a.H j (cone.δ u h x) := by
  have semi : (β.comp u).Semilinear σ := by
    intro i r x
    exact (congrArg (β.f i) ((Fact.out : u.Linear R) i r x)).trans (hβ.semilinear i r _)
  obtain ⟨P', _, a, u', term, lin, w⟩ := semi.exists_extend
  have : Fact (u'.Linear A) := ⟨lin⟩
  have r := term.rbc p.isLE p.flat
  have ha (i) : IsBC σ (a.H i) := by
    refine r.isBC i (.inr fun j _ => ?_)
    by_cases hj : j = n
    · subst j; have := p.free; infer_instance
    have := p.vanish j hj
    infer_instance
  refine ⟨P', _, u', this, a, cone.map a β w, ha,
    fun i hi => have := p.vanish i hi; (ha i).subsingleton_target, cone.rbc_map w r hβ,
    fun i x => H_square w.symm i x, fun i x => H_square (cone.map_ι a β w) i x,
    fun i j h x => cone.naturality a β w h x⟩

variable [IsLocalRing A]

/-- The property of `β : X → X'`, thought of as the reduction of `X` to the residue field, that is
proved in `injOne`: suppose that one class `x₀` spans `H⁰(X')`. Then a map `P → H¹(X)` from a finite
free module, for which `k ⊗ P → H¹(X')` is bijective, is injective. -/
def InjOne (A : Type) [CommRing A] [IsLocalRing A] {X X' : Cx.{0}} [X.Scalar A]
    (β : X ⟶ₖ X') : Prop :=
  ∀ {P : Type} [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Free A P]
    (δ : P →ₗ[A] X.H 1), (∀ y, ∃ p, β.H 1 (δ p) = y) →
    (∀ p, β.H 1 (δ p) = 0 → p ∈ (maximalIdeal A • ⊤ : Submodule A P)) →
    ∀ x₀ : X.H 0, (∀ y, ∃ a : A, β.H 0 (a • x₀) = y) → Injective δ

/-- `InjOne` only depends on `H⁰` and `H¹` of the reduction. -/
lemma InjOne.of_square {X X' W W' : Cx.{0}} [X.Scalar A] [W.Scalar A] {β : X ⟶ₖ X'}
    {γ : W ⟶ₖ W'} (h : InjOne A γ) {a : X ⟶ₖ W} {b : X' ⟶ₖ W'} (ha : a.Linear A)
    (w : γ.comp a = b.comp β)
    (hb₀ : Bijective (b.H 0)) (hb₁ : Bijective (b.H 1)) :
    InjOne A β := by
  have w' := H_square w
  intro P _ _ _ _ δ h₁ h₂ x₀ h₀
  have := h ((a.HLinear ha 1) ∘ₗ δ) (fun y => ?_) (fun p hp => h₂ p (hb₁.1 ?_)) (a.H 0 x₀)
    (fun y => ?_)
  · exact fun p q e => this (congrArg (a.H 1) e)
  · obtain ⟨y, rfl⟩ := hb₁.2 y
    obtain ⟨p, rfl⟩ := h₁ y
    exact ⟨p, w' 1 _⟩
  · rw [map_zero]
    exact (w' 1 _).symm.trans hp
  · obtain ⟨y, rfl⟩ := hb₀.2 y
    obtain ⟨r, rfl⟩ := h₀ y
    exact ⟨r, by rw [← ha.H_smul]; exact w' 0 _⟩

/-- For an `IsBC` map along the residue map, the kernel is `𝔪 M`. -/
lemma eq_zero_iff {k : Type} [Field k] {τ : A →+* k} (hτ : Surjective τ) {M N : Type}
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module k N] {f : M → N} (h : IsBC τ f)
    (x : M) :
    f x = 0 ↔ x ∈ (maximalIdeal A • ⊤ : Submodule A M) := by
  rw [h.eq_zero_iff_of_surjective hτ,
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective τ hτ)]

variable {k : Type} [Field k] {τ : A →+* k}

omit [IsLocalRing A] in
/-- Peeling off `Hⁿ`, the highest cohomology module, leaves cohomology in degrees `< n`. -/
lemma cone_high {n : ℤ} {P X : Cx.{0}} [P.Scalar A] {u : P ⟶ₖ X} (p : Peel A n u)
    (hn : ∀ j, n < j → Subsingleton (X.H j)) (j : ℤ) (hj : n ≤ j) :
    Subsingleton ((cone u).H j) := by
  rcases hj.eq_or_lt with rfl | hj
  · exact p.killed
  · have := hn j hj
    exact (p.iso (by omega) (by omega)).2.subsingleton

/-- `injOne` for a complex with cohomology in degrees at most `2`: then `X` is built from
`N = H⁰(cone v)`, finite over `A`, and from finite free modules `G` and `F` in degrees `1` and `2`,
and the claim is `ker_le_of_residue` for `N × P → G → F`. -/
lemma injOne_of_two [IsNoetherianRing R] (hτ : Surjective τ) {X₀ X X' : Cx.{0}} [X₀.Scalar R]
    [X.Scalar A] [X'.Scalar k] (fin : IsHFinite R X₀)
    (high : ∀ j, 2 < j → Subsingleton (X₀.H j)) {α : X₀ ⟶ₖ X} {β : X ⟶ₖ X'} (hα : α.RBC σ)
    (hβ : β.RBC τ) : InjOne A β := by
  -- peel `H²`
  obtain ⟨F₀, _, u₀, _, p₀⟩ := peel (fin.finite 2)
  obtain ⟨F, _, u, _, p, γ₀, hγ₀⟩ := exists_peel p₀ high hα
  obtain ⟨F', _, u', _, a, b, ha, va, hb, -, wι, wδ⟩ := exists_bc p hβ
  -- peel `H¹` of the cone
  have fin₁ := p₀.cone_finite fin
  have high₁ : ∀ j, 1 < j → Subsingleton ((cone u₀).H j) :=
    fun j hj => cone_high p₀ high j (by omega)
  obtain ⟨G₀, _, v₀, _, q₀⟩ := peel (fin₁.finite 1)
  obtain ⟨G, _, v, _, q, ε₀, hε₀⟩ := exists_peel q₀ high₁ hγ₀
  obtain ⟨G', _, v', _, c, d, hc, vc, hd, wv, wι', wδ'⟩ := exists_bc q hb
  have high₂ : ∀ j, 0 < j → Subsingleton ((cone v₀).H j) :=
    fun j hj => cone_high q₀ high₁ j (by omega)
  have flat₂ : ∀ j, 0 < j → Module.Flat A ((cone v).H j) := by
    intro j hj
    have := high₂ j hj
    have := (hε₀.isBC j (.inr fun i hi =>
      have := high₂ i (by omega); inferInstance)).subsingleton_target
    infer_instance
  have bcN : IsBC τ (d.H 0) := hd.isBC 0 (.inr flat₂)
  have finN : Module.Finite A ((cone v).H 0) := by
    have := (q₀.cone_finite fin₁).finite 0
    exact (hε₀.isBC 0 (.inr fun i hi => have := high₂ i hi; inferInstance)).finite
  have := p.finite
  have := p.free
  have := q.finite
  have := q.free
  -- the complex `H⁰(cone v) → H¹(G) → H²(F)`
  let bl : (cone v).H 0 →ₗ[A] G.H 1 := { cone.δ v (zero_add 1) with map_smul' := cone.δ_smul _ }
  let vl : G.H 1 →ₗ[A] (cone u).H 1 := v.HLinear Fact.out 1
  let dl : (cone u).H 1 →ₗ[A] F.H 2 :=
    { cone.δ u (one_add_one_eq_two) with map_smul' := cone.δ_smul _ }
  let ιl : X.H 1 →ₗ[A] (cone u).H 1 := (cone.ι u).HLinear cone.linear_ι 1
  have hvb (x) : vl (bl x) = 0 := ((cone.les v).left (zero_add 1) _).mpr ⟨x, rfl⟩
  have hdι (x) : dl (ιl x) = 0 := ((cone.les u).right one_add_one_eq_two _).mpr ⟨x, rfl⟩
  have hv0 (g) (hg : vl g = 0) : ∃ x, bl x = g := ((cone.les v).left (zero_add 1) _).mp hg
  intro P _ _ _ _ δ h₁ h₂ x₀ h₀
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property vl (ιl ∘ₗ δ) q.surjective
  have hφ' (x) : vl (φ x) = ιl (δ x) := LinearMap.congr_fun hφ x
  let ψ : ((cone v).H 0 × P) →ₗ[A] G.H 1 := bl.coprod φ
  let n₀ : (cone v).H 0 := (cone.ι v).H 0 ((cone.ι u).H 0 x₀)
  have hn₀ : bl n₀ = 0 := ((cone.les v).right (zero_add 1) _).mpr ⟨_, rfl⟩
  have key := ker_le_of_residue ψ (dl ∘ₗ vl) ?_ ?_ (Submodule.span A {(n₀, 0)}) ?_ ?_
  · -- conclusion
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨n, hn⟩ := hv0 (φ x) (by rw [hφ', hx, map_zero])
    have h := key (x := (-n, x)) (by
      rw [LinearMap.mem_ker, LinearMap.coprod_apply, map_neg, hn, neg_add_cancel])
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp h
    simpa using (congrArg Prod.snd hr).symm
  · ext x
    · simp [ψ, hvb]
    · simp [ψ, hφ', hdι]
  · intro g hg
    rw [← eq_zero_iff hτ (ha 2)] at hg
    have h' : cone.δ u' one_add_one_eq_two (v'.H 1 (c.H 1 g)) = 0 := by
      rw [← wv, wδ]; exact hg
    obtain ⟨y, hy⟩ := ((cone.les u').right one_add_one_eq_two _).mp h'
    obtain ⟨x, rfl⟩ := h₁ y
    have h2 : v'.H 1 (c.H 1 (g - φ x)) = 0 := by
      rw [map_sub, map_sub, ← hy, ← wι, ← wv 1 (φ x), sub_eq_zero]
      exact congrArg (b.H 1) (hφ' x).symm
    obtain ⟨n', hn'⟩ := ((cone.les v').left (zero_add 1) _).mp h2
    obtain ⟨n, rfl⟩ := bcN.surjective hτ n'
    refine ⟨(n, x), ?_⟩
    rw [← eq_zero_iff hτ (hc 1), LinearMap.coprod_apply, add_comm, ← sub_sub, map_sub, ← hn',
      wδ', sub_eq_zero]
    rfl
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.coprod_apply, hn₀,
      map_zero, add_zero]
  · rintro ⟨n, x⟩ hnx
    rw [← eq_zero_iff hτ (hc 1), LinearMap.coprod_apply, map_add] at hnx
    have hb0 : c.H 1 (bl n) = cone.δ v' (zero_add 1) (d.H 0 n) := (wδ' _ _ _ _).symm
    have h3 : (cone.ι u').H 1 (β.H 1 (δ x)) = 0 := by
      have h := congrArg (v'.H 1) hnx
      rw [map_add, map_zero, hb0, ((cone.les v').left (zero_add 1) _).mpr ⟨_, rfl⟩, zero_add,
        ← wv] at h
      rw [← wι, ← h]
      exact congrArg (b.H 1) (hφ' x).symm
    have hx : x ∈ (maximalIdeal A • ⊤ : Submodule A P) :=
      h₂ x ((inj_of_exact_zero ((cone.les u').mid 1) (va 1 (by norm_num)))
        (h3.trans (map_zero _).symm))
    have hφx : c.H 1 (φ x) = 0 := by
      rw [eq_zero_iff hτ (hc 1)]
      have := Submodule.mem_map_of_mem (f := φ) hx
      rw [Submodule.map_smul''] at this
      exact Submodule.smul_mono le_rfl le_top this
    rw [hφx, add_zero, hb0] at hnx
    obtain ⟨w, hw⟩ := ((cone.les v').right (zero_add 1) _).mp hnx
    obtain ⟨y, rfl⟩ := surj_of_exact_zero ((cone.les u').right (zero_add 1))
      (va 1 (by norm_num)) w
    obtain ⟨r, rfl⟩ := h₀ y
    refine ⟨r • (n₀, 0), Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    have hn : n - r • n₀ ∈ (maximalIdeal A • ⊤ : Submodule A ((cone v).H 0)) := by
      rw [← eq_zero_iff hτ bcN, map_sub, ← hw, sub_eq_zero, ← wι, ← wι']
      congr 1
      rw [cone.linear_ι.H_smul, cone.linear_ι.H_smul]
    rw [Prod.smul_mk, smul_zero, Prod.mk_sub_mk, sub_zero]
    have h4 := Submodule.mem_map_of_mem (f := LinearMap.inl A ((cone v).H 0) P) hn
    have h5 := Submodule.mem_map_of_mem (f := LinearMap.inr A ((cone v).H 0) P) hx
    rw [Submodule.map_smul''] at h4 h5
    have h6 := add_mem (Submodule.smul_mono le_rfl le_top h4)
      (Submodule.smul_mono le_rfl le_top h5)
    simpa only [LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk, add_zero,
      zero_add] using h6

/-- Let `X` be the derived base change to a local ring `A` of a complex with finite cohomology over
a noetherian ring, and let `X → X'` be its derived reduction to the residue field `k`. If one class
of `H⁰(X)` spans `H⁰(X')`, then a map `P → H¹(X)` from a finite free module, for which
`k ⊗ P → H¹(X')` is bijective, is injective. -/
theorem injOne [IsNoetherianRing R] (hτ : Surjective τ) {X₀ X X' : Cx.{0}} [X₀.Scalar R]
    [X.Scalar A] [X'.Scalar k] (fin : IsHFinite R X₀) {α : X₀ ⟶ₖ X} {β : X ⟶ₖ X'}
    (hα : α.RBC σ) (hβ : β.RBC τ) : InjOne A β := by
  obtain ⟨n, hn, high⟩ : ∃ n : ℤ, 2 ≤ n ∧ ∀ j, n < j → Subsingleton (X₀.H j) := by
    obtain ⟨n, hn⟩ := fin.above
    exact ⟨_, le_max_left _ n, fun j hj => hn j (by omega)⟩
  induction n, hn using Int.leInduction generalizing X₀ X X' with
  | base => exact injOne_of_two hτ fin high hα hβ
  | succ n hn ih =>
    obtain ⟨F₀, _, u₀, _, p₀⟩ := peel (fin.finite (n + 1))
    obtain ⟨F, _, u, _, p, γ₀, hγ₀⟩ := exists_peel p₀ high hα
    obtain ⟨F', _, u', _, a, b, ha, va, hb, w⟩ := p.bc hβ
    exact InjOne.of_square (ih (p₀.cone_finite fin) hγ₀ hb
      (fun j hj => cone_high p₀ high j (by omega))) cone.linear_ι w
      (cone.bijective_ι (va _ (by omega)) (va _ (by omega)))
      (cone.bijective_ι (va _ (by omega)) (va _ (by omega)))

/-- Let `X` be the derived base change to a local ring `A` of a complex with finite cohomology over
a noetherian ring, and let `f : X → Y` be a map whose cone is a finite flat `A`-module in degree
`0`. Let `f' : X' → Y'` be its derived reduction to the residue field `k`, and suppose that
`dim H⁰(Y') = 1`, `H¹(Y') = 0`, and that some class of `H⁰(X)` is not zero in `H⁰(X')`. Then
`H⁰(X) → H⁰(Y)` is onto. -/
theorem surjective_H_zero [IsNoetherianRing R] (hτ : Surjective τ) {X₀ X X' Y Y' : Cx.{0}}
    [X₀.Scalar R] [X.Scalar A] [X'.Scalar k] [Y.Scalar A] [Y'.Scalar k] (fin : IsHFinite R X₀)
    {α : X₀ ⟶ₖ X} {β : X ⟶ₖ X'} {γ : Y ⟶ₖ Y'} (hα : α.RBC σ) (hβ : β.RBC τ) (hγ : γ.RBC τ)
    {f : X ⟶ₖ Y} {f' : X' ⟶ₖ Y'} [Fact (f.Linear A)] [Fact (f'.Linear k)]
    (w : f'.comp β = γ.comp f) (hv : ∀ i, i ≠ 0 → Subsingleton ((cone f).H i))
    (hfin : Module.Finite A ((cone f).H 0)) (hflat : Module.Flat A ((cone f).H 0))
    (h0 : Module.finrank k (Y'.H 0) = 1) (h1 : Subsingleton (Y'.H 1))
    (x₀ : X.H 0) (hx₀ : β.H 0 x₀ ≠ 0) : Surjective (f.H 0) := by
  have hc : (cone.map β γ w).RBC τ := cone.rbc_map w hβ hγ
  have flat (i) : Module.Flat A ((cone f).H i) := by
    by_cases hi : i = 0
    · subst hi; exact hflat
    · have := hv i hi; infer_instance
  have bc (i) : IsBC τ ((cone.map β γ w).H i) := hc.isBC i (.inr fun j _ => flat j)
  have : Module.Free A ((cone f).H 0) := Module.free_of_flat_of_isLocalRing
  -- over the residue field, `H⁰(f')` is bijective
  have hinj : Injective (f'.H 0) := by
    refine inj_of_exact_zero ((cone.les f').left (neg_add_cancel 1)) ?_
    have := hv (-1) (by norm_num)
    exact (bc (-1)).subsingleton_target
  have hsurj (y : Y'.H 0) : ∃ c : k, f'.H 0 (c • β.H 0 x₀) = y := by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (f'.H 0 (β.H 0 x₀))
      (fun h => hx₀ (hinj (h.trans (map_zero _).symm)))).mp h0 y
    exact ⟨c, by rw [(Fact.out : f'.Linear k).H_smul, hc]⟩
  have hδ (x) : cone.δ f' (zero_add 1) ((cone.map β γ w).H 0 x) =
      β.H 1 (cone.δ f (zero_add 1) x) := cone.naturality β γ w (zero_add 1) x
  have key := injOne hτ fin hα hβ
    (P := (cone f).H 0) { cone.δ f (zero_add 1) with map_smul' := cone.δ_smul _ }
    (fun y => ?_) (fun p hp => ?_) x₀ (fun y => ?_)
  · -- so `H⁰(Y) → H⁰(cone f)` is zero
    intro y
    refine ((cone.les f).mid 0 y).mp (key ?_)
    exact (((cone.les f).right (zero_add 1) _).mpr ⟨y, rfl⟩).trans (map_zero _).symm
  · obtain ⟨z, rfl⟩ := surj_of_exact_zero ((cone.les f').left (zero_add 1)) h1 y
    obtain ⟨x, rfl⟩ := (bc 0).surjective hτ z
    exact ⟨x, (hδ x).symm⟩
  · rw [← eq_zero_iff hτ (bc 0)]
    obtain ⟨y, hy⟩ := ((cone.les f').right (zero_add 1) _).mp ((hδ p).trans hp)
    obtain ⟨c, rfl⟩ := hsurj y
    rw [← hy]
    exact ((cone.les f').mid 0 _).mpr ⟨_, rfl⟩
  · obtain ⟨c, hc⟩ := hsurj (f'.H 0 y)
    obtain ⟨r, rfl⟩ := hτ c
    exact ⟨r, by rw [hβ.semilinear.H_smul]; exact hinj hc⟩

end Cx

end SectionConjecture.LocalBaseChange
