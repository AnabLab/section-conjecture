import SectionConjecture.Masser.S8.Poincare.Regular.Rational
import SectionConjecture.Masser.S5.Coordinates.Ideal
import SectionConjecture.Masser.S7.Philippon.Translate
import OAI.NumberTheory.RankCircuits.EC.Extend
import Mathlib.RingTheory.Localization.Cardinality

/-!
# S8b (v). Regularity of the Poincaré projections: generic points

For a subfield `L ⊆ ℂ`, a point `x` of `E` is *generic over `L`* if every form with
coefficients in `L` vanishing at `x` vanishes on `E`.

* `exists_isGeneric`: if `L ⊇ ℚ̄` is countable, generic points exist. Let `P = I(E)`,
  prime as `E` is irreducible, and `M` an algebraic closure of the fraction field of
  `ℂ[X_σ]/P`; then `#M = 𝔠`, so the embeddings `L ⊆ ℂ` and `L → ℂ → M` extend to an
  isomorphism `G : ℂ ≃ M` (`extend_pair_inj`), and `x = G⁻¹(X)` is generic.
* `exists_isGeneric_ne`: hence every nonempty open subset of `E` contains generic points.
* `IsGeneric.add`: translating by a point with coordinates in `L` preserves genericity.
* `exists_act_eq_of_isGeneric`: two generic points over `ℚ̄` are conjugate under
  `Aut(ℂ / ℚ̄)`; the dehomogenized kernels agree, and `extend_pair_inj` again extends the
  isomorphism.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open MvPolynomial OAI.NumberTheory.ShaFiniteness Cardinal

namespace SectionConjecture.Masser.S8b

noncomputable section

/-! ## Polynomials with coefficients in a subfield -/

section PolyIn

variable {τ : Type} {L L' : IntermediateField ℚ ℂ}

variable (τ L) in
/-- The polynomials with coefficients in `L`. -/
def polyIn : Subring (MvPolynomial τ ℂ) := (map (algebraMap L ℂ)).range

theorem mem_polyIn {p : MvPolynomial τ ℂ} : p ∈ polyIn τ L ↔ ∀ m, p.coeff m ∈ L := by
  classical
  rw [polyIn, RingHom.mem_range, ← Set.mem_range, mem_range_map_iff_coeffs_subset]
  constructor
  · intro h m
    by_cases hm : p.coeff m = 0
    · rw [hm]
      exact zero_mem L
    · obtain ⟨c, hc⟩ := h (coeff_mem_coeffs m hm)
      rw [MvPolynomial.coeff, ← hc]
      exact c.2
  · rintro h _ hc
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hc
    exact ⟨⟨_, h m⟩, rfl⟩

theorem C_mem_polyIn {c : ℂ} (hc : c ∈ L) : (C c : MvPolynomial τ ℂ) ∈ polyIn τ L :=
  mem_polyIn.mpr fun m => by
    classical
    rw [MvPolynomial.coeff, coeff_C]
    split_ifs
    exacts [hc, zero_mem L]

theorem X_mem_polyIn (i : τ) : (X i : MvPolynomial τ ℂ) ∈ polyIn τ L :=
  ⟨X i, map_X _ _⟩

theorem bind₁_mem_polyIn {τ' : Type} {g : τ' → MvPolynomial τ ℂ} {p : MvPolynomial τ' ℂ}
    (hp : p ∈ polyIn τ' L) (hg : ∀ i, g i ∈ polyIn τ L) : bind₁ g p ∈ polyIn τ L :=
  eval₂_mem (fun m _ => C_mem_polyIn (mem_polyIn.mp hp m)) hg

theorem polyIn_mono (h : L ≤ L') : polyIn τ L ≤ polyIn τ L' := fun _ hp =>
  mem_polyIn.mpr fun m => h (mem_polyIn.mp hp m)

theorem mem_polyIn_alg {p : MvPolynomial τ ℂ} (hp : ∀ m, IsAlgebraic ℚ (p.coeff m)) :
    p ∈ polyIn τ alg :=
  mem_polyIn.mpr fun m => mem_algebraicClosure_iff.mpr (hp m)

theorem eval_mem_of_mem_polyIn {p : MvPolynomial τ ℂ} (hp : p ∈ polyIn τ L) {v : τ → ℂ}
    (hv : ∀ i, v i ∈ L) : eval v p ∈ L :=
  eval_mem (fun m _ => mem_polyIn.mp hp m) hv

end PolyIn

/-! ## Countable fields containing `ℚ̄` -/

section Fields

/-- The field generated over `ℚ̄` by `s`. -/
def fieldOf (s : Set ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ((alg : Set ℂ) ∪ s)

theorem alg_le_fieldOf (s : Set ℂ) : alg ≤ fieldOf s := fun _ hz =>
  IntermediateField.subset_adjoin ℚ _ (Or.inl hz)

theorem subset_fieldOf (s : Set ℂ) : s ⊆ fieldOf s := fun _ hz =>
  IntermediateField.subset_adjoin ℚ _ (Or.inr hz)

theorem fieldOf_mono {s t : Set ℂ} (h : s ⊆ t) : fieldOf s ≤ fieldOf t :=
  IntermediateField.adjoin.mono ℚ _ _ (Set.union_subset_union_right _ h)

theorem countable_alg : (alg : Set ℂ).Countable := by
  have : #(alg : IntermediateField ℚ ℂ) ≤ ℵ₀ :=
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ (algebraicClosure ℚ ℂ)).trans
      (max_le Cardinal.mk_le_aleph0 le_rfl)
  exact Set.countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp this)

theorem countable_fieldOf {s : Set ℂ} (hs : s.Countable) : Countable (fieldOf s) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (IntermediateField.cardinalMk_adjoin_le ℚ _).trans (sup_le (sup_le
    Cardinal.mk_le_aleph0 ?_) le_rfl)
  exact Cardinal.mk_le_aleph0_iff.mpr (countable_alg.union hs).to_subtype

theorem countable_algField : Countable (alg : IntermediateField ℚ ℂ) :=
  countable_alg.to_subtype

end Fields

/-! ## Laws with algebraic coefficients -/

section Law

variable {σ : Type} [Fintype σ]

/-- A complete system of addition laws with algebraic coefficients. -/
structure QLaw (E : ProjGroup σ) where
  /-- The index type. -/
  J : Type
  [fintype : Fintype J]
  /-- The degree in the first variable. -/
  a : ℕ
  /-- The degree in the second variable. -/
  b : ℕ
  /-- The laws. -/
  F : J → σ → MvPolynomial (σ ⊕ σ) ℂ
  isAlg : ∀ j i m, IsAlgebraic ℚ ((F j i).coeff m)
  isWH : ∀ j i, (F j i).IsWeightedHomogeneous (S7b.biWeight σ) (a, b)
  cover : ∀ x y : E.G, ∃ j, (fun i => eval (Sum.elim (E.ι x).rep (E.ι y).rep) (F j i)) ≠ 0
  represents : ∀ x y j (h : (fun i => eval (Sum.elim (E.ι x).rep (E.ι y).rep) (F j i)) ≠ 0),
    PS.mk _ h = E.ι (x + y)

attribute [instance] QLaw.fintype

/-- The addition law over `ℚ̄`. -/
def qlaw {E : ProjGroup σ} (hQ : E.IsDefinedOverQbar) : QLaw E :=
  Classical.choice <| by
    obtain ⟨J, hJ, a, b, F, hF, hW, hc, hr⟩ := hQ.2.2.1
    exact ⟨@QLaw.mk σ _ E J hJ a b F hF hW hc hr⟩

namespace QLaw

variable {E : ProjGroup σ} (L : QLaw E)

/-- The law with the second variable specialised at the vector `c`. -/
def spec (j : L.J) (c : σ → ℂ) (i : σ) : MvPolynomial σ ℂ :=
  aeval (Sum.elim X fun k => C (c k)) (L.F j i)

theorem eval_spec (j : L.J) (c : σ → ℂ) (i : σ) (v : σ → ℂ) :
    eval v (L.spec j c i) = eval (Sum.elim v c) (L.F j i) := by
  rw [spec, ← aeval_eq_eval, ← aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1
  congr 1
  funext k
  rcases k with k | k <;> simp

theorem isHomogeneous_spec (j : L.J) (c : σ → ℂ) (i : σ) :
    (L.spec j c i).IsHomogeneous L.a :=
  S7b.AddLawData.isHomogeneous_aeval_sumElim (L.isWH j i) c

theorem spec_mem_polyIn {K : IntermediateField ℚ ℂ} (hK : alg ≤ K) (j : L.J) {c : σ → ℂ}
    (hc : ∀ k, c k ∈ K) (i : σ) : L.spec j c i ∈ polyIn σ K := by
  rw [spec, aeval_eq_bind₁]
  refine bind₁_mem_polyIn (polyIn_mono hK (mem_polyIn_alg (L.isAlg j i))) ?_
  rintro (k | k)
  · exact X_mem_polyIn k
  · exact C_mem_polyIn (hc k)

/-- The pull-back of `q` along the translation by the vector `c`. -/
def pull (j : L.J) (c : σ → ℂ) (q : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  bind₁ (L.spec j c) q

theorem isHomogeneous_pull (j : L.J) (c : σ → ℂ) {q : MvPolynomial σ ℂ} {d : ℕ}
    (hq : q.IsHomogeneous d) : (L.pull j c q).IsHomogeneous (L.a * d) := by
  rw [pull, ← aeval_eq_bind₁]
  exact hq.aeval _ fun i => L.isHomogeneous_spec j c i

theorem eval_pull (j : L.J) (c : σ → ℂ) (q : MvPolynomial σ ℂ) (v : σ → ℂ) :
    eval v (L.pull j c q) = eval (fun i => eval (Sum.elim v c) (L.F j i)) q := by
  rw [pull, ← aeval_eq_eval, aeval_bind₁]
  simp only [aeval_eq_eval, L.eval_spec]

theorem pull_mem_polyIn {K : IntermediateField ℚ ℂ} (hK : alg ≤ K) (j : L.J) {c : σ → ℂ}
    (hc : ∀ k, c k ∈ K) {q : MvPolynomial σ ℂ} (hq : q ∈ polyIn σ K) :
    L.pull j c q ∈ polyIn σ K :=
  bind₁_mem_polyIn hq fun i => L.spec_mem_polyIn hK j hc i

/-- A form vanishes at `x + y` iff all its pull-backs by `y` vanish at `x`. -/
theorem eval_add_eq_zero_iff {q : MvPolynomial σ ℂ} {d : ℕ} (hq : q.IsHomogeneous d)
    (x y : E.G) :
    eval (E.ι (x + y)).rep q = 0 ↔ ∀ j, eval (E.ι x).rep (L.pull j (E.ι y).rep q) = 0 := by
  simp only [L.eval_pull]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨c, rfl⟩ : ∃ c, q = C c :=
      ⟨q.coeff 0, totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hq.totalDegree_le)⟩
    obtain ⟨j, -⟩ := L.cover x y
    simp only [eval_C]
    exact ⟨fun h _ => h, fun h => h j⟩
  · have h00 : eval (0 : σ → ℂ) q = 0 := by
      have := eval_smul_of_isHomogeneous hq (0 : ℂ) (0 : σ → ℂ)
      simpa [zero_pow hd.ne'] using this
    constructor
    · intro h j
      by_cases h0 : (fun i => eval (Sum.elim (E.ι x).rep (E.ι y).rep) (L.F j i)) = 0
      · rw [h0, h00]
      · exact (PS.eval_rep_eq_zero_iff hq (L.represents x y j h0)).mp h
    · intro h
      obtain ⟨j, hj⟩ := L.cover x y
      exact (PS.eval_rep_eq_zero_iff hq (L.represents x y j hj)).mpr (h j)

end QLaw

end Law

/-! ## Generic points -/

variable {σ : Type} [Fintype σ]

/-- `x` is generic over `L`: forms with coefficients in `L` vanishing at `x` vanish on `E`. -/
def IsGeneric (E : ProjGroup σ) (L : IntermediateField ℚ ℂ) (x : E.G) : Prop :=
  ∀ (p : MvPolynomial σ ℂ) (n : ℕ), p ∈ polyIn σ L → p.IsHomogeneous n →
    eval (E.ι x).rep p = 0 → ∀ y, eval (E.ι y).rep p = 0

theorem IsGeneric.mono {E : ProjGroup σ} {L L' : IntermediateField ℚ ℂ} (h : L ≤ L')
    {x : E.G} (hx : IsGeneric E L' x) : IsGeneric E L x :=
  fun p n hp => hx p n (polyIn_mono h hp)

section Construction

variable (P : Ideal (MvPolynomial σ ℂ)) [P.IsPrime]

/-- An algebraic closure of the function field of `P`. -/
abbrev QM := AlgebraicClosure (FractionRing (MvPolynomial σ ℂ ⧸ P))

/-- The map from polynomials to `QM P`. -/
def toQM : MvPolynomial σ ℂ →+* QM P :=
  (algebraMap (FractionRing (MvPolynomial σ ℂ ⧸ P)) (QM P)).comp
    ((algebraMap (MvPolynomial σ ℂ ⧸ P) (FractionRing (MvPolynomial σ ℂ ⧸ P))).comp
      (Ideal.Quotient.mk P))

omit [Fintype σ] in
theorem toQM_eq_zero_iff (p : MvPolynomial σ ℂ) : toQM P p = 0 ↔ p ∈ P := by
  simp only [toQM, RingHom.comp_apply]
  rw [map_eq_zero_iff (algebraMap (FractionRing (MvPolynomial σ ℂ ⧸ P)) (QM P))
    (RingHom.injective _),
    map_eq_zero_iff (algebraMap (MvPolynomial σ ℂ ⧸ P) (FractionRing (MvPolynomial σ ℂ ⧸ P)))
    (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

omit [Fintype σ] in
theorem toQM_eq_eval₂ (p : MvPolynomial σ ℂ) :
    toQM P p = eval₂ ((toQM P).comp C) (fun i => toQM P (X i)) p := by
  have : toQM P = eval₂Hom ((toQM P).comp C) (fun i => toQM P (X i)) :=
    ringHom_ext (fun r => by simp) (fun i => by simp)
  conv_lhs => rw [this]
  rfl

theorem mk_QM : #(QM P) = 𝔠 := by
  apply le_antisymm
  · calc #(QM P) ≤ max #(FractionRing (MvPolynomial σ ℂ ⧸ P)) ℵ₀ :=
          Algebra.IsAlgebraic.cardinalMk_le_max _ _
      _ ≤ max #(MvPolynomial σ ℂ ⧸ P) ℵ₀ := by
          gcongr
          exact IsLocalization.cardinalMk_le (nonZeroDivisors _)
      _ ≤ max #(MvPolynomial σ ℂ) ℵ₀ := by
          gcongr
          exact Cardinal.mk_le_of_surjective Ideal.Quotient.mk_surjective
      _ ≤ 𝔠 := by
          refine max_le (MvPolynomial.cardinalMk_le_max.trans ?_) aleph0_le_continuum
          rw [mk_complex]
          exact sup_le (sup_le le_rfl ((lt_aleph0_of_finite σ).le.trans aleph0_le_continuum))
            aleph0_le_continuum
  · rw [← mk_complex]
    exact Cardinal.mk_le_of_injective ((toQM P).comp C).injective

end Construction

variable {E : ProjGroup σ}

/-- **Generic points exist** over countable fields containing `ℚ̄`. -/
theorem exists_isGeneric (hE : E.IsAbelian) (hQ : E.IsDefinedOverQbar)
    (L : IntermediateField ℚ ℂ) [Countable L] (hL : alg ≤ L) : ∃ x, IsGeneric E L x := by
  classical
  set P := PS.vanishingIdeal (Set.range E.ι)
  have : P.IsPrime := PS.isPrime_vanishingIdeal E.isIrreducible
  set φ : ℂ →+* QM P := (toQM P).comp C
  obtain ⟨G, hG⟩ := OAI.NumberTheory.RankCircuits.EC.extend_pair_inj (K := L)
    (L.val.toRingHom) (φ.comp L.val.toRingHom) Subtype.val_injective
    (φ.injective.comp Subtype.val_injective) mk_complex (mk_QM P)
  set v : σ → ℂ := fun i => G.symm (toQM P (X i))
  have key : ∀ p ∈ polyIn σ L, G (eval v p) = toQM P p := by
    intro p hp
    rw [toQM_eq_eval₂]
    change (G : ℂ →+* QM P) (eval₂ (RingHom.id ℂ) v p) = _
    rw [eval₂_comp_left, eval₂_eq, eval₂_eq]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 := hG ⟨p.coeff m, mem_polyIn.mp hp m⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.val_mk,
      RingHom.coe_comp, Function.comp_apply] at h1
    simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, RingHom.id_apply, v,
      RingEquiv.apply_symm_apply, φ] at h1 ⊢
    rw [h1]
  have hv : v ≠ 0 := by
    obtain ⟨i, hi⟩ := PS.exists_rep_ne_zero (E.ι 0)
    intro h0
    apply PS.X_notMem_vanishingIdeal (S := Set.range E.ι) ⟨0, rfl⟩ hi
    rw [← toQM_eq_zero_iff P, ← key _ (X_mem_polyIn i), eval_X, h0]
    simp
  have hmem : PS.mk v hv ∈ Set.range E.ι := by
    obtain ⟨S, hSa, hSh, hS⟩ := hQ.1
    have hcl : closure (Set.range E.ι) = Set.range E.ι := (show IsClosed _ from hE).closure_eq
    rw [← hcl, hS, PS.mk_mem_zeroLocus_iff hSh]
    intro s hs
    have hsP : s ∈ P := by
      obtain ⟨n, hn⟩ := hSh s hs
      refine PS.mem_vanishingIdeal_of_isHomogeneous hn fun x hx => ?_
      have : x ∈ closure (Set.range E.ι) := subset_closure hx
      rw [hS] at this
      exact this s hs
    have hsL : s ∈ polyIn σ L := polyIn_mono hL (mem_polyIn_alg (hSa s hs))
    apply G.injective
    rw [key s hsL, map_zero, (toQM_eq_zero_iff P s).mpr hsP]
  obtain ⟨x, hx⟩ := hmem
  refine ⟨x, fun p n hp hpn h0 y => ?_⟩
  have h1 : eval v p = 0 := (PS.eval_rep_eq_zero_iff hpn hx.symm).mp h0
  have : p ∈ P := (toQM_eq_zero_iff P p).mp (by rw [← key p hp, h1, map_zero])
  exact PS.eval_eq_zero_of_mem_vanishingIdeal this ⟨y, rfl⟩

/-- Generic points avoiding a form that does not vanish on `E`. -/
theorem exists_isGeneric_ne (hE : E.IsAbelian) (hQ : E.IsDefinedOverQbar) {s : Set ℂ}
    (hs : s.Countable) {q : MvPolynomial σ ℂ} {n : ℕ} (hq : q.IsHomogeneous n)
    (hq' : ∃ y, eval (E.ι y).rep q ≠ 0) :
    ∃ x, IsGeneric E (fieldOf s) x ∧ eval (E.ι x).rep q ≠ 0 := by
  classical
  set t := s ∪ (q.coeffs : Set ℂ)
  have ht : t.Countable := hs.union q.coeffs.finite_toSet.countable
  have := countable_fieldOf ht
  obtain ⟨x, hx⟩ := exists_isGeneric hE hQ (fieldOf t) (alg_le_fieldOf t)
  refine ⟨x, hx.mono (fieldOf_mono Set.subset_union_left), fun h0 => ?_⟩
  have hqL : q ∈ polyIn σ (fieldOf t) := mem_polyIn.mpr fun m => by
    by_cases hm : q.coeff m = 0
    · rw [hm]
      exact zero_mem _
    · exact subset_fieldOf t (Or.inr (coeff_mem_coeffs m hm))
  obtain ⟨y, hy⟩ := hq'
  exact hy (hx q n hqL hq h0 y)

/-- Translation by a point with coordinates in `L` preserves genericity over `L`. -/
theorem IsGeneric.add_of_law (Λ : QLaw E) {L : IntermediateField ℚ ℂ} (hL : alg ≤ L)
    {x : E.G} (hx : IsGeneric E L x) {y : E.G} (hy : ∀ i, (E.ι y).rep i ∈ L) :
    IsGeneric E L (x + y) := by
  intro p n hp hpn h0 z
  have hall : ∀ j, ∀ w, eval (E.ι w).rep (Λ.pull j (E.ι y).rep p) = 0 := fun j =>
    hx _ _ (Λ.pull_mem_polyIn hL j hy hp) (Λ.isHomogeneous_pull j _ hpn)
      ((Λ.eval_add_eq_zero_iff hpn x y).mp h0 j)
  have := (Λ.eval_add_eq_zero_iff hpn (z - y) y).mpr fun j => hall j (z - y)
  rwa [sub_add_cancel] at this

theorem IsGeneric.add (hQ : E.IsDefinedOverQbar) {L : IntermediateField ℚ ℂ} (hL : alg ≤ L)
    {x : E.G} (hx : IsGeneric E L x) {y : E.G} (hy : ∀ i, (E.ι y).rep i ∈ L) :
    IsGeneric E L (x + y) :=
  hx.add_of_law (qlaw hQ) hL hy

/-! ## Conjugacy of generic points -/

omit [Fintype σ] in
/-- Two maps out of a countable domain with the same kernel differ by an automorphism of
`ℂ`. -/
theorem exists_ringEquiv_of_ker_eq {A : Type} [CommRing A] [Countable A]
    (ix iw : A →+* ℂ) (hker : RingHom.ker ix = RingHom.ker iw) :
    ∃ g : ℂ ≃+* ℂ, ∀ q, g (ix q) = iw q := by
  have : Countable (A ⧸ RingHom.ker ix) := Ideal.Quotient.mk_surjective.countable
  have : Nontrivial (A ⧸ RingHom.ker ix) :=
    Ideal.Quotient.nontrivial_iff.mpr (RingHom.ker_ne_top ix)
  let j : A ⧸ RingHom.ker ix →+* ℂ := iw.kerLift.comp (Ideal.quotEquivOfEq hker).toRingHom
  have hj : Function.Injective j :=
    (RingHom.kerLift_injective iw).comp (Ideal.quotEquivOfEq hker).injective
  have hjmk : ∀ q, j (Ideal.Quotient.mk _ q) = iw q := fun q => by
    simp only [j, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      Ideal.quotEquivOfEq_mk, RingHom.kerLift_mk]
  obtain ⟨g, hg⟩ := OAI.NumberTheory.RankCircuits.EC.extend_pair_inj
    (K := A ⧸ RingHom.ker ix) (L := ℂ) (M := ℂ) ix.kerLift j
    (RingHom.kerLift_injective ix) hj mk_complex mk_complex
  refine ⟨g, fun q => ?_⟩
  have := hg (Ideal.Quotient.mk _ q)
  rwa [RingHom.kerLift_mk, hjmk] at this

omit [Fintype σ] in
theorem countable_mvPolynomial_alg [Finite σ] : Countable (MvPolynomial σ alg) := by
  have := countable_algField
  rw [← Cardinal.mk_le_aleph0_iff]
  exact MvPolynomial.cardinalMk_le_max.trans (sup_le (sup_le Cardinal.mk_le_aleph0
    (Cardinal.lt_aleph0_of_finite σ).le) le_rfl)

/-- The dehomogenised evaluation at a point, with coefficients in `ℚ̄`. -/
def dehom (u : σ → ℂ) (i₀ : σ) : MvPolynomial σ alg →+* ℂ :=
  eval₂Hom (algebraMap alg ℂ) fun i => u i / u i₀

omit [Fintype σ] in
theorem eval_homogenize_map {u : σ → ℂ} {i₀ : σ} (hu : u i₀ ≠ 0) (q : MvPolynomial σ alg) :
    eval u (homogenize i₀ (map (algebraMap alg ℂ) q).totalDegree
      (map (algebraMap alg ℂ) q)) =
      u i₀ ^ (map (algebraMap alg ℂ) q).totalDegree * dehom u i₀ q := by
  rw [eval_homogenize i₀ le_rfl hu, eval_map]
  rfl

omit [Fintype σ] in
theorem homogenize_map_mem (i₀ : σ) (q : MvPolynomial σ alg) :
    homogenize i₀ (map (algebraMap alg ℂ) q).totalDegree (map (algebraMap alg ℂ) q) ∈
      polyIn σ alg :=
  mem_polyIn.mpr (coeff_homogenize_mem i₀ _ fun m => by
    rw [MvPolynomial.coeff, coeff_map]
    exact (q.coeff m).2)

theorem dehom_eq_zero_of_isGeneric {x w : E.G} (hx : IsGeneric E alg x) {i₀ : σ}
    (hi₀ : (E.ι x).rep i₀ ≠ 0) (hwi₀ : (E.ι w).rep i₀ ≠ 0) {q : MvPolynomial σ alg}
    (h : dehom (E.ι x).rep i₀ q = 0) : dehom (E.ι w).rep i₀ q = 0 := by
  have hh := isHomogeneous_homogenize i₀ (le_refl (map (algebraMap alg ℂ) q).totalDegree)
  have h1 := eval_homogenize_map hi₀ q
  rw [h, mul_zero] at h1
  have h2 := hx _ _ (homogenize_map_mem i₀ q) hh h1 w
  rw [eval_homogenize_map hwi₀] at h2
  exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hwi₀)

theorem rep_ne_zero_of_isGeneric {x w : E.G} (hw : IsGeneric E alg w) {i₀ : σ}
    (hi₀ : (E.ι x).rep i₀ ≠ 0) : (E.ι w).rep i₀ ≠ 0 := by
  intro h
  apply hi₀
  have := hw (X i₀) 1 (X_mem_polyIn i₀) (isHomogeneous_X ℂ i₀) (by simpa using h) x
  simpa using this

/-- Two points generic over `ℚ̄` are conjugate under `Aut(ℂ / ℚ̄)`. -/
theorem exists_act_eq_of_isGeneric {x w : E.G} (hx : IsGeneric E alg x)
    (hw : IsGeneric E alg w) : ∃ g : ℂ ≃+* ℂ, Fixes g alg ∧ act g (E.ι x) = E.ι w := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (E.ι x).rep_ne_zero
  replace hi₀ : (E.ι x).rep i₀ ≠ 0 := hi₀
  have hwi₀ := rep_ne_zero_of_isGeneric hw hi₀
  have hker : RingHom.ker (dehom (E.ι x).rep i₀) = RingHom.ker (dehom (E.ι w).rep i₀) := by
    ext q
    simp only [RingHom.mem_ker]
    exact ⟨dehom_eq_zero_of_isGeneric hx hi₀ hwi₀, dehom_eq_zero_of_isGeneric hw hwi₀ hi₀⟩
  have := countable_mvPolynomial_alg (σ := σ)
  obtain ⟨g, hgq⟩ := exists_ringEquiv_of_ker_eq _ _ hker
  have hfix : Fixes g alg := fun c hc => by
    have := hgq (C ⟨c, hc⟩)
    simpa [dehom] using this
  have hgu : ∀ i, g ((E.ι x).rep i / (E.ι x).rep i₀) = (E.ι w).rep i / (E.ι w).rep i₀ :=
    fun i => by simpa [dehom] using hgq (X i)
  refine ⟨g, hfix, ?_⟩
  have hgi : g ((E.ι x).rep i₀) ≠ 0 := by simpa using hi₀
  rw [act]
  conv_rhs => rw [← PS.mk_rep (E.ι w)]
  rw [PS.mk_eq_mk_iff]
  refine ⟨Units.mk0 (g ((E.ι x).rep i₀) / (E.ι w).rep i₀) (div_ne_zero hgi hwi₀), ?_⟩
  funext i
  have e := hgu i
  rw [map_div₀, div_eq_div_iff hgi hwi₀] at e
  simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_eq_iff hwi₀, mul_comm]
  exact e.symm

end

end SectionConjecture.Masser.S8b
