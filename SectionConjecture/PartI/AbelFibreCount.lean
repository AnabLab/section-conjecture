import SectionConjecture.PartI.WeilReciprocity
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Counting embeddings in a fibre of a map of curves

For a fixed place in a normal extension, count the embeddings inducing each
place below it by computing the order of the norm of a local uniformizer.
-/

namespace SectionConjecture.AbelKummer

open TauCeti.Place (ramificationIdx ramificationIdx_pos ord_algebraMap_restrict)

noncomputable section

variable {k K L : Type} {M : Type*} [Field k] [Field K] [Field L] [Field M]
  [Algebra k K] [Algebra k L] [Algebra k M] [Algebra K L] [Algebra K M]
  [IsScalarTower k K L] [IsScalarTower k K M] [Algebra.IsIntegral K M]

/-- The pullback of a place by a field embedding is the normalized restriction
of its valuation along that embedding. -/
def comapPlace (V : TauCeti.Place k M) (σ : L →ₐ[K] M) : TauCeti.Place k L := by
  let : Algebra L M := σ.toRingHom.toAlgebra
  let : IsScalarTower K L M := .of_algHom σ
  let : IsScalarTower k L M := .of_algHom (σ.restrictScalars k)
  let : Algebra.IsIntegral L M := Algebra.IsIntegral.tower_top K
  exact V.restrict k L

/-- An element is regular at the pulled back place when its image is regular upstairs. -/
theorem mem_integers_comapPlace_iff (V : TauCeti.Place k M) (σ : L →ₐ[K] M) (x : L) :
    x ∈ (comapPlace V σ).integers ↔ σ x ∈ V.integers := by
  let : Algebra L M := σ.toRingHom.toAlgebra
  let : IsScalarTower K L M := .of_algHom σ
  let : IsScalarTower k L M := .of_algHom (σ.restrictScalars k)
  let : Algebra.IsIntegral L M := Algebra.IsIntegral.tower_top K
  exact V.mem_integers_restrict_iff k L x

/-- An embedding over `K` induces a `k`-algebra homomorphism on the valuation rings
of a place and its pullback. -/
def comapPlaceIntegers (V : TauCeti.Place k M) (σ : L →ₐ[K] M) :
    (comapPlace V σ).integers →ₐ[k] V.integers where
  toRingHom := ((σ.restrictScalars k).comp
    (IsScalarTower.toAlgHom k (comapPlace V σ).integers L)).toRingHom.codRestrict
    V.integers.toSubring fun x ↦ (mem_integers_comapPlace_iff V σ x).mp x.2
  commutes' c := Subtype.ext ((σ.restrictScalars k).commutes c)

/-- The homomorphism of valuation rings induced by an embedding extends to that
embedding on their fraction fields. -/
theorem comp_comapPlaceIntegers (V : TauCeti.Place k M) (σ : L →ₐ[K] M) :
    (IsScalarTower.toAlgHom k V.integers M).comp (comapPlaceIntegers V σ) =
      (σ.restrictScalars k).comp (IsScalarTower.toAlgHom k (comapPlace V σ).integers L) :=
  AlgHom.ext fun _ ↦ rfl

/-- Pullbacks of a place along embeddings over `K` lie over its restriction to `K`. -/
theorem restrict_comapPlace [Algebra.IsIntegral K L]
    (V : TauCeti.Place k M) (σ : L →ₐ[K] M) :
    (comapPlace V σ).restrict k K = V.restrict k K := by
  rw [TauCeti.Place.restrict_eq_iff_integers_le]
  intro x hx
  rw [mem_integers_comapPlace_iff, σ.commutes]
  exact (V.mem_integers_restrict_iff k K x).mp hx

private theorem exists_ord_comapPlace (V : TauCeti.Place k M) (σ : L →ₐ[K] M) :
    ∃ e : ℕ, ∀ x : L, V.ord (σ x) = (e : ℤ) * (comapPlace V σ).ord x := by
  let : Algebra L M := σ.toRingHom.toAlgebra
  let : IsScalarTower K L M := .of_algHom σ
  let : IsScalarTower k L M := .of_algHom (σ.restrictScalars k)
  let : Algebra.IsIntegral L M := Algebra.IsIntegral.tower_top K
  exact ⟨ramificationIdx L V, ord_algebraMap_restrict k L V⟩

variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

omit [Algebra.IsIntegral K M] in
private theorem norm_eq_prod_emb (ι : L →ₐ[K] M) [Normal K M] (t : L) :
    algebraMap K M (Algebra.norm K t) = ∏ σ : L →ₐ[K] M, σ t := by
  let E := AlgebraicClosure M
  have hs (x : L) : ((minpoly K x).map (algebraMap K M)).Splits := by
    rw [← minpoly.algHom_eq ι ι.injective x]
    exact Normal.splits (inferInstance : Normal K M) (ι x)
  let e : (L →ₐ[K] M) ≃ (L →ₐ[K] E) :=
    Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits E M hs
  apply (algebraMap M E).injective
  rw [← IsScalarTower.algebraMap_apply K M E, Algebra.norm_eq_prod_embeddings, map_prod]
  exact Fintype.prod_equiv e.symm (fun σ : L →ₐ[K] E ↦ σ t)
    (fun σ : L →ₐ[K] M ↦ algebraMap M E (σ t)) fun σ ↦ by
      rw [← Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits_apply_apply E M hs, show
        Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits E M hs = e from rfl, e.apply_symm_apply]

variable [IsAlgClosed k] [Normal K M]

private theorem card_comapPlace_eq_ramificationIdx [DecidableEq (TauCeti.Place k L)]
    (hK : TauCeti.IsFunctionField k K) (hL : TauCeti.IsFunctionField k L)
    (ι : L →ₐ[K] M) (V : TauCeti.Place k M) {s : Finset (TauCeti.Place k L)}
    (hs : ∀ Q : TauCeti.Place k L, Q ∈ s ↔ Q.restrict k K = V.restrict k K)
    (Q : TauCeti.Place k L) (hQ : Q ∈ s) :
    (Finset.univ.filter fun σ : L →ₐ[K] M ↦ comapPlace V σ = Q).card = ramificationIdx K Q := by
  classical
  obtain ⟨t, ht0, ht⟩ := TauCeti.Place.exists_ne_zero_forall_mem_ord_eq s
    fun R ↦ if R = Q then 1 else 0
  let P := V.restrict k K
  have hnorm : P.ord (Algebra.norm K t) = 1 := by
    calc
      _ = ∑ R ∈ s, R.ord t := WeilReciprocity.ord_normU hK hL P hs (Units.mk0 t ht0)
      _ = Q.ord t := Finset.sum_eq_single_of_mem Q hQ fun R hR hne ↦
        (ht R hR).trans (ite_eq_right hne)
      _ = 1 := (ht Q hQ).trans (ite_eq_left rfl)
  have hsum : ∑ σ : L →ₐ[K] M, V.ord (σ t) = (ramificationIdx K V : ℤ) := by
    rw [← V.ord_prod Finset.univ (fun σ _ ↦ (map_ne_zero σ).mpr ht0),
      ← norm_eq_prod_emb ι t, ord_algebraMap_restrict k K V, hnorm, mul_one]
  obtain ⟨u, hu⟩ := P.ord_surjective 1
  have hterm (σ : L →ₐ[K] M) :
      (ramificationIdx K Q : ℤ) * V.ord (σ t) =
        if comapPlace V σ = Q then (ramificationIdx K V : ℤ) else 0 := by
    obtain ⟨e, he⟩ := exists_ord_comapPlace V σ
    rw [he, ht _ ((hs _).mpr (restrict_comapPlace V σ))]
    by_cases h : comapPlace V σ = Q
    · have hscale := he (algebraMap K L u)
      rw [σ.commutes, h, ord_algebraMap_restrict k K V, ord_algebraMap_restrict k K Q,
        (hs Q).mp hQ, hu, mul_one, mul_one] at hscale
      rw [ite_eq_left h, ite_eq_left h, mul_one, mul_comm, ← hscale]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]
  have hc : (ramificationIdx K Q : ℤ) * (ramificationIdx K V : ℤ) =
      ((Finset.univ.filter fun σ : L →ₐ[K] M ↦ comapPlace V σ = Q).card : ℤ) *
        (ramificationIdx K V : ℤ) := by
    calc
      _ = ∑ σ : L →ₐ[K] M, (ramificationIdx K Q : ℤ) * V.ord (σ t) := by
        rw [← Finset.mul_sum, hsum]
      _ = _ := by
        rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, ← Finset.sum_filter, Finset.sum_const,
          nsmul_eq_mul]
  exact_mod_cast (mul_right_cancel₀ (Int.ofNat_ne_zero.mpr (ramificationIdx_pos K V).ne') hc).symm

/-- The embeddings into a normal overfield specialize at `V` to the places over its
restriction, each counted with its ramification index. -/
theorem sum_comapPlace_eq_sum_ramificationIdx {A : Type*} [AddCommMonoid A]
    (hK : TauCeti.IsFunctionField k K) (hL : TauCeti.IsFunctionField k L)
    (ι : L →ₐ[K] M) (V : TauCeti.Place k M) {s : Finset (TauCeti.Place k L)}
    (hs : ∀ Q : TauCeti.Place k L, Q ∈ s ↔ Q.restrict k K = V.restrict k K)
    (α : TauCeti.Place k L → A) :
    ∑ σ : L →ₐ[K] M, α (comapPlace V σ) = ∑ Q ∈ s, ramificationIdx K Q • α Q := by
  classical
  let q := comapPlace V (K := K) (L := L)
  have hq (σ : L →ₐ[K] M) (_ : σ ∈ Finset.univ) : q σ ∈ s :=
    (hs _).mpr (restrict_comapPlace V σ)
  change ∑ σ, α (q σ) = _
  rw [← Finset.sum_fiberwise_of_maps_to' hq α]
  refine Finset.sum_congr rfl fun Q hQ ↦ ?_
  rw [Finset.sum_const, card_comapPlace_eq_ramificationIdx hK hL ι V hs Q hQ]

end

end SectionConjecture.AbelKummer
