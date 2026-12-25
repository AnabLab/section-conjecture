import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import OAI.RingTheory.Dimension.KrullDimension
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.Topology.KrullDimension
import SectionConjecture.Standard.GenericNoetherNormalization

/-!
# The fibers of a map of affine domains of finite type over a field

Let `K` be a field, `R → B` a map of finitely generated `K`-algebras with `B` a domain, and
`dim B = n + dim (R ⧸ ker (R → B))`. Every irreducible component of every fiber has dimension at
least `n` (`le_ringKrullDim_fiber_quotient`), and the fibers over the primes not containing some
`f ∈ R` with nonzero image in `B` have dimension at most `n`
(`exists_forall_ringKrullDim_fiber_le`). These are the affine cases of Hartshorne, *Algebraic
Geometry*, II, Exercise 3.22 (b) and (c).

The lower bound combines the dimension formula `ht Q + dim (B ⧸ Q) = dim B` for affine domains
(`height_add_enatTrdeg_quotient`, from openai/math) with the bound `ht Q ≤ ht y + ht (Q ⧸ y B)`
for a prime `Q` over `y` ([Stacks, Tag 00OM], `Ideal.height_le_height_add_of_liesOver`): the
generic point `Q` of a component of the fiber over `y` is minimal over `y B`. The upper bound
uses generic Noether normalization (`exists_algebraicIndependent_isIntegral_smul`): after
inverting `f`, the algebra `B` is integral over a polynomial ring in at most `n` variables over
the image of `R`, and so are its fibers.

The part of the fiber of `Spec S → Spec R` over `y` that lies in `V(I)` is homeomorphic to the
spectrum of `κ(y) ⊗[R] (S ⧸ I)` (`zeroLocusInterPreimageHomeomorphFiber`).
-/

open Algebra.TensorProduct OAI.RingTheory.Dimension PrimeSpectrum Topology

namespace SectionConjecture.Standard

section Fiber

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The kernel of `R → S ⧸ I` is the contraction of `I`. -/
theorem ker_algebraMap_quotient (I : Ideal S) :
    RingHom.ker (algebraMap R (S ⧸ I)) = I.comap (algebraMap R S) := by
  ext r
  rw [RingHom.mem_ker, Ideal.mem_comap, IsScalarTower.algebraMap_apply R S (S ⧸ I),
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]

/-- If `V(I) ⊆ Spec S` has dimension `n` plus that of the closure of its image in `Spec R`, then
`dim (S ⧸ I) = n + dim (R ⧸ ker (R → S ⧸ I))`. -/
theorem ringKrullDim_quotient_eq_add_of_topologicalKrullDim_eq (I : Ideal S) {n : ℕ}
    (hn : topologicalKrullDim (zeroLocus (I : Set S)) =
      n + topologicalKrullDim (closure (comap (algebraMap R S) '' zeroLocus (I : Set S)))) :
    ringKrullDim (S ⧸ I) = n + ringKrullDim (R ⧸ RingHom.ker (algebraMap R (S ⧸ I))) := by
  rwa [closure_image_comap_zeroLocus, Ideal.topologicalKrullDim_zeroLocus,
    Ideal.topologicalKrullDim_zeroLocus, ← ker_algebraMap_quotient] at hn

/-- The part of the fiber of `Spec S → Spec R` over `y` that lies in `V(I)` is the image of the
fiber of `Spec (S ⧸ I) → Spec R` over `y`. -/
theorem image_comap_quotientMk_preimage (I : Ideal S) (y : PrimeSpectrum R) :
    comap (Ideal.Quotient.mk I) '' (comap (algebraMap R (S ⧸ I)) ⁻¹' {y}) =
      zeroLocus (I : Set S) ∩ comap (algebraMap R S) ⁻¹' {y} := by
  have hr : Set.range (comap (Ideal.Quotient.mk I)) = zeroLocus (I : Set S) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  have hc (x : PrimeSpectrum (S ⧸ I)) :
      comap (algebraMap R S) (comap (Ideal.Quotient.mk I) x) = comap (algebraMap R (S ⧸ I)) x :=
    rfl
  ext x
  constructor
  · rintro ⟨x', hx', rfl⟩
    exact ⟨hr ▸ ⟨x', rfl⟩, (hc x').trans hx'⟩
  · rintro ⟨hxI, hxy⟩
    obtain ⟨x', rfl⟩ := hr.symm ▸ hxI
    exact ⟨x', (hc x').symm.trans hxy, rfl⟩

/-- The part of the fiber of `Spec S → Spec R` over `y` that lies in `V(I)` is homeomorphic to
the spectrum of the fiber `κ(y) ⊗[R] (S ⧸ I)` of `R → S ⧸ I`. -/
noncomputable def zeroLocusInterPreimageHomeomorphFiber (I : Ideal S) (y : PrimeSpectrum R) :
    ↥(zeroLocus (I : Set S) ∩ comap (algebraMap R S) ⁻¹' {y}) ≃ₜ
      PrimeSpectrum (y.asIdeal.Fiber (S ⧸ I)) :=
  ((Homeomorph.setCongr (image_comap_quotientMk_preimage I y)).symm.trans
    ((isClosedEmbedding_comap_of_surjective _ _
      Ideal.Quotient.mk_surjective).isEmbedding.homeomorphImage _).symm).trans
    (preimageHomeomorphFiber R (S ⧸ I) y)

/-- The part of the fiber of `Spec S → Spec R` over `y` that lies in `V(I)` has the dimension of
the fiber `κ(y) ⊗[R] (S ⧸ I)`. -/
theorem topologicalKrullDim_zeroLocus_inter_preimage (I : Ideal S) (y : PrimeSpectrum R) :
    topologicalKrullDim ↥(zeroLocus (I : Set S) ∩ comap (algebraMap R S) ⁻¹' {y}) =
      ringKrullDim (y.asIdeal.Fiber (S ⧸ I)) := by
  rw [(zeroLocusInterPreimageHomeomorphFiber I y).isHomeomorph.topologicalKrullDim_eq,
    topologicalKrullDim_eq_ringKrullDim]

/-- The contraction to `S` of a minimal prime `q` of the fiber `κ(y) ⊗[R] S` is minimal over
`y S`. -/
theorem eq_comap_includeRight_of_mem_minimalPrimes (y : Ideal R) [y.IsPrime]
    {q : Ideal (y.Fiber S)} (hq : q ∈ minimalPrimes (y.Fiber S)) (J : Ideal S) [J.IsPrime]
    (hyJ : y.map (algebraMap R S) ≤ J)
    (hJ : J ≤ q.comap (includeRight : S →ₐ[R] y.Fiber S)) :
    J = q.comap (includeRight : S →ₐ[R] y.Fiber S) := by
  have : q.IsPrime := hq.1.1
  set Q := q.comap (includeRight : S →ₐ[R] y.Fiber S)
  have hQy : Q.comap (algebraMap R S) = y := by
    rw [Ideal.over_def q y]
    ext r
    simp [Q, Ideal.mem_comap, Ideal.under]
  have hJy : J.comap (algebraMap R S) = y :=
    le_antisymm (hQy ▸ Ideal.comap_mono hJ) (Ideal.map_le_iff_le_comap.mp hyJ)
  let e := preimageOrderIsoFiber R S ⟨y, inferInstance⟩
  let xJ : comap (algebraMap R S) ⁻¹' {⟨y, inferInstance⟩} :=
    ⟨⟨J, inferInstance⟩, PrimeSpectrum.ext hJy⟩
  let xQ : comap (algebraMap R S) ⁻¹' {⟨y, inferInstance⟩} :=
    ⟨⟨Q, Ideal.comap_isPrime _ _⟩, PrimeSpectrum.ext hQy⟩
  have hxQ : e xQ = ⟨q, this⟩ := e.eq_symm_apply.mp rfl
  have hle : e xJ ≤ e xQ := e.monotone hJ
  rw [hxQ] at hle
  have heq : e xJ = e xQ := by
    rw [hxQ]
    exact le_antisymm hle (hq.2 ⟨(e xJ).isPrime, bot_le⟩ hle)
  exact congrArg (fun x : comap (algebraMap R S) ⁻¹' {⟨y, inferInstance⟩} ↦ x.1.asIdeal)
    (e.injective heq)

/-- If `S` is integral over `R[t₁, …, t_d]` after inverting `f`, then the fibers of `R → S` over
the primes not containing `f` have dimension at most `d`. -/
theorem ringKrullDim_fiber_le_of_isIntegral_smul (y : Ideal R) [y.IsPrime] {d : ℕ}
    (t : Fin d → S) {f : R} (hf : f ∉ y)
    (h : ∀ x : S, ∃ m : ℕ, IsIntegral (Algebra.adjoin R (Set.range t)) (f ^ m • x)) :
    ringKrullDim (y.Fiber S) ≤ d := by
  set T := Algebra.adjoin R (Set.range t)
  let ι : S →ₐ[R] y.Fiber S := includeRight
  let C : Subalgebra y.ResidueField (y.Fiber S) := (MvPolynomial.aeval (ι ∘ t)).range
  have hTC (z : S) (hz : z ∈ T) : ι z ∈ C := by
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ _⟩
    | algebraMap r =>
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R y.ResidueField (y.Fiber S)]
      exact C.algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact C.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact C.mul_mem hx hy
  let φ : T →+* C := RingHom.codRestrict (ι.toRingHom.comp T.val.toRingHom) C
    fun z ↦ hTC z z.2
  have hx (x : S) : IsIntegral C (ι x) := by
    obtain ⟨m, hm⟩ := h x
    have h1 : IsIntegral C (ι (f ^ m • x)) :=
      IsIntegral.map_of_comp_eq φ ι.toRingHom (RingHom.ext fun _ ↦ rfl) hm
    have hu : algebraMap R y.ResidueField (f ^ m) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero _ ((Ideal.algebraMap_residueField_eq_zero).not.mpr hf)
    rw [map_smul, ← algebraMap_smul y.ResidueField] at h1
    have h2 := h1.smul (algebraMap R y.ResidueField (f ^ m))⁻¹
    rwa [smul_smul, inv_mul_cancel₀ hu, one_smul] at h2
  have : Algebra.IsIntegral C (y.Fiber S) := ⟨fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul k x =>
      have : (k ⊗ₜ[R] x : y.Fiber S) = k • ι x := by
        simp [ι, TensorProduct.smul_tmul']
      rw [this]
      exact (hx x).smul k
    | add z w hz hw => exact hz.add hw⟩
  calc ringKrullDim (y.Fiber S) ≤ ringKrullDim C := TauCeti.ringKrullDim_le_of_isIntegral
    _ ≤ ringKrullDim (MvPolynomial (Fin d) y.ResidueField) :=
      ringKrullDim_le_of_surjective (MvPolynomial.aeval (ι ∘ t)).rangeRestrict.toRingHom
        (AlgHom.rangeRestrict_surjective _)
    _ = d := by simp [ringKrullDim_eq_zero_of_field]

end Fiber

section Domain

variable (K : Type*) {R B : Type*} [Field K] [CommRing R] [CommRing B] [IsDomain B]
  [Algebra K R] [Algebra K B] [Algebra R B] [IsScalarTower K R B] [Algebra.FiniteType K R]
  [Algebra.FiniteType K B]

include K in
/-- **Dimension inequality for fibers.** Let `B` be a domain and `R → B` a map of algebras of
finite type over a field. The dimension of `B` is at most that of the image of `R` plus that of
any irreducible component of the fiber over a prime `y` of `R`. -/
theorem ringKrullDim_le_add_ringKrullDim_fiber_quotient (y : Ideal R) [y.IsPrime]
    {q : Ideal (y.Fiber B)} (hq : q ∈ minimalPrimes (y.Fiber B)) :
    ringKrullDim B ≤
      ringKrullDim (R ⧸ RingHom.ker (algebraMap R B)) + ringKrullDim (y.Fiber B ⧸ q) := by
  have : q.IsPrime := hq.1.1
  have : Algebra.FiniteType R B := Algebra.FiniteType.of_restrictScalars_finiteType K R B
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  set p := RingHom.ker (algebraMap R B)
  have : p.IsPrime := RingHom.ker_isPrime _
  have : IsNoetherianRing (R ⧸ p) := Algebra.FiniteType.isNoetherianRing K (R ⧸ p)
  set Q := q.comap (includeRight : B →ₐ[R] y.Fiber B)
  have hQ : Q.IsPrime := Ideal.comap_isPrime _ _
  have hQy : Q.comap (algebraMap R B) = y := by
    rw [Ideal.over_def q y]
    ext r
    simp [Q, Ideal.mem_comap, Ideal.under]
  have hpy : p ≤ y := hQy ▸ Ideal.comap_mono bot_le
  -- The domain `R ⧸ p` and the injective map `R ⧸ p → B`.
  let : Algebra (R ⧸ p) B := (RingHom.kerLift (algebraMap R B)).toAlgebra
  have hcomp : (algebraMap (R ⧸ p) B).comp (Ideal.Quotient.mk p) = algebraMap R B :=
    RingHom.ext fun _ ↦ rfl
  have : IsScalarTower K (R ⧸ p) B := IsScalarTower.of_algebraMap_eq fun k ↦ by
    rw [IsScalarTower.algebraMap_apply K R B k]
    rfl
  have : FaithfulSMul (R ⧸ p) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.kerLift_injective _)
  set y' := y.map (Ideal.Quotient.mk p) with hy'def
  have hy' : y'.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rwa [Ideal.mk_ker])
  have hQy' : Q.LiesOver y' := by
    constructor
    rw [Ideal.under_def, ← Ideal.map_comap_of_surjective (Ideal.Quotient.mk p)
      Ideal.Quotient.mk_surjective (Q.comap _), Ideal.comap_comap, hcomp, hQy]
  -- `Q` is minimal over `y B`, so its image in `B ⧸ y' B` has height zero.
  have hmap : y'.map (algebraMap (R ⧸ p) B) = y.map (algebraMap R B) := by
    rw [hy'def, Ideal.map_map, hcomp]
  have hmin : Q ∈ (y.map (algebraMap R B)).minimalPrimes :=
    ⟨⟨hQ, Ideal.map_le_iff_le_comap.mpr hQy.ge⟩, fun J hJ hJQ ↦
      have := hJ.1
      (eq_comap_includeRight_of_mem_minimalPrimes y hq J hJ.2 hJQ).ge⟩
  have h0 : (Q.map (Ideal.Quotient.mk (y'.map (algebraMap (R ⧸ p) B)))).height = 0 := by
    rw [hmap]
    rw [Ideal.minimalPrimes_eq_comap] at hmin
    obtain ⟨Q', hQ', hQ'Q⟩ := hmin
    have := hQ'.1.1
    rw [← hQ'Q, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    exact Ideal.height_eq_zero_iff.mpr hQ'
  have hht : Q.height ≤ y'.height := by
    simpa [h0] using Ideal.height_le_height_add_of_liesOver y' Q
  -- Dimension formulas and transcendence degrees.
  have hA : y'.height + enatTrdeg K ((R ⧸ p) ⧸ y') = enatTrdeg K (R ⧸ p) :=
    height_add_enatTrdeg_quotient K y'
  have hB : Q.height + enatTrdeg K (B ⧸ Q) = enatTrdeg K B :=
    height_add_enatTrdeg_quotient K Q
  have hAy : enatTrdeg K ((R ⧸ p) ⧸ y') = enatTrdeg K (R ⧸ y) :=
    enatTrdeg_eq_of_algEquiv (DoubleQuot.quotQuotEquivQuotOfLEₐ K hpy)
  let f : B ⧸ Q →ₐ[K] y.Fiber B ⧸ q :=
    Ideal.quotientMapₐ q ((includeRight : B →ₐ[R] y.Fiber B).restrictScalars K) le_rfl
  have hBQ : enatTrdeg K (B ⧸ Q) ≤ enatTrdeg K (y.Fiber B ⧸ q) :=
    enatTrdeg_le_of_injective f (Ideal.quotientMap_injective' (H := le_rfl) le_rfl)
  have hF : enatTrdeg K y.ResidueField + enatTrdeg y.ResidueField (y.Fiber B ⧸ q) =
      enatTrdeg K (y.Fiber B ⧸ q) := enatTrdeg_add_eq K _ _
  rw [enatTrdeg_residueField K y] at hF
  rw [ringKrullDim_eq_enatTrdeg K B, ringKrullDim_eq_enatTrdeg K (R ⧸ p),
    ringKrullDim_eq_enatTrdeg y.ResidueField (y.Fiber B ⧸ q), ← WithBot.coe_add,
    WithBot.coe_le_coe, ← hB, ← hA, hAy, add_assoc]
  exact add_le_add hht (hBQ.trans_eq hF.symm)

include K in
/-- **Lower bound for fibers.** If `dim B = n + dim (R ⧸ ker (R → B))`, then every irreducible
component of every fiber of `R → B` has dimension at least `n`. -/
theorem le_ringKrullDim_fiber_quotient {n : ℕ}
    (hn : ringKrullDim B = n + ringKrullDim (R ⧸ RingHom.ker (algebraMap R B)))
    (y : Ideal R) [y.IsPrime] {q : Ideal (y.Fiber B)} (hq : q ∈ minimalPrimes (y.Fiber B)) :
    (n : WithBot ℕ∞) ≤ ringKrullDim (y.Fiber B ⧸ q) := by
  have h := ringKrullDim_le_add_ringKrullDim_fiber_quotient K y hq
  have : (RingHom.ker (algebraMap R B)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp
    (enatTrdeg_lt_top K (R ⧸ RingHom.ker (algebraMap R B))).ne
  rw [hn, ringKrullDim_eq_enatTrdeg K (R ⧸ RingHom.ker (algebraMap R B)), ← ha] at h
  generalize ringKrullDim (y.Fiber B ⧸ q) = x at h ⊢
  induction x using WithBot.recBotCoe with
  | bot => simp at h
  | coe e =>
    rw [add_comm] at h
    norm_cast at h ⊢
    exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top a)).mp h

include K in
/-- **Upper bound for fibers.** If `dim B = n + dim (R ⧸ ker (R → B))`, then there is `f ∈ R`
with nonzero image in `B` such that the fibers of `R → B` over the primes not containing `f` have
dimension at most `n`. -/
theorem exists_forall_ringKrullDim_fiber_le {n : ℕ}
    (hn : ringKrullDim B = n + ringKrullDim (R ⧸ RingHom.ker (algebraMap R B))) :
    ∃ f : R, algebraMap R B f ≠ 0 ∧
      ∀ (y : Ideal R) [y.IsPrime], f ∉ y → ringKrullDim (y.Fiber B) ≤ n := by
  have : Algebra.FiniteType R B := Algebra.FiniteType.of_restrictScalars_finiteType K R B
  set p := RingHom.ker (algebraMap R B)
  have : p.IsPrime := RingHom.ker_isPrime _
  let : Algebra (R ⧸ p) B := (RingHom.kerLift (algebraMap R B)).toAlgebra
  have : IsScalarTower K (R ⧸ p) B := IsScalarTower.of_algebraMap_eq fun k ↦ by
    rw [IsScalarTower.algebraMap_apply K R B k]
    rfl
  have : IsScalarTower R (R ⧸ p) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FaithfulSMul (R ⧸ p) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.kerLift_injective _)
  have : Algebra.FiniteType (R ⧸ p) B :=
    Algebra.FiniteType.of_restrictScalars_finiteType R (R ⧸ p) B
  -- The transcendence degree of `B` over `R ⧸ p` is `n`.
  have hAB : enatTrdeg (R ⧸ p) B = n := by
    have h1 := enatTrdeg_add_eq K (R ⧸ p) B
    rw [ringKrullDim_eq_enatTrdeg K B, ringKrullDim_eq_enatTrdeg K (R ⧸ p)] at hn
    have hn' : enatTrdeg K B = n + enatTrdeg K (R ⧸ p) := by exact_mod_cast hn
    rw [← h1, add_comm] at hn'
    exact WithTop.add_right_cancel (enatTrdeg_lt_top K (R ⧸ p)).ne hn'
  obtain ⟨d, t, f, hf0, hind, hint⟩ := exists_algebraicIndependent_isIntegral_smul (R ⧸ p) B
  have hdn : d ≤ n := by
    have := card_le_enatTrdeg hind
    rw [hAB, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
    exact_mod_cast this
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
  refine ⟨f, fun h ↦ hf0 (Ideal.Quotient.eq_zero_iff_mem.mpr h), fun y _ hy ↦ ?_⟩
  have hsub (z : B) (hz : z ∈ Algebra.adjoin (R ⧸ p) (Set.range t)) :
      z ∈ Algebra.adjoin R (Set.range t) := by
    induction hz using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap a =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  let ψ : Algebra.adjoin (R ⧸ p) (Set.range t) →+* Algebra.adjoin R (Set.range t) :=
    RingHom.codRestrict (Algebra.adjoin (R ⧸ p) (Set.range t)).val.toRingHom _
      fun z ↦ hsub z z.2
  refine (ringKrullDim_fiber_le_of_isIntegral_smul y t hy fun x ↦ ?_).trans
    (by exact_mod_cast hdn)
  obtain ⟨m, hm⟩ := hint x
  refine ⟨m, ?_⟩
  have := IsIntegral.map_of_comp_eq ψ (RingHom.id B) (RingHom.ext fun _ ↦ rfl) hm
  rwa [← map_pow, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul] at this

end Domain

end SectionConjecture.Standard
