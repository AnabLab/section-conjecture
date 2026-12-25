import SectionConjecture.Standard.GlobalEulerProduct
import SectionConjecture.Standard.ArchimedeanConjugation

/-!
# Poitou–Tate duality at a single place

Let `M` be a finite discrete `G_{K,S}`-module whose order is divisible only by primes in `S`, and
`M^D` its Cartier dual. A local class `x ∈ H¹(K_v, M)` at a place `v` over a prime of `S` that
is orthogonal, for the cup product of the evaluation pairing `M × M^D → μ`, to the localizations
of all of `H¹(G_{K,S}, M^D)`, is the localization of a global class, which may moreover be taken
to vanish at the other places over `S`. This is exactness of the Poitou–Tate sequence at
`P¹ = ∏_{v ∈ S} H¹(K_v, M)`, applied to `x` extended by zero
(`exists_poitouTate_sequence_loc_cup`).

* `exists_locS_eq_and_eq_zero_of_forall_cup_eq_zero`: the statement for one of the completions
  `L_{p,i}` of a full system of completions over the primes of `S`.
* `exists_locS_eq_of_forall_cup_eq_zero`: the statement for a single field `k`, finite over `ℚ_p`
  for a prime `p ∈ S` and generated over `ℚ_p` by `K`, that is, a completion of `K` at a place
  over `p`. A full system of completions containing `k` is built from the residue fields of
  `ℚ_p ⊗_ℚ K` at its other maximal ideals (`bijective_of_sumElim_quotient`).
-/

namespace SectionConjecture.Standard

open CategoryTheory PartI TauCeti TauCeti.ContCohomology

open scoped TensorProduct

section Algebra

/-- A reduced artinian ring `R` is the product of a field `k` and of its residue fields at the
maximal ideals other than the kernel of a surjection `φ : R → k`. The surjection is given under a
hypothesis `P`; if `P` fails, this is `R ≅ ∏_m R/m`. -/
theorem bijective_of_sumElim_quotient {R k : Type} [CommRing R] [IsArtinianRing R]
    [IsReduced R] [Field k] (P : Prop) (φ : P → R →+* k) (hφ : ∀ h, Function.Surjective (φ h))
    (f : R → ∀ i : {m : MaximalSpectrum R // ∀ h : P, m.asIdeal ≠ RingHom.ker (φ h)} ⊕ PLift P,
      Sum.elim (fun m : {m : MaximalSpectrum R // ∀ h : P, m.asIdeal ≠ RingHom.ker (φ h)} ↦
        R ⧸ m.1.asIdeal) (fun _ ↦ k) i)
    (hf₁ : ∀ z m, f z (Sum.inl m) = Ideal.Quotient.mk m.1.asIdeal z)
    (hf₂ : ∀ z h, f z (Sum.inr h) = φ h.down z) : Function.Bijective f := by
  classical
  -- the kernel of `φ h`, as a point of the maximal spectrum
  let m₀ (h : P) : MaximalSpectrum R :=
    ⟨RingHom.ker (φ h), RingHom.ker_isMaximal_of_surjective (φ h) (hφ h)⟩
  have hmk (h : P) (z w : R) : (Ideal.Quotient.mk (m₀ h).asIdeal z = Ideal.Quotient.mk _ w) ↔
      φ h z = φ h w := by
    rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, sub_eq_zero]
  refine ⟨fun z w hzw ↦ (IsArtinianRing.equivPi R).injective (funext fun m ↦ ?_), fun t ↦ ?_⟩
  · rw [IsArtinianRing.equivPi_apply, IsArtinianRing.equivPi_apply]
    by_cases hm : ∀ h : P, m.asIdeal ≠ RingHom.ker (φ h)
    · have := congrFun hzw (Sum.inl ⟨m, hm⟩)
      rwa [hf₁, hf₁] at this
    · push Not at hm
      obtain ⟨h, hm⟩ := hm
      obtain rfl : m = m₀ h := MaximalSpectrum.ext hm
      have := congrFun hzw (Sum.inr ⟨h⟩)
      rw [hf₂, hf₂] at this
      exact (hmk h z w).2 this
  · let r₀ : R := if hP : P then (hφ hP (t (Sum.inr ⟨hP⟩))).choose else 0
    let u : ∀ m : MaximalSpectrum R, R ⧸ m.asIdeal := fun m ↦
      if hm : ∀ h : P, m.asIdeal ≠ RingHom.ker (φ h) then t (Sum.inl ⟨m, hm⟩)
      else Ideal.Quotient.mk _ r₀
    refine ⟨(IsArtinianRing.equivPi R).symm u, funext fun i ↦ ?_⟩
    have hu (m : MaximalSpectrum R) :
        Ideal.Quotient.mk m.asIdeal ((IsArtinianRing.equivPi R).symm u) = u m := by
      rw [← IsArtinianRing.equivPi_apply, AlgEquiv.apply_symm_apply]
    rcases i with ⟨m, hm⟩ | h
    · rw [hf₁]
      exact (hu m).trans (dif_pos hm)
    · cases h with
      | up h =>
        rw [hf₂]
        have h0 : u (m₀ h) = Ideal.Quotient.mk _ r₀ := dif_neg fun hm ↦ hm h rfl
        rw [(hmk h _ r₀).1 ((hu (m₀ h)).trans h0)]
        change φ h (if hP : P then (hφ hP (t (Sum.inr ⟨hP⟩))).choose else 0) = _
        rw [dif_pos h]
        exact (hφ h (t (Sum.inr ⟨h⟩))).choose_spec

variable (K : Type) [Field K] [CharZero K] {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
  [CharZero k] [Algebra K k] [Algebra ℚ_[p] k]

/-- If `k` is finite over `ℚ_p` and generated over `ℚ_p` by `K`, the map `ℚ_p ⊗_ℚ K → k` is
surjective. -/
theorem surjective_productMap_of_adjoin_eq_top [FiniteDimensional ℚ_[p] k]
    (hk : IntermediateField.adjoin ℚ_[p] (Set.range (algebraMap K k)) = ⊤) :
    Function.Surjective (Algebra.TensorProduct.productMap (algebraMap ℚ_[p] k).toRatAlgHom
      (algebraMap K k).toRatAlgHom) := by
  -- instance search for `Nontrivial ℚ_[p]` times out in this import closure
  have : Nontrivial ℚ_[p] := (inferInstance : Field ℚ_[p]).toNontrivial
  let g : ℚ_[p] ⊗[ℚ] K →ₐ[ℚ_[p]] k :=
    Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId ℚ_[p] k) (algebraMap K k).toRatAlgHom
  have hg (z : ℚ_[p] ⊗[ℚ] K) : g z = Algebra.TensorProduct.productMap
      (algebraMap ℚ_[p] k).toRatAlgHom (algebraMap K k).toRatAlgHom z := by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul a x => rfl
    | add x y hx hy => rw [map_add, hx, hy, map_add]
  have hle : Algebra.adjoin ℚ_[p] (Set.range (algebraMap K k)) ≤ g.range :=
    Algebra.adjoin_le fun _ ⟨x, hx⟩ ↦ ⟨(1 : ℚ_[p]) ⊗ₜ x, (hg _).trans (by
      rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul, ← hx]; rfl)⟩
  rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
    (fun x _ ↦ ((Algebra.IsIntegral.of_finite ℚ_[p] k).isIntegral x).isAlgebraic), hk,
    IntermediateField.top_toSubalgebra] at hle
  intro y
  obtain ⟨z, hz⟩ := (AlgHom.mem_range g).mp (hle (Algebra.mem_top (x := y)))
  exact ⟨z, (hg z).symm.trans hz⟩

end Algebra

section SinglePlace

variable (K : Type) [Field K] [NumberField K] (Kb : Type) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb]

/-- The elements of `S.filter Nat.Prime` are prime. -/
local instance fact_prime_of_mem_filter'' {S : Finset ℕ} (p : S.filter Nat.Prime) :
    Fact (p : ℕ).Prime :=
  ⟨(Finset.mem_filter.mp p.2).2⟩

set_option hygiene false in
/-- `Hⁿ(G_{K,S}, X)`. -/
local notation "HG[" n ", " X "]" =>
  continuousCohomology n (ofDiscreteModule ℤ (GalS K Kb S) X)

set_option hygiene false in
/-- The Cartier dual `Hom(M, μ_{#M}(K_S))` of `M`. -/
local notation "MD" =>
  InternalHom (GalS K Kb S) M
    (FixedPoints.addSubgroup (ramKernel K Kb S) (RootsCoeff Kb (Nat.card M)))

set_option hygiene false in
/-- `Hⁿ(K_v, M)` at the place of `K` given by `ι p i`. -/
local notation "HL[" n ", " p ", " i "]" =>
  continuousCohomology n (TopRep.res
    (decompHomS (ι p i) (S : Set ℕ) : Field.absoluteGaloisGroup (Lw p i) →* GalS K Kb S)
    (ofDiscreteModule ℤ (GalS K Kb S) M))

set_option hygiene false in
/-- The localization `Hⁿ(G_{K,S}, X) → Hⁿ(K_v, X)` at the place given by `ι p i`. -/
local notation "LOC[" n ", " X ", " p ", " i "]" =>
  (locS (ι p i) (S : Set ℕ) (ofDiscreteModule ℤ (GalS K Kb S) X) n).hom

set_option hygiene false in
/-- The evaluation pairing `M × M^D → μ_{#M}` over the completion given by `ι p i`. -/
local notation "PL[" p ", " i "]" =>
  (cartierPairing K Kb (S : Set ℕ) M).res
    (decompHomS (ι p i) (S : Set ℕ) : Field.absoluteGaloisGroup (Lw p i) →* GalS K Kb S)

set_option maxHeartbeats 400000 in
/-- **Poitou–Tate at one of a full system of completions.** In the setting of
`exists_poitouTate_sequence_loc_cup`, let `x ∈ H¹(L_{p₀,i₀}, M)` be orthogonal, for the cup product
`H¹ × H¹ → H²(L_{p₀,i₀}, μ)` of the evaluation pairing, to the localizations of all classes of
`H¹(G_{K,S}, M^D)`. Then `x` is the localization of a class of `H¹(G_{K,S}, M)` whose
localizations at the other completions `L_{p,i}` vanish. -/
theorem exists_locS_eq_and_eq_zero_of_forall_cup_eq_zero (S : Finset ℕ)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M]
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S)
    (I : S.filter Nat.Prime → Type) [∀ p, Fintype (I p)] (Lw : ∀ p, I p → Type)
    [∀ p i, Field (Lw p i)] [∀ p i, CharZero (Lw p i)] [∀ p i, Algebra K (Lw p i)]
    [∀ (p : S.filter Nat.Prime) i, Algebra ℚ_[p] (Lw p i)]
    [∀ (p : S.filter Nat.Prime) i, FiniteDimensional ℚ_[p] (Lw p i)]
    (hL : ∀ p : S.filter Nat.Prime, Function.Bijective (AlgHom.pi fun i ↦
      Algebra.TensorProduct.productMap (algebraMap ℚ_[p] (Lw p i)).toRatAlgHom
        (algebraMap K (Lw p i)).toRatAlgHom))
    (ι : ∀ p i, Kb →ₐ[K] AlgebraicClosure (Lw p i)) (p₀ : S.filter Nat.Prime) (i₀ : I p₀)
    (x : HL[1, p₀, i₀]) (hx : ∀ z : HG[1, MD], PL[p₀, i₀].cup 1 1 x (LOC[1, MD, p₀, i₀] z) = 0) :
    ∃ y : HG[1, M], LOC[1, M, p₀, i₀] y = x ∧
      ∀ p i, (⟨p, i⟩ : Σ p, I p) ≠ ⟨p₀, i₀⟩ → LOC[1, M, p, i] y = 0 := by
  classical
  obtain ⟨c, hc⟩ := exists_archimedean_conjugations K Kb
  have main := exists_poitouTate_sequence_loc_cup K Kb S c (fun v ↦ (hc v).1 v.2) M hS I Lw hL ι
  refine main.2.2.2.2.elim fun _ H ↦ H.elim fun _ H ↦ H.elim fun _ H ↦ H.elim fun f₄ H ↦
    H.elim fun f₅ H ↦ H.elim fun _ H ↦ H.elim fun _ H ↦ H.elim fun _ H ↦ ?_
  obtain ⟨⟨-, -, -, -, h₅, -⟩, H⟩ := H
  refine H.elim fun j H ↦ H.elim fun _ H ↦ H.elim fun a₁ H ↦ H.elim fun _ H ↦ ?_
  obtain ⟨-, -, -, hf₄, hf₅, -⟩ := H
  -- `x` extended by zero
  obtain ⟨t, ht, ht₀⟩ : ∃ t : ∀ p i, HL[1, p, i],
      (∀ p i, (⟨p, i⟩ : Σ p, I p) ≠ ⟨p₀, i₀⟩ → t p i = 0) ∧ t p₀ i₀ = x := by
    refine ⟨Pi.single (M := fun p ↦ ∀ i, HL[1, p, i]) p₀
      (Pi.single (M := fun i ↦ HL[1, p₀, i]) i₀ x), fun p i h ↦ ?_, ?_⟩
    · by_cases hp : p = p₀
      · subst hp
        have hi : i ≠ i₀ := fun hi ↦ h (hi ▸ rfl)
        rw [Pi.single_eq_same, Pi.single_eq_of_ne hi]
      · rw [Pi.single_eq_of_ne hp]
        rfl
    · rw [Pi.single_eq_same, Pi.single_eq_same]
  have hinj (n : ℕ) : Function.Injective (MonoidHom.toAdditive (rootsOfUnity n Kb).subtype) :=
    fun a b h ↦ Additive.toMul.injective (Subtype.val_injective (congrArg Additive.toMul h))
  have hy : f₅ (t, 0) = 0 := by
    refine AddMonoidHom.ext fun z ↦ ?_
    have hterm (p : S.filter Nat.Prime) (i : I p) :
        PL[p, i].cup 1 1 (t p i) (LOC[1, MD, p, i] z) = 0 := by
      by_cases h : (⟨p, i⟩ : Σ p, I p) = ⟨p₀, i₀⟩
      · obtain ⟨rfl, hi⟩ := Sigma.mk.inj_iff.mp h
        obtain rfl := eq_of_heq hi
        rw [ht₀]
        exact hx z
      · rw [ht p i h, map_zero (PL[p, i].cup 1 1), LinearMap.zero_apply]
    have key : MonoidHom.toAdditive (rootsOfUnity _ Kb).subtype (f₅ (t, 0) z) = 0 := by
      refine (hf₅ (t, 0) z).trans ((congrArg₂ (· + ·) (Finset.sum_eq_zero fun p _ ↦
        Finset.sum_eq_zero fun i _ ↦ ?_) ((congrFun (congrArg DFunLike.coe (map_zero a₁)) z).trans
          (AddMonoidHom.zero_apply z))).trans (add_zero 0))
      exact (congrArg (j p i) (hterm p i)).trans (map_zero (j p i))
    exact hinj _ (key.trans (map_zero (MonoidHom.toAdditive (rootsOfUnity _ Kb).subtype)).symm)
  obtain ⟨y, hy⟩ := (h₅ (t, 0)).mp hy
  have hloc (p : S.filter Nat.Prime) (i : I p) : LOC[1, M, p, i] y = t p i := by
    have := congrFun (congrFun (congrArg Prod.fst hy) p) i
    rw [hf₄] at this
    exact this
  exact ⟨y, (hloc p₀ i₀).trans ht₀, fun p i h ↦ (hloc p i).trans (ht p i h)⟩

/-! ### A system of completions through a given completion

For a prime `p ∈ S` and a field `k`, finite over `ℚ_p`, with `K → k`, the places over `q ∈ S` are
indexed by the maximal ideals of `ℚ_q ⊗_ℚ K` other than the kernel of `ℚ_p ⊗_ℚ K → k`, and, when
`q = p`, one more index for `k` itself. -/

section Completions

variable {S : Finset ℕ} {p : ℕ} [Fact p.Prime] (hp : p ∈ S) (k : Type) [Field k] [CharZero k]
  [Algebra K k] [Algebra ℚ_[p] k]

/-- `p` as an element of `S.filter Nat.Prime`. -/
def primeIdx : S.filter Nat.Prime := ⟨p, Finset.mem_filter.mpr ⟨hp, Fact.out⟩⟩

/-- The `ℚ_q`-algebra structure of `k`, for `q = p`. -/
abbrev algAtPrime (q : S.filter Nat.Prime) (h : q = primeIdx hp) : Algebra ℚ_[(q : ℕ)] k := by
  subst h
  exact ‹Algebra ℚ_[p] k›

/-- The map `ℚ_q ⊗_ℚ K → k`, for `q = p`. -/
noncomputable def mapAtPrime (q : S.filter Nat.Prime) (h : q = primeIdx hp) :
    ℚ_[(q : ℕ)] ⊗[ℚ] K →+* k :=
  letI := algAtPrime hp k q h
  (Algebra.TensorProduct.productMap (algebraMap ℚ_[(q : ℕ)] k).toRatAlgHom
    (algebraMap K k).toRatAlgHom).toRingHom

/-- The places over `q`: the maximal ideals of `ℚ_q ⊗_ℚ K` other than the kernel of
`mapAtPrime`, and, if `q = p`, the place of `k`. -/
abbrev PlaceIdx (q : S.filter Nat.Prime) : Type :=
  {m : MaximalSpectrum (ℚ_[(q : ℕ)] ⊗[ℚ] K) //
    ∀ h : q = primeIdx hp, m.asIdeal ≠ RingHom.ker (mapAtPrime K hp k q h)} ⊕
    PLift (q = primeIdx hp)

/-- The completion at a place of `PlaceIdx`: a residue field of `ℚ_q ⊗_ℚ K`, or `k`. -/
def PlaceField (q : S.filter Nat.Prime) : PlaceIdx K hp k q → Type :=
  Sum.elim (fun m ↦ ℚ_[(q : ℕ)] ⊗[ℚ] K ⧸ m.1.asIdeal) (fun _ ↦ k)

noncomputable instance PlaceField.instField (q : S.filter Nat.Prime) (i : PlaceIdx K hp k q) :
    Field (PlaceField K hp k q i) :=
  Sum.rec (motive := fun i ↦ Field (PlaceField K hp k q i))
    (fun m ↦ haveI := m.1.isMaximal; Ideal.Quotient.field m.1.asIdeal)
    (fun _ ↦ inferInstanceAs (Field k)) i

noncomputable instance PlaceField.instAlgebra (q : S.filter Nat.Prime) (i : PlaceIdx K hp k q) :
    Algebra K (PlaceField K hp k q i) :=
  Sum.rec (motive := fun i ↦ Algebra K (PlaceField K hp k q i))
    (fun _ ↦ letI : Algebra K (ℚ_[(q : ℕ)] ⊗[ℚ] K) := Algebra.TensorProduct.rightAlgebra
      Ideal.Quotient.algebra K)
    (fun _ ↦ inferInstanceAs (Algebra K k)) i

noncomputable instance PlaceField.instAlgebraPadic (q : S.filter Nat.Prime)
    (i : PlaceIdx K hp k q) : Algebra ℚ_[(q : ℕ)] (PlaceField K hp k q i) :=
  Sum.rec (motive := fun i ↦ Algebra ℚ_[(q : ℕ)] (PlaceField K hp k q i))
    (fun _ ↦ Ideal.Quotient.algebra ℚ_[(q : ℕ)]) (fun h ↦ algAtPrime hp k q h.down) i

instance PlaceField.instFiniteDimensional [FiniteDimensional ℚ_[p] k] (q : S.filter Nat.Prime)
    (i : PlaceIdx K hp k q) : FiniteDimensional ℚ_[(q : ℕ)] (PlaceField K hp k q i) := by
  rcases i with m | h
  · exact (inferInstance : Module.Finite ℚ_[(q : ℕ)] (ℚ_[(q : ℕ)] ⊗[ℚ] K ⧸ m.1.asIdeal))
  · cases h with
    | up h =>
      subst h
      exact ‹FiniteDimensional ℚ_[p] k›

instance PlaceField.instCharZero (q : S.filter Nat.Prime) (i : PlaceIdx K hp k q) :
    CharZero (PlaceField K hp k q i) :=
  charZero_of_injective_algebraMap (algebraMap ℚ_[(q : ℕ)] (PlaceField K hp k q i)).injective

noncomputable instance PlaceIdx.instFintype (q : S.filter Nat.Prime) :
    Fintype (PlaceIdx K hp k q) :=
  haveI : IsArtinianRing (ℚ_[(q : ℕ)] ⊗[ℚ] K) := IsArtinianRing.of_finite ℚ_[(q : ℕ)] _
  Fintype.ofFinite _

/-- The embeddings `K̄ → L̄` over `K` at the places of `PlaceIdx`: `ι` at the place of `k`, and
any at the others. -/
noncomputable def placeEmb (ι : Kb →ₐ[K] AlgebraicClosure k) (q : S.filter Nat.Prime)
    (i : PlaceIdx K hp k q) : Kb →ₐ[K] AlgebraicClosure (PlaceField K hp k q i) :=
  Sum.rec (motive := fun i ↦ Kb →ₐ[K] AlgebraicClosure (PlaceField K hp k q i))
    (fun _ ↦ IsAlgClosed.lift) (fun _ ↦ ι) i

variable {K k} in
/-- `PlaceField` is a full system of completions over the primes of `S`. -/
theorem bijective_placeField [FiniteDimensional ℚ_[p] k]
    (hk : IntermediateField.adjoin ℚ_[p] (Set.range (algebraMap K k)) = ⊤)
    (q : S.filter Nat.Prime) :
    Function.Bijective (AlgHom.pi fun i : PlaceIdx K hp k q ↦
      Algebra.TensorProduct.productMap (algebraMap ℚ_[(q : ℕ)] (PlaceField K hp k q i)).toRatAlgHom
        (algebraMap K (PlaceField K hp k q i)).toRatAlgHom) := by
  have : IsArtinianRing (ℚ_[(q : ℕ)] ⊗[ℚ] K) := IsArtinianRing.of_finite ℚ_[(q : ℕ)] _
  have : Algebra.FormallyUnramified ℚ K := Algebra.FormallyUnramified.of_isSeparable ℚ K
  have : IsReduced (ℚ_[(q : ℕ)] ⊗[ℚ] K) :=
    Algebra.FormallyUnramified.isReduced_of_field ℚ_[(q : ℕ)] _
  have hsurj := surjective_productMap_of_adjoin_eq_top (p := p) (k := k) K hk
  have hφ (h : q = primeIdx hp) : Function.Surjective (mapAtPrime K hp k q h) := by
    subst h
    exact hsurj
  refine bijective_of_sumElim_quotient (q = primeIdx hp) (mapAtPrime K hp k q) hφ _
    (fun z m ↦ ?_) (fun z h ↦ rfl)
  let : Algebra K (ℚ_[(q : ℕ)] ⊗[ℚ] K) := Algebra.TensorProduct.rightAlgebra
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [map_zero (Ideal.Quotient.mk _)]
    exact congrFun (map_zero (AlgHom.pi _)) _
  | tmul a x =>
    change Ideal.Quotient.mk _ (a ⊗ₜ[ℚ] (1 : K)) * Ideal.Quotient.mk _ ((1 : ℚ_[(q : ℕ)]) ⊗ₜ[ℚ] x) =
      _
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add x y hx hy =>
    rw [map_add (Ideal.Quotient.mk _), ← hx, ← hy, map_add]
    rfl

end Completions

/-- **Poitou–Tate at a single place.** Let `K` be a number field, `S` a finite set of rational
primes, `M` a finite discrete `G_{K,S}`-module whose order is divisible only by primes in `S`, and
`M^D` its Cartier dual. Let `k` be a finite extension of `ℚ_p` for a prime `p ∈ S`, generated over
`ℚ_p` by `K` (the completion of `K` at a place over `p`), with `ι : K̄ → k̄` over `K`. If
`x ∈ H¹(k, M)` is orthogonal, for the cup product `H¹ × H¹ → H²(k, μ)` of the evaluation pairing
`M × M^D → μ`, to the localizations of all classes of `H¹(G_{K,S}, M^D)`, then `x` is the
localization of a class of `H¹(G_{K,S}, M)`.

This is `exists_locS_eq_and_eq_zero_of_forall_cup_eq_zero` for the system of completions over the
primes of `S` made of `k` and the residue fields of `ℚ_q ⊗_ℚ K` at the other maximal ideals
(`bijective_placeField`). -/
theorem exists_locS_eq_of_forall_cup_eq_zero (S : Finset ℕ)
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (GalS K Kb S) M] [ContinuousSMul (GalS K Kb S) M] [Finite M]
    (hS : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) {p : ℕ} [Fact p.Prime] (hp : p ∈ S)
    (k : Type) [Field k] [Algebra K k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    (hk : IntermediateField.adjoin ℚ_[p] (Set.range (algebraMap K k)) = ⊤)
    (ι : Kb →ₐ[K] AlgebraicClosure k)
    (x : continuousCohomology 1 (TopRep.res
      (decompHomS ι (S : Set ℕ) : Field.absoluteGaloisGroup k →* GalS K Kb S)
      (ofDiscreteModule ℤ (GalS K Kb S) M)))
    (hx : ∀ z : HG[1, MD], ((cartierPairing K Kb (S : Set ℕ) M).res
      (decompHomS ι (S : Set ℕ) : Field.absoluteGaloisGroup k →* GalS K Kb S)).cup 1 1 x
        ((locS ι (S : Set ℕ) (ofDiscreteModule ℤ (GalS K Kb S) MD) 1).hom z) = 0) :
    ∃ y : HG[1, M], (locS ι (S : Set ℕ) (ofDiscreteModule ℤ (GalS K Kb S) M) 1).hom y = x := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  exact (exists_locS_eq_and_eq_zero_of_forall_cup_eq_zero K Kb S M hS (PlaceIdx K hp k)
    (PlaceField K hp k) (bijective_placeField hp hk) (placeEmb K Kb hp k ι) (primeIdx hp)
    (Sum.inr ⟨rfl⟩) x hx).imp fun _ h ↦ h.1

end SinglePlace

end SectionConjecture.Standard
