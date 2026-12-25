import Mathlib.RingTheory.Etale.StandardEtale
import SectionConjecture.PartI.MetroResidueDisk
import SectionConjecture.Standard.EtaleValuationRing

/-!
# Extensions of a valuation along an étale generator (step D4 of #1012)

Let `A` be a valuation subring of a field `K`, and let `L = K[θ]`, where `θ` is a root of a monic
`P ∈ A[X]` whose reduction `P̄ ∈ κ(A)[X]` is separable (an étale generator of `L/K` at `A`,
`EtaleGenerator` in `SplitPullback.lean`). Write `a' P̄ + b' P̄' = 1` and lift `a', b'` to
`a, b ∈ A[X]` (`exists_map_residue_eq_one`). Then `g = a P + b P'` reduces to `1`, and `(P, g)` is
a standard étale pair (`standardEtalePair`): `B = A[X, 1/g]/(P)` is étale over `A`. By the Stacks
Project, Tag 0ASJ (`Standard.valuationRing_localization_of_etale`), the localizations of `B` at
its primes over `𝔪_A` are valuation rings with the value group of `A`.

* `valuation_and_residue`: every valuation subring `V` of `L` over `A` is the image of such a
  localization. So every value of `V` on `Lˣ` is a value on `Kˣ`, and `κ(V)` is generated as a
  field by the residues of `A` and of `θ`. This gives D4.1 (`isDefinedOver_of_etaleGenerator`).
* `exists_comap_eq_of_isRoot`: if `[L : K] = deg P`, a root `c ∈ κ(A)` of `P̄` gives an extension
  `V` of `A` to `L` with residue field `κ(A)`, in which `θ` reduces to `c`. Hence
  `exists_finset_of_splits`: if `P̄` splits over `κ(A)`, then `A` has `[L : K]` distinct
  extensions to `L`, each with residue field `κ(A)`. This gives D4.2
  (`exists_split_extensions_of_etale`).

Also here: `OverInt.residueAlgHom`, the map `κ(w) → κ(w')` of `κ`-algebras for `w'` over `w`, and
`mem_range_of_pow_mem`: an element that is separable over `F` and whose `q`-th power lies in `F`
lies in `F`, for `q` the characteristic exponent. This is the last step of D4.0
(`restrict_specialFibreValuation_of_etale`).
-/

noncomputable section

open Polynomial IsLocalRing OAI.NumberTheory.Transcendence

namespace SectionConjecture

namespace EtaleExtension

/-! ### Generalities -/

/-- **An element that is separable over `F`, with `q`-th power in `F`, lies in `F`**, for `q` the
characteristic exponent of `F`: `F⟮x⟯ = F⟮x^q⟯`
(`IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable`). -/
theorem mem_range_of_pow_mem {F E : Type*} [Field F] [Field E] [Algebra F E] (q : ℕ)
    [ExpChar F q] {x : E} (hx : IsSeparable F x) (hq : x ^ q ∈ (algebraMap F E).range) :
    x ∈ (algebraMap F E).range := by
  have h := IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable F E hx q
  rw [IntermediateField.adjoin_simple_eq_bot_iff.mpr (IntermediateField.mem_bot.mpr hq)] at h
  exact IntermediateField.mem_bot.mp (h ▸ IntermediateField.mem_adjoin_simple_self F x)

/-- **A subsemiring that contains the coefficients and the point contains the value**:
`p.eval₂ f x ∈ s` if `f` maps into `s` and `x ∈ s`. Compare `MvPolynomial.eval₂_mem`. -/
theorem eval₂_mem {R S σ : Type*} [Semiring R] [Semiring S] [SetLike σ S]
    [SubsemiringClass σ S] {s : σ} {f : R →+* S} {x : S} (hf : ∀ r, f r ∈ s) (hx : x ∈ s)
    (p : R[X]) : p.eval₂ f x ∈ s := by
  rw [eval₂_eq_sum_range]
  exact sum_mem fun i _ ↦ mul_mem (hf _) (pow_mem hx i)

/-- **Equal values on `K` give equal values on `L`**: for a valuation subring `B` of `L` and
`φ : K → L`, if `x, y ∈ K` have the same value for `B ∩ K`, then `φ x, φ y` have the same value
for `B`. -/
theorem valuation_apply_eq_of_comap {K L : Type*} [Field K] [Field L] (B : ValuationSubring L)
    (φ : K →+* L) {x y : K} (h : (B.comap φ).valuation x = (B.comap φ).valuation y) :
    B.valuation (φ x) = B.valuation (φ y) := by
  obtain ⟨u, hu⟩ := ((B.comap φ).valuation_eq_iff x y).mp h
  rw [B.valuation_eq_iff]
  refine ⟨Units.map ((φ.comp (B.comap φ).subtype).codRestrict B fun z ↦ z.2).toMonoidHom u, ?_⟩
  rw [← hu, map_mul]
  rfl

/-- **A local map out of a valuation ring is onto** if every element of the target is a quotient
of images: let `ψ : R → S` be a local map from a valuation ring to a domain such that every `x ∈ S`
has `ψ(b) x = ψ(a)` for some `a, b ∈ R` with `ψ(b) ≠ 0`. Then `ψ` is onto: if `b ∣ a` then
`x = ψ(a/b)`, and if `a ∣ b` then `ψ(b/a)` is a unit, so `b/a` is one and `x = ψ(a/b)`. -/
theorem surjective_of_isLocalHom {R S : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    [CommRing S] [IsDomain S] (ψ : R →+* S) [IsLocalHom ψ]
    (h : ∀ x : S, ∃ a b : R, ψ b ≠ 0 ∧ ψ b * x = ψ a) : Function.Surjective ψ := by
  intro x
  obtain ⟨a, b, hb, hx⟩ := h x
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond a b
  · have h1 : x * ψ c = 1 :=
      mul_left_cancel₀ hb (by rw [mul_one, ← mul_assoc, hx, ← map_mul, hc])
    obtain ⟨u, rfl⟩ := isUnit_of_map_unit ψ c (IsUnit.of_mul_eq_one_right x h1)
    refine ⟨↑u⁻¹, ?_⟩
    calc ψ ↑u⁻¹ = ψ ↑u⁻¹ * (x * ψ u) := by rw [h1, mul_one]
      _ = x := by rw [mul_comm x, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  · exact ⟨c, mul_left_cancel₀ hb (by rw [← map_mul, hc, hx])⟩

/-! ### The standard étale algebra of an étale generator -/

section Etale

variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : ValuationSubring K}

/-- **`A → V` is local** for a valuation subring `V` of `L` over a valuation subring `A` of `K`
(`RZ.local_iff`). -/
theorem isLocalHom_integralMap {V : ValuationSubring L} (hV : V.comap (algebraMap K L) = A) :
    IsLocalHom (integralMap hV) :=
  (RZ.local_iff (algebraMap K L) (integralMap hV) fun _ ↦ rfl).mpr hV

/-- **Bézout for the reduction**: if `P̄ ∈ κ(A)[X]` is separable, there are `a, b ∈ A[X]` such
that `a P + b P'` reduces to `1`. -/
theorem exists_map_residue_eq_one {P : A[X]} (hsep : (P.map (residue A)).Separable) :
    ∃ a b : A[X], (a * P + b * derivative P).map (residue A) = 1 := by
  obtain ⟨a', b', h⟩ := hsep
  obtain ⟨a, rfl⟩ := Polynomial.map_surjective (residue A) residue_surjective a'
  obtain ⟨b, rfl⟩ := Polynomial.map_surjective (residue A) residue_surjective b'
  refine ⟨a, b, ?_⟩
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map]
  exact h

/-- **The standard étale pair `(P, g)`** with `g = a P + b P'`, for a monic `P ∈ A[X]`: `g` lies
in the ideal `(P, P')`. Its algebra `A[X, 1/g]/(P)` is étale over `A` (`StandardEtalePair.Ring`).
-/
def standardEtalePair (P : A[X]) (hP : P.Monic) (a b : A[X]) : StandardEtalePair A where
  f := P
  monic_f := hP
  g := a * P + b * derivative P
  cond := ⟨b, a, 1, by ring⟩

/-- **The elements of a standard étale algebra** `A[X, 1/g]/(f)`: every `z` has
`z g(X)^n = p(X)` for some `p ∈ A[X]` and `n`. -/
theorem exists_mul_aeval_g_pow (E : StandardEtalePair A) (z : E.Ring) :
    ∃ (p : A[X]) (n : ℕ), z * aeval E.X E.g ^ n = aeval E.X p :=
  StandardEtalePresentation.exists_mul_aeval_x_g_pow_eq_aeval_x
    { P := E, x := E.X, hasMap := E.hasMap_X,
      lift_bijective := by rw [E.lift_X_left]; exact Function.bijective_id } z

/-- **`θ` lies in every extension of `A` to `L`**: it is integral over `A`. -/
theorem mem_of_comap_eq {θ : L} {P : A[X]} (hP : P.Monic)
    (hθ : aeval θ (P.map (algebraMap A K)) = 0) {V : ValuationSubring L}
    (hV : V.comap (algebraMap K L) = A) : θ ∈ V := by
  have hint : IsIntegral V θ := by
    refine ⟨P.map (integralMap hV), hP.map _, ?_⟩
    rw [eval₂_map, algebraMap_comp_integralMap hV, ← eval₂_map, ← aeval_def]
    exact hθ
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact hy ▸ y.2

/-- **`L` is the fraction field of `A[θ]`** if `L = K[θ]`: every `x ∈ L` has `c x = Q(θ)` for some
`Q ∈ A[X]` and `0 ≠ c ∈ A`. -/
theorem exists_mul_eq_aeval {θ : L} (hgen : Algebra.adjoin K {θ} = ⊤) (x : L) :
    ∃ (Q : A[X]) (c : A), c ≠ 0 ∧
      algebraMap K L c * x = aeval θ (Q.map (algebraMap A K)) := by
  have hx : x ∈ Algebra.adjoin K {θ} := hgen ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨R, rfl⟩ := hx
  obtain ⟨c, hc, hR⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) R
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors A) R, c,
    nonZeroDivisors.ne_zero hc, ?_⟩
  rw [hR, ← algebraMap_smul K c R, map_smul, Algebra.smul_def]
  rfl

/-- **The extensions of `A` along an étale generator** (Stacks, Tag 0ASJ). Let `L = K[θ]`, where
`θ` is a root of a monic `P ∈ A[X]` with separable reduction, and let `V` be a valuation subring
of `L` over `A`. Then:
* every value of `V` on `Lˣ` is a value on `Kˣ`;
* `κ(V)` is generated as a field by the residues of the elements of `K ∩ V = A` and of `θ`.

Proof. Let `B = A[X, 1/g]/(P)` (`standardEtalePair`), and `h : B → V` the map with `X ↦ θ`; it
exists since `g(θ)` reduces to `1`. Let `q = h⁻¹(𝔪_V)`, a prime over `𝔪_A`. By Tag 0ASJ, `B_q` is a
valuation ring with the value group of `A`. The local map `B_q → V` is onto
(`surjective_of_isLocalHom`), since every `x ∈ V` is `Q(θ)/c` (`exists_mul_eq_aeval`). The first
claim follows from the value group of `B_q`, the second from `z g(X)^n = p(X)` in `B`
(`exists_mul_aeval_g_pow`) and `ḡ(θ̄) = 1`. -/
theorem valuation_and_residue {θ : L} {P : A[X]} (hP : P.Monic)
    (hθ : aeval θ (P.map (algebraMap A K)) = 0) (hsep : (P.map (residue A)).Separable)
    (hgen : Algebra.adjoin K {θ} = ⊤) {V : ValuationSubring L}
    (hV : V.comap (algebraMap K L) = A) :
    (∀ x : L, x ≠ 0 → ∃ a : K, V.valuation x = V.valuation (algebraMap K L a)) ∧
      ∀ M : Subfield (ResidueField V),
        (∀ (a : K) (h : algebraMap K L a ∈ V), residue V ⟨_, h⟩ ∈ M) →
        residue V ⟨θ, mem_of_comap_eq hP hθ hV⟩ ∈ M → M = ⊤ := by
  classical
  obtain ⟨a, b, hab⟩ := exists_map_residue_eq_one hsep
  let E := standardEtalePair P hP a b
  set θV : V := ⟨θ, mem_of_comap_eq hP hθ hV⟩
  let : Algebra A V := (integralMap hV).toAlgebra
  have hlocA : IsLocalHom (algebraMap A V) := isLocalHom_integralMap hV
  -- `Q(θ)` in `V`, and its residue
  have hcoe : ∀ Q : A[X], ((aeval θV Q : V) : L) = aeval θ (Q.map (algebraMap A K)) := by
    intro Q
    have h1 := Polynomial.hom_eval₂ Q (algebraMap A V) V.subtype θV
    rw [show V.subtype.comp (algebraMap A V) = (algebraMap K L).comp (algebraMap A K) from
      RingHom.ext fun _ ↦ rfl] at h1
    rw [aeval_def, aeval_def, eval₂_map]
    exact h1
  have hres : ∀ Q : A[X], residue V (aeval θV Q) =
      (Q.map (residue A)).eval₂ (ResidueField.map (integralMap hV)) (residue V θV) := by
    intro Q
    rw [aeval_def, Polynomial.hom_eval₂, eval₂_map]
    congr 1
  have hg1 : residue V (aeval θV E.g) = 1 := by
    rw [hres]
    change ((a * P + b * derivative P).map (residue A)).eval₂ _ _ = 1
    rw [hab, eval₂_one]
  have hmap : E.HasMap θV :=
    ⟨Subtype.ext (by rw [hcoe]; exact hθ),
      (residue_ne_zero_iff_isUnit _).mp (by rw [hg1]; exact one_ne_zero)⟩
  -- `h : B → V` with `X ↦ θ`, and the prime `q = h⁻¹(𝔪_V)` over `𝔪_A`
  let h := E.lift θV hmap
  let hr : E.Ring →+* V := h
  have hhQ : ∀ Q : A[X], hr (aeval E.X Q) = aeval θV Q := fun Q ↦ by
    change h (aeval E.X Q) = _
    rw [← Polynomial.aeval_algHom_apply, E.lift_X]
  let q : Ideal E.Ring := (maximalIdeal V).comap hr
  have : q.IsPrime := Ideal.comap_isPrime _ _
  have hq : q.comap (algebraMap A E.Ring) = maximalIdeal A := by
    rw [Ideal.comap_comap, show hr.comp (algebraMap A E.Ring) = algebraMap A V from
      h.comp_algebraMap]
    exact ((local_hom_TFAE (algebraMap A V)).out 1 5).mp hlocA
  obtain ⟨hdom, hvr, -, hgrp⟩ := Standard.valuationRing_localization_of_etale q hq
  -- `B_q → V`
  have hunit : ∀ s : q.primeCompl, IsUnit (hr s) := fun s ↦ notMem_maximalIdeal.mp s.2
  let hloc : Localization.AtPrime q →+* V :=
    IsLocalization.lift (S := Localization.AtPrime q) hunit
  have hloc_alg : ∀ z, hloc (algebraMap E.Ring _ z) = hr z :=
    IsLocalization.lift_eq (S := Localization.AtPrime q) hunit
  have hlocA' : ∀ r : A, hloc (algebraMap E.Ring _ (algebraMap A E.Ring r)) = algebraMap A V r :=
    fun r ↦ by rw [hloc_alg]; exact h.commutes r
  have : IsLocalHom hloc := by
    refine ⟨fun t ht ↦ ?_⟩
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (S := Localization.AtPrime q)
      q.primeCompl t
    refine (IsLocalization.AtPrime.isUnit_mk'_iff _ q r s).mpr fun hrq ↦ ?_
    have hspec := (IsLocalization.lift_mk'_spec (S := Localization.AtPrime q) hunit r _ s).mp rfl
    exact (notMem_maximalIdeal.mpr (hspec ▸ (hunit s).mul ht)) hrq
  -- `B_q → V` is onto, as `x = Q(θ)/c` for `x ∈ V`
  have hsurj : Function.Surjective hloc := surjective_of_isLocalHom hloc fun x ↦ by
    obtain ⟨Q, c, hc, hcx⟩ := exists_mul_eq_aeval (A := A) hgen (x : L)
    refine ⟨algebraMap E.Ring _ (aeval E.X Q), algebraMap E.Ring _ (algebraMap A E.Ring c),
      fun h0 ↦ ?_, Subtype.ext ?_⟩
    · rw [hlocA'] at h0
      exact hc (Subtype.ext ((_root_.map_eq_zero (algebraMap K L)).mp (congrArg Subtype.val h0)))
    · rw [MulMemClass.coe_mul, hlocA', hloc_alg, hhQ, hcoe, ← hcx]
      rfl
  refine ⟨fun x hx ↦ ?_, fun M hA hθM ↦ ?_⟩
  · -- the values
    have hval : ∀ y : V, (y : L) ≠ 0 →
        ∃ a' : K, V.valuation y = V.valuation (algebraMap K L a') := by
      intro y hy
      obtain ⟨t, rfl⟩ := hsurj y
      have ht : t ≠ 0 := by
        rintro rfl
        exact hy (by rw [map_zero]; rfl)
      obtain ⟨a', u, hu⟩ := hgrp t ht
      refine ⟨a', ?_⟩
      have h1 : ((hloc t : V) : L) = (hloc u : L) * algebraMap K L a' := by
        rw [hu, map_mul, IsScalarTower.algebraMap_apply A E.Ring (Localization.AtPrime q),
          hlocA', MulMemClass.coe_mul]
        rfl
      rw [h1, map_mul, (V.valuation_eq_one_iff (hloc u)).mp (u.isUnit.map hloc), one_mul]
    rcases V.mem_or_inv_mem x with hxV | hxV
    · exact hval ⟨x, hxV⟩ hx
    · obtain ⟨a', ha'⟩ := hval ⟨x⁻¹, hxV⟩ (inv_ne_zero hx)
      refine ⟨a'⁻¹, ?_⟩
      rw [map_inv₀, map_inv₀, ← ha']
      change V.valuation x = (V.valuation x⁻¹)⁻¹
      rw [map_inv₀, inv_inv]
  · -- the residues
    have hcoef : ∀ r : ResidueField A, ResidueField.map (integralMap hV) r ∈ M := by
      intro r
      obtain ⟨r, rfl⟩ := residue_surjective r
      rw [ResidueField.map_residue]
      exact hA r (integralMap hV r).2
    have hQM : ∀ Q : A[X], residue V (aeval θV Q) ∈ M := fun Q ↦ by
      rw [hres]
      exact eval₂_mem hcoef hθM _
    have hEM : ∀ z : E.Ring, residue V (hr z) ∈ M := by
      intro z
      obtain ⟨Q, n, hz⟩ := exists_mul_aeval_g_pow E z
      have h1 := congrArg (fun w ↦ residue V (hr w)) hz
      simp only [map_mul, map_pow, hhQ, hg1, one_pow, mul_one] at h1
      exact h1 ▸ hQM Q
    rw [eq_top_iff]
    intro y _
    obtain ⟨v, rfl⟩ := residue_surjective y
    obtain ⟨t, rfl⟩ := hsurj v
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (S := Localization.AtPrime q)
      q.primeCompl t
    have hspec := (IsLocalization.lift_mk'_spec (S := Localization.AtPrime q) hunit r _ s).mp rfl
    have hs0 : residue V (hr s) ≠ 0 := (residue_ne_zero_iff_isUnit _).mpr (hunit s)
    have h2 : residue V (hloc (IsLocalization.mk' _ r s)) =
        residue V (hr r) / residue V (hr s) := by
      rw [hspec, map_mul, mul_div_cancel_left₀ _ hs0]
    rw [h2]
    exact div_mem (hEM r) (hEM s)

/-- **The kernel of `Q ↦ Q(θ)` is `(P)`**, for `P ∈ A[X]` monic of degree `[L : K]` with
`P(θ) = 0` and `θ` the generator of a power basis. -/
theorem dvd_of_aeval_eq_zero (pb : PowerBasis K L) {P : A[X]} (hP : P.Monic)
    (hθ : aeval pb.gen (P.map (algebraMap A K)) = 0) (hdeg : P.natDegree = pb.dim) {Q : A[X]}
    (hQ : aeval pb.gen (Q.map (algebraMap A K)) = 0) : P ∣ Q := by
  rw [← modByMonic_eq_zero_iff_dvd hP]
  by_contra hne
  have hmod : aeval pb.gen ((Q %ₘ P).map (algebraMap A K)) = 0 := by
    have h := modByMonic_add_div Q P
    rw [← h, Polynomial.map_add, Polynomial.map_mul, map_add, map_mul, hθ, zero_mul,
      add_zero] at hQ
    exact hQ
  have h1 : (Q %ₘ P).map (algebraMap A K) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective A K)).mpr hne
  have h3 := minpoly.degree_le_of_ne_zero K pb.gen h1 hmod
  rw [pb.degree_minpoly, degree_map_eq_of_injective (IsFractionRing.injective A K)] at h3
  have h4 := degree_modByMonic_lt Q hP
  rw [degree_eq_natDegree hP.ne_zero, hdeg] at h4
  exact absurd (h3.trans_lt h4) (lt_irrefl _)

/-- **An extension of `A` for each root of `P̄`** (Stacks, Tag 0ASJ). Let `θ` generate `L/K`, with
`θ` a root of a monic `P ∈ A[X]` of degree `[L : K]` whose reduction `P̄` is separable, and let
`c ∈ κ(A)` be a root of `P̄`. Then `A` has an extension `V` to `L` with residue field `κ(A)`, in
which `θ` reduces to `c`.

Proof. Let `B = A[X, 1/g]/(P)` (`standardEtalePair`), `q` the kernel of `B → κ(A)`, `X ↦ c`, a
prime over `𝔪_A`, and `h : B → L` the map with `X ↦ θ`. By Tag 0ASJ, `B_q` is a valuation ring.
The elements of `B ∖ q` do not vanish at `θ`, since the kernel of `A[X] → L` is `(P)`
(`dvd_of_aeval_eq_zero`). So `h` extends to `B_q → L`, and its image `V` is a valuation subring of
`L`, as `L` is the fraction field of `A[θ]`. The maximal ideal of `B_q` maps into that of `V`,
since `B_q` is local. Hence `V ∩ K = A`, `θ − a ∈ 𝔪_V` for every lift `a` of `c`, and
`κ(V) = κ(q) = κ(A)`. -/
theorem exists_comap_eq_of_isRoot (pb : PowerBasis K L) {P : A[X]} (hP : P.Monic)
    (hθ : aeval pb.gen (P.map (algebraMap A K)) = 0) (hdeg : P.natDegree = pb.dim)
    (hsep : (P.map (residue A)).Separable) {c : ResidueField A}
    (hc : (P.map (residue A)).IsRoot c) :
    ∃ V : ValuationSubring L, V.comap (algebraMap K L) = A ∧
      (∀ a : A, residue A a = c → V.valuation (pb.gen - algebraMap K L a) < 1) ∧
      ∀ y : ResidueField V, ∃ (a : K) (h : algebraMap K L a ∈ V), residue V ⟨_, h⟩ = y := by
  classical
  obtain ⟨a, b, hab⟩ := exists_map_residue_eq_one hsep
  let E := standardEtalePair P hP a b
  have hevalθ : ∀ Q : A[X], aeval pb.gen Q = aeval pb.gen (Q.map (algebraMap A K)) :=
    fun Q ↦ (aeval_map_algebraMap K _ _).symm
  have hevalc : ∀ Q : A[X], aeval c Q = (Q.map (residue A)).eval c := fun Q ↦ by
    rw [aeval_def, eval_map]
    rfl
  -- the map `ev : B → κ(A)` with `X ↦ c`, and its kernel `q`
  have hmapc : E.HasMap c := by
    refine ⟨by rw [hevalc]; exact hc, ?_⟩
    change IsUnit (aeval c (a * P + b * derivative P))
    rw [hevalc, hab, eval_one]
    exact isUnit_one
  let ev := E.lift c hmapc
  have hev : ∀ Q : A[X], ev (aeval E.X Q) = (Q.map (residue A)).eval c := fun Q ↦ by
    rw [← Polynomial.aeval_algHom_apply, E.lift_X, hevalc]
  have hevg : ev (aeval E.X E.g) = 1 := by
    rw [hev]
    change ((a * P + b * derivative P).map (residue A)).eval c = 1
    rw [hab, eval_one]
  let q := RingHom.ker ev
  have : q.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun y ↦ by
    obtain ⟨r, rfl⟩ := residue_surjective y
    exact ⟨algebraMap A E.Ring r, ev.commutes r⟩
  have hq : q.comap (algebraMap A E.Ring) = maximalIdeal A := by
    ext r
    rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.commutes, ResidueField.algebraMap_eq,
      residue_eq_zero_iff]
  obtain ⟨hdom, hvr, -, -⟩ := Standard.valuationRing_localization_of_etale q hq
  -- the map `h : B → L` with `X ↦ θ`; it does not kill `B ∖ q`
  have hgθ : aeval pb.gen E.g ≠ 0 := by
    intro h0
    rw [hevalθ] at h0
    obtain ⟨S, hS⟩ := dvd_of_aeval_eq_zero pb hP hθ hdeg h0
    have h1 := congrArg (Polynomial.map (residue A)) hS
    change (a * P + b * derivative P).map (residue A) = _ at h1
    rw [hab, Polynomial.map_mul] at h1
    have h2 := natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one _ h1.symm)
    rw [hP.natDegree_map, hdeg] at h2
    exact pb.dim_pos.ne' h2
  let h := E.lift pb.gen ⟨by rw [hevalθ]; exact hθ, isUnit_iff_ne_zero.mpr hgθ⟩
  have hX : h E.X = pb.gen := E.lift_X _ _
  have hh : ∀ Q : A[X], h (aeval E.X Q) = aeval pb.gen (Q.map (algebraMap A K)) := fun Q ↦ by
    rw [← Polynomial.aeval_algHom_apply, hX, hevalθ]
  have hunit : ∀ s : q.primeCompl, IsUnit (h s) := by
    intro s
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ s.2 (RingHom.mem_ker.mpr ?_)
    obtain ⟨Q, n, hQ⟩ := exists_mul_aeval_g_pow E s
    have h1 := congrArg h hQ
    rw [map_mul, h0, zero_mul, hh] at h1
    obtain ⟨S, hS⟩ := dvd_of_aeval_eq_zero pb hP hθ hdeg h1.symm
    have h2 := congrArg ev hQ
    rwa [map_mul, map_pow, hevg, one_pow, mul_one, hev, hS, Polynomial.map_mul, eval_mul,
      hc.eq_zero, zero_mul] at h2
  -- `B_q → L`
  let hloc : Localization.AtPrime q →+* L :=
    IsLocalization.lift (S := Localization.AtPrime q) hunit
  have hloc_alg : ∀ z, hloc (algebraMap E.Ring _ z) = h z :=
    IsLocalization.lift_eq (S := Localization.AtPrime q) hunit
  have hlocA : ∀ r : A, hloc (algebraMap A (Localization.AtPrime q) r) = algebraMap K L r :=
    fun r ↦ by
      rw [IsScalarTower.algebraMap_apply A E.Ring (Localization.AtPrime q), hloc_alg, h.commutes]
      rfl
  have hmax : ∀ z ∈ maximalIdeal (Localization.AtPrime q), ∀ t, hloc z * hloc t ≠ 1 := by
    intro z hz t h1
    have hu := (isUnit_one_sub_self_of_mem_nonunits _
      ((mem_maximalIdeal _).mp (Ideal.mul_mem_right t _ hz))).map hloc
    rw [map_sub, map_one, map_mul, h1, sub_self] at hu
    exact not_isUnit_zero hu
  -- its image `V` is a valuation subring of `L`
  let V : ValuationSubring L :=
    { hloc.range with
      mem_or_inv_mem' := fun x ↦ by
        obtain ⟨Q, c', hc', hcx⟩ := exists_mul_eq_aeval (A := A) pb.adjoin_gen_eq_top x
        have hc0 : algebraMap K L c' ≠ 0 :=
          (_root_.map_ne_zero _).mpr fun h0 ↦ hc' (Subtype.ext h0)
        obtain ⟨t, ht | ht⟩ := ValuationRing.cond
          (algebraMap E.Ring (Localization.AtPrime q) (aeval E.X Q))
          (algebraMap A (Localization.AtPrime q) c')
        · have h1 := congrArg hloc ht
          rw [map_mul, hloc_alg, hh, ← hcx, hlocA] at h1
          have h2 : x * hloc t = 1 :=
            mul_left_cancel₀ hc0 (by rw [mul_one, ← mul_assoc]; exact h1)
          exact Or.inr ⟨t, (eq_inv_of_mul_eq_one_right h2)⟩
        · have h1 := congrArg hloc ht
          rw [map_mul, hlocA, hloc_alg, hh, ← hcx] at h1
          exact Or.inl ⟨t, mul_left_cancel₀ hc0 h1⟩ }
  have hmemV : ∀ t, hloc t ∈ V := fun t ↦ ⟨t, rfl⟩
  have hltV : ∀ z ∈ maximalIdeal (Localization.AtPrime q), V.valuation (hloc z) < 1 := by
    intro z hz
    refine lt_of_le_of_ne ((V.valuation_le_one_iff _).mpr (hmemV z)) fun h1 ↦ ?_
    obtain ⟨u, hu⟩ := (V.valuation_eq_one_iff ⟨hloc z, hmemV z⟩).mpr h1
    obtain ⟨t, ht⟩ := (u⁻¹ : Vˣ).1.2
    refine hmax z hz t ?_
    have h2 : ((u : V) : L) * ((u⁻¹ : Vˣ) : V) = 1 := congrArg Subtype.val u.mul_inv
    rw [hu, ← ht] at h2
    exact h2
  refine ⟨V, ?_, fun a₀ ha₀ ↦ ?_, fun y ↦ ?_⟩
  · -- `V ∩ K = A`
    ext k
    refine ⟨fun hk ↦ ?_, fun hk ↦ ⟨algebraMap A _ ⟨k, hk⟩, hlocA _⟩⟩
    by_contra hkA
    have hk0 : k ≠ 0 := fun h0 ↦ hkA (h0 ▸ A.zero_mem)
    have hkinv : k⁻¹ ∈ A := (A.mem_or_inv_mem k).resolve_left hkA
    have hkm : (⟨k⁻¹, hkinv⟩ : A) ∈ maximalIdeal A := by
      refine (mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr fun hu ↦ hkA ?_)
      have h1 := (A.valuation_eq_one_iff ⟨k⁻¹, hkinv⟩).mp hu
      change A.valuation k⁻¹ = 1 at h1
      rw [map_inv₀, inv_eq_one] at h1
      exact (A.valuation_le_one_iff k).mp h1.le
    have hz : algebraMap A (Localization.AtPrime q) ⟨k⁻¹, hkinv⟩ ∈ maximalIdeal _ := by
      rw [IsScalarTower.algebraMap_apply A E.Ring (Localization.AtPrime q)]
      refine (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q _).mpr ?_
      rw [← Ideal.mem_comap, hq]
      exact hkm
    have h1 := hltV _ hz
    rw [hlocA] at h1
    have hu : IsUnit (⟨algebraMap K L k⁻¹, (V.valuation_le_one_iff _).mp h1.le⟩ : V) :=
      IsUnit.of_mul_eq_one ⟨algebraMap K L k, hk⟩ (Subtype.ext (by
        rw [MulMemClass.coe_mul, ← map_mul, inv_mul_cancel₀ hk0, map_one]
        rfl))
    exact h1.ne ((V.valuation_eq_one_iff _).mp hu)
  · -- `θ ≡ a₀` for a lift `a₀` of `c`
    have hz : algebraMap E.Ring (Localization.AtPrime q) (E.X - algebraMap A E.Ring a₀) ∈
        maximalIdeal _ := by
      refine (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q _).mpr ?_
      rw [RingHom.mem_ker, map_sub, E.lift_X, AlgHom.commutes, ResidueField.algebraMap_eq, ha₀,
        sub_self]
    have h1 := hltV _ hz
    rwa [hloc_alg, map_sub, hX, AlgHom.commutes] at h1
  · -- `κ(V) = κ(A)`
    obtain ⟨⟨v, t, rfl⟩, rfl⟩ := residue_surjective y
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (S := Localization.AtPrime q)
      q.primeCompl t
    have hs0 : ev s ≠ 0 := fun h0 ↦ s.2 (RingHom.mem_ker.mpr h0)
    obtain ⟨a', ha'⟩ := residue_surjective (ev r / ev s)
    refine ⟨a', ⟨algebraMap A _ a', hlocA a'⟩, ?_⟩
    have hz : IsLocalization.mk' (Localization.AtPrime q) r s - algebraMap A _ a' ∈
        maximalIdeal _ := by
      rw [← Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units (Localization.AtPrime q) s),
        mul_sub, IsLocalization.mk'_spec', IsScalarTower.algebraMap_apply A E.Ring, ← map_mul,
        ← map_sub, IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q,
        RingHom.mem_ker, map_sub, map_mul, AlgHom.commutes, ResidueField.algebraMap_eq, ha',
        mul_div_cancel₀ _ hs0, sub_self]
    have h1 := hltV _ hz
    rw [map_sub, hlocA] at h1
    rw [eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    exact h1

/-- **`[L : K]` extensions of `A` with residue field `κ(A)`** if `P̄` splits (Stacks, Tag 0ASJ).
Let `θ` generate `L/K`, with `θ` a root of a monic `P ∈ A[X]` of degree `[L : K]` whose reduction
`P̄` is separable and splits over `κ(A)`. Then `A` has `[L : K]` distinct extensions to `L`, each
with residue field `κ(A)`: one for each root `c` of `P̄` (`exists_comap_eq_of_isRoot`), in which
`θ` reduces to `c`. -/
theorem exists_finset_of_splits (pb : PowerBasis K L) {P : A[X]} (hP : P.Monic)
    (hθ : aeval pb.gen (P.map (algebraMap A K)) = 0) (hdeg : P.natDegree = pb.dim)
    (hsep : (P.map (residue A)).Separable) (hspl : (P.map (residue A)).Splits) :
    ∃ S : Finset (ValuationSubring L), S.card = pb.dim ∧ ∀ V ∈ S,
      V.comap (algebraMap K L) = A ∧
        ∀ y : ResidueField V, ∃ (a : K) (h : algebraMap K L a ∈ V), residue V ⟨_, h⟩ = y := by
  classical
  have key : ∀ c ∈ (P.map (residue A)).roots.toFinset, ∃ V : ValuationSubring L,
      V.comap (algebraMap K L) = A ∧
        (∀ a : A, residue A a = c → V.valuation (pb.gen - algebraMap K L a) < 1) ∧
        ∀ y : ResidueField V, ∃ (a : K) (h : algebraMap K L a ∈ V), residue V ⟨_, h⟩ = y :=
    fun c hc ↦ exists_comap_eq_of_isRoot pb hP hθ hdeg hsep
      (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hc))
  choose! Vf hVf using key
  refine ⟨(P.map (residue A)).roots.toFinset.image Vf, ?_, fun V hV ↦ ?_⟩
  · rw [Finset.card_image_of_injOn, Multiset.toFinset_card_of_nodup (nodup_roots hsep),
      splits_iff_card_roots.mp hspl, hP.natDegree_map, hdeg]
    intro c hc c' hc' hcc'
    obtain ⟨a, rfl⟩ := residue_surjective c
    obtain ⟨a', rfl⟩ := residue_surjective c'
    have h1 := (hVf _ hc).2.1 a rfl
    have h2 := (hVf _ hc').2.1 a' rfl
    rw [hcc'] at h1
    set V := Vf (residue A a')
    have h3 : V.valuation (algebraMap K L ((a' - a : A) : K)) < 1 := by
      have h4 : algebraMap K L ((a' - a : A) : K) =
          (pb.gen - algebraMap K L a) - (pb.gen - algebraMap K L a') := by
        rw [AddSubgroupClass.coe_sub, map_sub]
        ring
      rw [h4]
      exact (Valuation.map_sub _ _ _).trans_lt (max_lt h1 h2)
    have h5 : A.valuation ((a' - a : A) : K) < 1 := by
      refine lt_of_le_of_ne (A.valuation_le_one _) fun h6 ↦ h3.ne ?_
      have h7 := valuation_apply_eq_of_comap V (algebraMap K L) (x := ((a' - a : A) : K))
        (y := 1) (by rw [(hVf _ hc').1, h6, map_one])
      rwa [map_one, map_one] at h7
    have h8 := (residue_eq_zero_iff _).mpr ((A.valuation_lt_one_iff _).mpr h5)
    rw [map_sub, sub_eq_zero] at h8
    exact h8.symm
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hV
    exact ⟨(hVf c hc).1, (hVf c hc).2.2⟩

end Etale

end EtaleExtension

/-! ### Residue fields of valuations over `𝒪_{ℂ_p}` -/

namespace OverInt

variable {p : ℕ} [Fact p.Prime] {F F' : Type} [Field F] [Algebra ℂ_[p] F] [Field F']
  [Algebra ℂ_[p] F'] [Algebra F F'] [IsScalarTower ℂ_[p] F F']

/-- **The map `κ(w) → κ(w')` of residue fields, as `κ`-algebras**, for valuation subrings `w`,
`w'` of `F ⊆ F'` over `𝒪_{ℂ_p}` with `w' ∩ F = w`. -/
def residueAlgHom (w : OverInt p F) (w' : OverInt p F') (h : w'.1.comap (algebraMap F F') = w.1) :
    ResidueField w.1 →ₐ[κ p] ResidueField w'.1 :=
  have := EtaleExtension.isLocalHom_integralMap h
  { ResidueField.map (integralMap h) with
    commutes' := fun r ↦ by
      obtain ⟨r, rfl⟩ := residue_surjective r
      have := Standard.isLocalHom_integralMap w.2
      have := Standard.isLocalHom_integralMap w'.2
      change ResidueField.map (integralMap h) (ResidueField.map (integralMap w.2) (residue _ r)) =
        ResidueField.map (integralMap w'.2) (residue _ r)
      rw [ResidueField.map_residue, ResidueField.map_residue, ResidueField.map_residue]
      congr 1
      exact Subtype.ext (IsScalarTower.algebraMap_apply ℂ_[p] F F' r).symm }

/-- `OverInt.residueAlgHom` on residues: `x̄ ↦ x̄`. -/
theorem residueAlgHom_residue (w : OverInt p F) (w' : OverInt p F')
    (h : w'.1.comap (algebraMap F F') = w.1) (x : F) (hx : x ∈ w.1)
    (hx' : algebraMap F F' x ∈ w'.1) :
    residueAlgHom w w' h (residue w.1 ⟨x, hx⟩) = residue w'.1 ⟨algebraMap F F' x, hx'⟩ :=
  have := EtaleExtension.isLocalHom_integralMap h
  ResidueField.map_residue (integralMap h) ⟨x, hx⟩

end OverInt

end SectionConjecture
