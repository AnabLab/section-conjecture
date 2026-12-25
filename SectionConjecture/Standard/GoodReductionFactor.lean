import SectionConjecture.AbelianVarieties.GoodReduction
import SectionConjecture.Foundations.AbVarBridge
import SectionConjecture.Standard.NeronOggShafarevich
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic

/-!
# Good reduction passes to isogeny factors (S2 of Lemma 4.1, #871)

Standard result S2 of the plan for Lemma 4.1 (`lem:splitgood`, #716 and #868): over a discrete
valuation ring, if `Σ_i s_i t_i = [N]` on `B` with `N ≠ 0`, for homomorphisms `t_i : B → A_i`
and `s_i : A_i → B`, and every `A_i` has good reduction, then so does `B`. The homomorphisms
extend to the good models by `GoodModel.existsUnique_isExtension`.

The proof follows Serre–Tate: choose a prime `ℓ ∤ N` invertible in the residue field. Inertia
fixes `A_i[ℓ^∞]` (`inertia_fixes_torsion_of_hasGoodReduction`), so for `x ∈ B[ℓ^n]` and `τ` in
inertia, `y = τx - x` is killed by every `t_i`, hence by `N = Σ s_i t_i`, and by `ℓ^n`; so `y = 0`,
and `B` has good reduction by `hasGoodReduction_of_inertia_fixes_torsion`.

Searched Mathlib, TauCeti and openai/math for the Néron–Ogg–Shafarevich criterion or for good
reduction of isogeny factors: none has them. openai/math has the Néron extension property for
abelian schemes over a DVR (`AbelianScheme.HomExtension`), and Néron models over global function
fields behind specification classes (`FunctionFieldBSD.NeronModels`), which do not apply here.
-/

noncomputable section

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

variable {k : Type} [Field k]

/-- Chevalley extension of a valuation subring along a field extension. -/
private theorem exists_prolongation {E M : Type} [Field E] [Field M] [Algebra E M]
    (V : ValuationSubring E) :
    ∃ W : ValuationSubring M, ∀ x : E, algebraMap E M x ∈ W ↔ x ∈ V := by
  let i := algebraMap E M
  let A := V.toLocalSubring.map i
  obtain ⟨W, hle, hloc⟩ := A.exists_le_valuationSubring
  refine ⟨W, fun x ↦ ⟨fun hx ↦ ?_, fun h ↦ hle ⟨x, h, rfl⟩⟩⟩
  by_contra hn
  have hx0 : x ≠ 0 := by rintro rfl; exact hn V.zero_mem
  let y : A.toSubring := ⟨i x⁻¹, x⁻¹, (V.mem_or_inv_mem x).resolve_left hn, rfl⟩
  have hy : IsUnit (Subring.inclusion hle y) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨i x, hx⟩, Subtype.ext ?_⟩
    change i x⁻¹ * i x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit y hy)
  obtain ⟨w, hw, hwz⟩ := z.2
  have h1 : i (x⁻¹ * w) = 1 := by
    rw [map_mul, hwz]
    exact congrArg Subtype.val hz
  have hxw : x = w := (inv_mul_eq_one₀ hx0).mp (i.injective (by simpa using h1))
  exact hn (hxw ▸ hw)

/-- The map `P ↦ P ≫ f` of `R`-points induced by a homomorphism of abelian varieties. -/
private def homPoint {A B : AbelianVariety k} (f : A ⟶ B) (R : Type) [CommRing R]
    [Algebra k R] : (ofTC A).Point R →+ (ofTC B).Point R where
  toFun P := Additive.ofMul (Additive.toMul P ≫ AbelianVariety.Hom.toOverHom f)
  map_zero' := MonObj.one_comp (M := A.toOver) (AbelianVariety.Hom.toOverHom f)
  map_add' P Q := MonObj.mul_comp (M := A.toOver) (Additive.toMul P) (Additive.toMul Q)
    (AbelianVariety.Hom.toOverHom f)

private theorem homPoint_comp {A B C : AbelianVariety k} (f : A ⟶ B) (g : B ⟶ C) (R : Type)
    [CommRing R] [Algebra k R] (P : (ofTC A).Point R) :
    homPoint (f ≫ g) R P = homPoint g R (homPoint f R P) := by
  change Additive.ofMul (_ ≫ AbelianVariety.Hom.toOverHom (f ≫ g)) =
    Additive.ofMul ((_ ≫ _) ≫ _)
  rw [AbelianVariety.Hom.toOverHom_comp]
  exact congrArg _ (Category.assoc _ _ _).symm

private theorem homPoint_map {A B : AbelianVariety k} (f : A ⟶ B) {R S : Type} [CommRing R]
    [Algebra k R] [CommRing S] [Algebra k S] (g : R →ₐ[k] S) (P : (ofTC A).Point R) :
    homPoint f S ((ofTC A).map g P) = (ofTC B).map g (homPoint f R P) := by
  change Additive.ofMul ((SAV.specMap g ≫ Additive.toMul P) ≫ _) =
    Additive.ofMul (SAV.specMap g ≫ Additive.toMul P ≫ _)
  exact congrArg _ (Category.assoc _ _ _)

/-- `x ↦ x ≫ e` on points is additive in the endomorphism `e`. -/
private def endPoint (B : AbelianVariety k) (R : Type) [CommRing R] [Algebra k R] :
    AbelianVariety.End B →+ ((ofTC B).Point R →+ (ofTC B).Point R) :=
  AddMonoidHom.mk' (fun e ↦ homPoint (AbelianVariety.End.toHom e) R) fun e e' ↦ by
    ext P
    change Additive.ofMul (Additive.toMul P ≫
        AbelianVariety.Hom.toOverHom (AbelianVariety.End.toHom (e + e'))) = _
    rw [AbelianVariety.End.toHom_add, AbelianVariety.Hom.toOverHom_mul]
    exact congrArg Additive.ofMul (MonObj.comp_mul (M := B.toOver) _ _ _)

/-- **Standard result.** (S2 of Lemma 4.1.) Let `O ⊆ k` be a discrete valuation ring with
fraction field `k`, `B` and `A_i` (`i` in a finite set) abelian varieties over `k`, and
`t_i : B → A_i`, `s_i : A_i → B` homomorphisms with `Σ_i s_i ∘ t_i = [N]` on `B` for some
`N > 0`. If every `A_i` has good reduction over `O`, then so does `B`.

Proof in the literature. Fix a prime `ℓ` different from the residue characteristic. The map
`(t_i) : T_ℓ B → ⊕_i T_ℓ A_i` is injective, since composing it with `Σ s_i` gives
multiplication by `N` on the torsion-free `T_ℓ B`, and it commutes with the Galois action. By
the Néron–Ogg–Shafarevich criterion inertia acts trivially on every `T_ℓ A_i`, hence on
`T_ℓ B`, so `B` has good reduction by the same criterion: J.-P. Serre, J. Tate, *Good reduction
of abelian varieties*, Ann. of Math. 88 (1968), §1, Theorem 1 and Corollary 2; S. Bosch,
W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer, 1990, §7.4, Theorem 5. Its Néron model
is then an abelian scheme, a good model in the sense of `SAV.AbVar.GoodModel` (BLR §1.2,
Proposition 8). -/
theorem hasGoodReduction_of_sum_comp_eq (O : ValuationSubring k) [IsDiscreteValuationRing O]
    {B : AbelianVariety k} {ι : Type} [Fintype ι] {A : ι → AbelianVariety k}
    (t : ∀ i, B ⟶ A i) (s : ∀ i, A i ⟶ B) {N : ℕ} (hN : 0 < N)
    (h : ∑ i, AbelianVariety.End.ofHom (t i ≫ s i) = (N : AbelianVariety.End B))
    (hA : ∀ i, (ofTC (A i)).HasGoodReduction O) :
    (ofTC B).HasGoodReduction O := by
  classical
  set κ := IsLocalRing.ResidueField O
  obtain ⟨ℓ, hℓ, hℓN, hℓO⟩ : ∃ ℓ : ℕ, ℓ.Prime ∧ ¬ ℓ ∣ N ∧ (ℓ : κ) ≠ 0 := by
    obtain ⟨ℓ, hge, hℓ⟩ := Nat.exists_infinite_primes (N + ringChar κ + 1)
    refine ⟨ℓ, hℓ, fun hd ↦ ?_, fun h0 ↦ ?_⟩
    · have := Nat.le_of_dvd hN hd
      omega
    · rw [CharP.cast_eq_zero_iff κ (ringChar κ)] at h0
      rcases (Nat.dvd_prime hℓ).1 h0 with h1 | h1
      · exact CharP.ringChar_ne_one h1
      · omega
  let Ω := AlgebraicClosure k
  obtain ⟨W, hW⟩ := exists_prolongation (M := Ω) O
  have hW' : W.comap (algebraMap k Ω) = O := by
    ext x
    exact hW x
  -- `Σ_i s_i t_i = [N]` on points
  have hsum (z : (ofTC B).Point Ω) : ∑ i, homPoint (s i) Ω (homPoint (t i) Ω z) = N • z := by
    have := congrArg (fun e ↦ endPoint B Ω e z) h
    simp only [map_sum, AddMonoidHom.finsetSum_apply] at this
    convert this using 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (homPoint_comp (t i) (s i) Ω z).symm
    · rw [← nsmul_one, map_nsmul, AddMonoidHom.nsmul_apply]
      congr 1
  refine hasGoodReduction_of_inertia_fixes_torsion O W hW' (ofTC B) ℓ hℓ hℓO ?_
  intro τ hτ hI n x hx
  set y := (ofTC B).map (τ : Ω →ₐ[k] Ω) x - x with hy
  have hyℓ : ℓ ^ n • y = 0 := by
    rw [hy, smul_sub, ← map_nsmul, hx, map_zero, sub_zero]
  have hyt (i : ι) : homPoint (t i) Ω y = 0 := by
    have hxi : ℓ ^ n • homPoint (t i) Ω x = 0 := by rw [← map_nsmul, hx, map_zero]
    rw [hy, map_sub, homPoint_map, inertia_fixes_torsion_of_hasGoodReduction O W hW'
      (ofTC (A i)) (hA i) ℓ hℓ hℓO τ hτ hI n _ hxi, sub_self]
  have hyN : N • y = 0 := by
    rw [← hsum]
    simp [hyt]
  have hcop : Nat.Coprime (ℓ ^ n) N :=
    Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hℓ).2 hℓN)
  have h1 : addOrderOf y = 1 :=
    Nat.eq_one_of_dvd_coprimes hcop (addOrderOf_dvd_of_nsmul_eq_zero hyℓ)
      (addOrderOf_dvd_of_nsmul_eq_zero hyN)
  rwa [AddMonoid.addOrderOf_eq_one_iff, hy, sub_eq_zero] at h1

end SectionConjecture.Standard
