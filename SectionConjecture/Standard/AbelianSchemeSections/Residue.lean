import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.NumDen
import SectionConjecture.Standard.AbelianSchemeSections.Blowup
import SectionConjecture.Standard.AbelianSchemeSections.Transform

/-!
# Residue fields of valuations centered on a regular surface

A transcendental residue determines a fraction. The colength of a pair
representing this fraction bounds the number of quadratic transforms
needed to reach the generic point of an exceptional line.
-/

namespace SectionConjecture.SectionExtension

open IsLocalRing Polynomial
open scoped ENat nonZeroDivisors

universe u

section Ruled

variable {k L : Type u} [Field k] [Field L]

/-- The extension is a rational function field in one variable after an
algebraic extension of the constants. -/
def RuledExtension (σ : k →+* L) : Prop :=
  ∃ (K : Type u) (_ : Field K) (φ : k →+* K) (ψ : K →+* L), φ.IsIntegral ∧
    ψ.comp φ = σ ∧ letI := ψ.toAlgebra
    ∃ t : L, Transcendental K t ∧ IntermediateField.adjoin K ({t} : Set L) = ⊤

/-- An algebraic extension of constants can be absorbed into the one
appearing in a ruled extension. -/
theorem RuledExtension.comp {K : Type u} [Field K] (σ : k →+* K) (τ : K →+* L)
    (hσ : σ.IsIntegral) (hτ : RuledExtension τ) : RuledExtension (τ.comp σ) := by
  obtain ⟨M, m, φ, ψ, hφ, h, hr⟩ := hτ
  exact ⟨M, m, φ.comp σ, ψ, hσ.trans _ _ hφ, by rw [← RingHom.comp_assoc, h], hr⟩

theorem RuledExtension.of_generator (σ : k →+* L) (t : L)
    (ht : letI := σ.toAlgebra; Transcendental k t)
    (hgen : letI := σ.toAlgebra; IntermediateField.adjoin k ({t} : Set L) = ⊤) :
    RuledExtension σ := by
  refine ⟨k, inferInstance, RingHom.id _, σ, ?_, RingHom.comp_id _, t, ht, hgen⟩
  exact (RingHom.Finite.of_surjective _ Function.surjective_id).to_isIntegral

end Ruled

section GenericCenter

/-- At the generic point of an exceptional component, a principal residue kernel allows
cancellation of common factors from fractions. Thus the residues of the chart generate the
whole residue field. -/
theorem residue_generated {k B V : Type u} [Field k] [CommRing B] [IsDomain B]
    [IsNoetherianRing B] [CommRing V] [IsDomain V] [IsLocalRing V] [Algebra k (ResidueField V)]
    (g : B →+* V) (hg : Function.Injective g)
    (hgen : ∀ t : V, ∃ a b : B, b ≠ 0 ∧ g a = g b * t)
    (x : B) (hx : x ≠ 0) (hker : RingHom.ker ((residue V).comp g) = Ideal.span {x})
    (t : ResidueField V)
    (h : ∀ b : B, residue V (g b) ∈ Algebra.adjoin k ({t} : Set (ResidueField V))) :
    IntermediateField.adjoin k ({t} : Set (ResidueField V)) = ⊤ := by
  let I : Ideal B := Ideal.span {x}
  have hI : I ≠ ⊤ := by
    change Ideal.span {x} ≠ ⊤
    rw [← hker]
    exact RingHom.ker_ne_top _
  have hres (a : B) : residue V (g a) = 0 ↔ a ∈ I := by
    change a ∈ RingHom.ker ((residue V).comp g) ↔ a ∈ Ideal.span {x}
    rw [hker]
  have hgx : g x ≠ 0 := fun h0 ↦ hx (hg (h0.trans (map_zero g).symm))
  apply top_unique
  intro z _
  obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective (R := V) z
  have cancel (n : ℕ) {a b : B} (hb : b ∉ I ^ n) (hab : g a = g b * w) :
      ∃ c d : B, d ∉ I ∧ g c = g d * w := by
    induction n generalizing a b with
    | zero => simp at hb
    | succ n ih =>
      by_cases hbI : b ∈ I
      · have haI : a ∈ I := (hres a).mp (by rw [hab, map_mul, (hres b).mpr hbI, zero_mul])
        obtain ⟨a', rfl⟩ := Ideal.mem_span_singleton.mp haI
        obtain ⟨b', rfl⟩ := Ideal.mem_span_singleton.mp hbI
        have hb' : b' ∉ I ^ n := fun hmem ↦ hb (by
          rw [pow_succ']
          exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hmem)
        apply ih hb'
        apply mul_left_cancel₀ hgx
        simpa only [map_mul, mul_assoc] using hab
      · exact ⟨a, b, hbI, hab⟩
  obtain ⟨a, b, hb, hab⟩ := hgen w
  have hbound : ∃ n : ℕ, b ∉ I ^ n := by
    by_contra! hpow
    have hm : b ∈ ⨅ n : ℕ, I ^ n := Ideal.mem_iInf.mpr hpow
    rw [Ideal.iInf_pow_eq_bot_of_isDomain I hI] at hm
    exact hb (Ideal.mem_bot.mp hm)
  obtain ⟨n, hn⟩ := hbound
  obtain ⟨c, d, hd, hcd⟩ := cancel n hn hab
  have hd0 : residue V (g d) ≠ 0 := (hres d).not.mpr hd
  refine IntermediateField.mem_adjoin_iff_div.mpr
    ⟨residue V (g c), h c, residue V (g d), h d, (eq_div_iff hd0).mpr ?_⟩
  rw [hcd, map_mul, mul_comm]

end GenericCenter

section ClosedCenter

variable {R B V : Type u} [CommRing R] [IsLocalRing R] [CommRing B]
    [CommRing V] [IsLocalRing V] [Algebra R B]

/-- Every element of a simple blowup chart reduces to a polynomial in the
residue of the slope. -/
theorem chart_residue (i : R →+* V) [IsLocalHom i] (g : B →+* V)
    (hg : g.comp (algebraMap R B) = i) (z : B) (hgen : Algebra.adjoin R ({z} : Set B) = ⊤)
    (f : B →+* (ResidueField R)[X]) (hfz : f z = X)
    (hfi : ∀ a : R, f (algebraMap R B a) = C (residue R a)) (b : B) :
    letI := (ResidueField.map i).toAlgebra
    residue V (g b) = aeval (residue V (g z)) (f b) := by
  let := (ResidueField.map i).toAlgebra
  have hb : b ∈ Algebra.adjoin R ({z} : Set B) := hgen ▸ trivial
  induction hb using Algebra.adjoin_induction with
  | mem b hb =>
    obtain rfl : b = z := hb
    rw [hfz, aeval_X]
  | algebraMap a =>
    rw [hfi, aeval_C]
    change residue V ((g.comp (algebraMap R B)) a) = ResidueField.map i (residue R a)
    rw [hg, ResidueField.map_residue]
  | add b c _ _ hb hc => rw [map_add, map_add, map_add, map_add, hb, hc]
  | mul b c _ _ hb hc => rw [map_mul, map_mul, map_mul, map_mul, hb, hc]

omit [Algebra R B] in
/-- Algebraicity of a slope gives an algebraic extension of residue fields at
the chosen closed point of the chart. -/
theorem integral_residue_of_chart
    (i : R →+* V) [IsLocalHom i] (g : B →+* V)
    (P : Ideal B) [P.IsPrime] (S : Type u) [CommRing S] [IsLocalRing S]
    [Algebra B S] [IsLocalization.AtPrime S P] (j : S →+* V) [IsLocalHom j]
    (hj : j.comp (algebraMap B S) = g) (l : R →+* S) [IsLocalHom l] (hl : j.comp l = i)
    (t : ResidueField V)
    (ht : letI := (ResidueField.map i).toAlgebra; IsAlgebraic (ResidueField R) t)
    (h : letI := (ResidueField.map i).toAlgebra
         ∀ b : B, residue V (g b) ∈ Algebra.adjoin (ResidueField R) ({t} : Set (ResidueField V))) :
    (ResidueField.map l).IsIntegral := by
  let := (ResidueField.map i).toAlgebra
  let A := algebraicClosure (ResidueField R) (ResidueField V)
  have hA (b : B) : residue V (g b) ∈ A :=
    (Algebra.adjoin_le (S := A.toSubalgebra)
      (Set.singleton_subset_iff.mpr (mem_algebraicClosure_iff.mpr ht))) (h b)
  intro x
  obtain ⟨s, rfl⟩ := residue_surjective x
  apply (RingHom.IsIntegralElem.map_iff (g := ResidueField.map j)
    (ResidueField.map j).injective).mp
  have heq : (ResidueField.map j).comp (ResidueField.map l) = ResidueField.map i := by
    ext y
    obtain ⟨r, rfl⟩ := residue_surjective y
    exact congrArg (residue V) (DFunLike.congr_fun hl r)
  rw [heq, ResidueField.map_residue]
  apply isAlgebraic_iff_isIntegral.mp
  apply mem_algebraicClosure_iff.mp
  obtain ⟨⟨b, q⟩, hb⟩ := IsLocalization.surj P.primeCompl s
  have hu : residue V (g q) ≠ 0 := by
    rw [← hj, RingHom.comp_apply]
    exact (residue_ne_zero_iff_isUnit _).mpr ((IsLocalization.map_units S q).map j)
  have he : residue V (j s) = residue V (g b) / residue V (g q) := by
    apply (eq_div_iff hu).mpr
    rw [← hj, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, ← map_mul, hb]
  rw [he]
  exact A.div_mem (hA b) (hA q)

end ClosedCenter

section Descent

variable {R F : Type u} [CommRing R] [IsRegularLocalRing R] [Field F]
    [Algebra R F] [IsFractionRing R F]

private theorem reduced_pair (V : ValuationSubring F) (i : R →+* V)
    (hi : V.subtype.comp i = algebraMap R F) (t : V) :
    ∃ a b : R, b ≠ 0 ∧ IsRelPrime a b ∧ i a = i b * t := by
  have : IsDomain R := IsRegularLocalRing.isDomain _
  have := IsRegularLocalRing.uniqueFactorizationMonoid R
  obtain ⟨a, b, hab, he⟩ := IsFractionRing.exists_reduced_fraction R (t : F)
  refine ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp b.property, hab, ?_⟩
  apply V.subtype_injective
  rw [map_mul, ← RingHom.comp_apply, ← RingHom.comp_apply, hi, mul_comm]
  exact IsLocalization.mk'_eq_iff_eq_mul.mp he

omit [Algebra R F] [IsFractionRing R F] in
private theorem proper_pair (V : ValuationSubring F) (i : R →+* V) [IsLocalHom i]
    (t : V) (ht : ¬ (ResidueField.map i).IsIntegralElem (residue V t))
    (a b : R) (he : i a = i b * t) : Ideal.span ({a, b} : Set R) ≠ ⊤ := by
  have hb : residue V (i b) = 0 := by
    by_contra hb
    apply ht
    have e : residue V t = ResidueField.map i (residue R a / residue R b) := by
      rw [map_div₀, ResidueField.map_residue, ResidueField.map_residue,
        eq_div_iff hb, he, map_mul, mul_comm]
    rw [e]
    exact RingHom.isIntegralElem_map _
  have mem (r : R) (hr : residue V (i r) = 0) : r ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, ← map_eq_zero_iff _ (ResidueField.map i).injective,
      ResidueField.map_residue]
    exact hr
  apply ne_top_of_le_ne_top (show maximalIdeal R ≠ ⊤ from Ideal.IsPrime.ne_top')
  rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨mem a (by rw [he, map_mul, hb, zero_mul]), mem b hb⟩

private theorem nonintegral_of_tower {k L M : Type u} [Field k] [Field L] [Field M]
    (f : k →+* L) (g : L →+* M) (hf : f.IsIntegral) (t : M)
    (ht : ¬ (g.comp f).IsIntegralElem t) : ¬ g.IsIntegralElem t := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : IsScalarTower k L M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral k L := ⟨hf⟩
  exact fun h ↦ ht (isIntegral_trans t (show IsIntegral L t from h))

/-- Induction hypothesis for a fraction representing a fixed transcendental residue.
Its size is the colength of the ideal generated by its numerator and denominator. -/
private def RuledBelow (V : ValuationSubring F) (t : V) (n : ℕ) : Prop :=
  ∀ {S : Type u} [CommRing S] [IsRegularLocalRing S] [Algebra S F] [IsFractionRing S F],
    ringKrullDim S = 2 → ∀ (j : S →+* V) [IsLocalHom j],
    V.subtype.comp j = algebraMap S F →
    ¬ (ResidueField.map j).IsIntegralElem (residue V t) →
    ∀ (a b : S), b ≠ 0 → j a = j b * t →
    Order.coheight (Ideal.span ({a, b} : Set S)) < n → RuledExtension (ResidueField.map j)

set_option maxHeartbeats 400000 in
private theorem ruled_of_chart (V : ValuationSubring F) (i : R →+* V) [IsLocalHom i]
    (hi : V.subtype.comp i = algebraMap R F)
    (t : V) (ht : ¬ (ResidueField.map i).IsIntegralElem (residue V t))
    (a b : R) (hb : b ≠ 0) (he : i a = i b * t)
    (n : ℕ) (hn : Order.coheight (Ideal.span ({a, b} : Set R)) ≤ n) (ih : RuledBelow V t n)
    (x y : R) (hx : x ∈ maximalIdeal R) (hx' : x ∉ (maximalIdeal R) ^ 2)
    (hy : y ∉ Ideal.span {x}) (hm : maximalIdeal R = Ideal.span ({x, y} : Set R))
    {B : Type u} [CommRing B] [IsDomain B] [IsNoetherianRing B] [Algebra R B]
    (g : B →+* V) (hg : Function.Injective g) (hgi : g.comp (algebraMap R B) = i)
    (z : B) (hz : algebraMap R B x * z = algebraMap R B y)
    (hgen : Algebra.adjoin R ({z} : Set B) = ⊤) : RuledExtension (ResidueField.map i) := by
  have : IsDomain R := IsRegularLocalRing.isDomain _
  let β := algebraMap R B
  have hβ : Function.Injective β := by
    intro r s h
    apply IsFractionRing.injective R F
    rw [← hi, ← hgi]
    exact congrArg (V.subtype.comp g) h
  have hx0 : β x ≠ 0 := (map_ne_zero_iff _ hβ).mpr (by
    rintro rfl
    exact hx' (Ideal.zero_mem _))
  obtain ⟨f, hf, hker, hfz, hfi⟩ := exists_chart_quotient hβ x y hx hx' hy hm z hz hgen
  let P := RingHom.ker ((residue V).comp g)
  have : P.IsPrime := RingHom.ker_isPrime _
  have hp : β x ∈ P := by
    change residue V ((g.comp (algebraMap R B)) x) = 0
    rw [hgi, ← ResidueField.map_residue, (residue_eq_zero_iff x).mpr hx, map_zero]
  let := (ResidueField.map i).toAlgebra
  let r := residue V (g z)
  have hres (c : B) : residue V (g c) = aeval r (f c) :=
    chart_residue i g hgi z hgen f hfz hfi c
  have hmem (c : B) : residue V (g c) ∈ Algebra.adjoin (ResidueField R) {r} := by
    rw [hres]
    exact aeval_mem_adjoin_singleton _ _
  by_cases hP : P = RingHom.ker f
  · have htr : Transcendental (ResidueField R) r := by
      apply transcendental_iff_injective.mpr
      refine (injective_iff_map_eq_zero _).mpr ?_
      intro p hp
      obtain ⟨c, rfl⟩ := hf p
      change c ∈ RingHom.ker f
      rw [← hP]
      exact (hres c).trans hp
    apply RuledExtension.of_generator _ r htr
    apply residue_generated g hg _ (β x) hx0 (hP.trans hker) r hmem
    intro w
    obtain ⟨a, b, hb, _, hab⟩ := reduced_pair V i hi w
    refine ⟨β a, β b, (map_ne_zero_iff _ hβ).mpr hb, ?_⟩
    rw [← hgi] at hab
    exact hab
  have halg : IsAlgebraic (ResidueField R) r := by
    by_contra ht'
    apply hP
    ext c
    rw [RingHom.mem_ker, RingHom.comp_apply, hres, RingHom.mem_ker]
    exact map_eq_zero_iff _ (transcendental_iff_injective.mp ht')
  let S := Localization.AtPrime P
  obtain ⟨hreg, hd⟩ := regular_chart_localization (β x) hx0 f hf hker P hp hP
  have : IsDomain S := IsRegularLocalRing.isDomain _
  obtain ⟨j, hj, hjinj, hjg, hfrac⟩ := exists_center V g hg
    (by rw [RingHom.comp_assoc, hgi, hi]) P rfl
  let l := (algebraMap B S).comp β
  have hl : j.comp l = i := by
    dsimp only [l, β, S]
    rw [← RingHom.comp_assoc, hjg, hgi]
  have : IsLocalHom l := by
    have : IsLocalHom (j.comp l) := by rw [hl]; infer_instance
    exact isLocalHom_of_comp l j
  have hint := integral_residue_of_chart i g P S j hjg l hl r halg hmem
  have hmap : (ResidueField.map j).comp (ResidueField.map l) = ResidueField.map i := by
    ext w
    obtain ⟨s, rfl⟩ := residue_surjective w
    exact congrArg (residue V) (DFunLike.congr_fun hl s)
  obtain ⟨a', b', d, ea, eb, hd0, hb', hs⟩ := shorter_pair β hβ x y z hx
    ((map_ne_zero_iff _ hβ).mp hx0) hm hz f hfz hfi hf hker P hp S
    a b hb (proper_pair V i t ht a b he) n hn
  rw [← hmap]
  apply RuledExtension.comp _ _ hint
  let := (V.subtype.comp j).toAlgebra
  refine ih hd j rfl (nonintegral_of_tower _ _ hint _ (by rw [hmap]; exact ht)) a' b' hb' ?_ hs
  apply mul_left_cancel₀ ((map_ne_zero_iff _ hjinj).mpr hd0)
  rw [← map_mul, ← ea, ← mul_assoc, ← map_mul, ← eb]
  rw [← hl] at he
  exact he

private theorem ruledBelow (V : ValuationSubring F) (t : V) (n : ℕ) : RuledBelow V t n := by
  induction n with
  | zero =>
    intro S _ _ _ _ hd j hj he ht a b hb hab hn
    simp at hn
  | succ n ih =>
    intro S _ _ _ _ hd j hj he ht a b hb hab hn
    rw [Nat.cast_succ, ENat.lt_natCast_add_one_iff] at hn
    obtain ⟨x, y, w, hx, hx', hy, hm, hw⟩ := exists_oriented_parameters hd j
    let := j.toAlgebra
    let B := Algebra.adjoin S ({w} : Set V)
    let z : B := ⟨w, Algebra.self_mem_adjoin_singleton S _⟩
    have hgen : Algebra.adjoin S ({z} : Set B) = ⊤ := by
      apply Subalgebra.map_injective (f := B.val) Subtype.val_injective
      rw [AlgHom.map_adjoin_singleton, Algebra.map_top, Subalgebra.range_val]
      rfl
    have : Algebra.FiniteType S B := (Subalgebra.fg_iff_finiteType B).mp
      ⟨{w}, by simp [B]⟩
    have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing S B
    exact ruled_of_chart V j he t ht a b hb hab n hn ih x y hx hx' hy hm
      B.val.toRingHom Subtype.val_injective rfl z (Subtype.ext hw) hgen

/-- A valuation centered at the closed point of a regular local surface has
algebraic residue field or a rational function field in one variable over an
algebraic extension. Follow one transcendental residue through successive
quadratic transforms. At each closed center the colength decreases strictly,
so the center eventually becomes the generic point of an exceptional line. -/
theorem residue_extension (hd : ringKrullDim R = 2) (V : ValuationSubring F)
    (i : R →+* V) [IsLocalHom i] (hi : V.subtype.comp i = algebraMap R F) :
    (ResidueField.map i).IsIntegral ∨ RuledExtension (ResidueField.map i) := by
  by_cases h : (ResidueField.map i).IsIntegral
  · exact Or.inl h
  right
  obtain ⟨w, hw⟩ := not_forall.mp h
  obtain ⟨t, rfl⟩ := residue_surjective w
  obtain ⟨a, b, hb, hab, he⟩ := reduced_pair V i hi t
  have hn := coheight_span_pair_ne_top hd a b hb hab
  apply ruledBelow V t ((Order.coheight (Ideal.span ({a, b} : Set R))).toNat + 1)
    hd i hi hw a b hb he
  rw [Nat.cast_succ, ENat.lt_natCast_add_one_iff, ENat.natCast_toNat hn]

end Descent

end SectionConjecture.SectionExtension
