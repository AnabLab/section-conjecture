import SectionConjecture.Foundations.IntSubringDVR
import Mathlib.RingTheory.PowerSeries.Trunc
import SectionConjecture.PartI.IntegralLimits
import SectionConjecture.PartI.UnramifiedReduction
import OAI.NumberTheory.Transcendence.Arith.Local.Adic
import TauCeti.RingTheory.RootsOfUnity.Henselian
import TauCeti.RingTheory.Henselian.Basic

/-!
# Complete rings of integers and uniformizers

Draft §2, proof of Lemma 2.5 (`intnorms.tex`, lines 365–416).
-/

noncomputable section

namespace SectionConjecture.LocalCover

open CpExt

private theorem norm_padicComplex_pow_p (p : ℕ) [Fact p.Prime] (a : ℕ) :
    ‖(p : ℂ_[p]) ^ a‖ = (p : ℝ) ^ (-(a : ℤ)) := by
  have h := PadicComplex.norm_extends' p ((p : ℚ_[p]) ^ a)
  change ‖algebraMap ℚ_[p] ℂ_[p] ((p : ℚ_[p]) ^ a)‖ = _ at h
  simpa only [map_pow, map_natCast, Padic.norm_p_pow] using h

private theorem norm_le_iff_dvd_comap (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    (f : K →+* ℂ_[p]) {x y : (PadicComplexInt p).comap f} :
    ‖f (x : K)‖ ≤ ‖f (y : K)‖ ↔ y ∣ x := by
  rw [PadicComplex.norm_eq_norm, PadicComplex.norm_eq_norm]
  exact (Valued.toNormedField.norm_le_iff (L := ℂ_[p]) (Γ₀ := NNReal)).trans
    (Valuation.valuationSubring.integers ((PadicComplex.valued p).v.comap f)).le_iff_dvd

/-- In the integers of a subfield of `ℂ_p`, a norm bound by `p⁻ᵃ` is equivalent to
divisibility by `pᵃ`. -/
theorem norm_le_zpow_iff_dvd_intSubring (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    [Algebra k ℂ_[p]] (E : IntermediateField k ℂ_[p]) (x : intSubring p E) (a : ℕ) :
    ‖((x : E) : ℂ_[p])‖ ≤ (p : ℝ) ^ (-(a : ℤ)) ↔ (p : intSubring p E) ^ a ∣ x := by
  rw [← norm_padicComplex_pow_p p a]
  have h := norm_le_iff_dvd_comap p (K := E) E.val (x := x) (y := (p : intSubring p E) ^ a)
  change ‖((E.val : E →+* ℂ_[p]).comp (intSubring p E).subtype) x‖ ≤
    ‖((E.val : E →+* ℂ_[p]).comp (intSubring p E).subtype) ((p : intSubring p E) ^ a)‖ ↔ _ at h
  simpa only [map_pow, map_natCast] using! h

/-- If the first `e` coefficients are divisible by `p` and the image of `X^e`
has norm at most `p⁻¹`, the evaluated power series is divisible by `p`
(draft §2, equation `eq:unrclose`). -/
theorem dvd_eval_of_dvd_coeff (p : ℕ) [Fact p.Prime] {R : Type} [CommRing R]
    (v : PowerSeries R →+* PadicComplexInt p) (e : ℕ)
    (h : ‖(v PowerSeries.X : ℂ_[p])‖ ^ e ≤ (p : ℝ)⁻¹)
    (f : PowerSeries R) (hf : ∀ i < e, (p : R) ∣ PowerSeries.coeff i f) :
    (p : PadicComplexInt p) ∣ v f := by
  have hX : (p : PadicComplexInt p) ∣ (v PowerSeries.X) ^ e := by
    apply (norm_le_iff_dvd_comap p (RingHom.id ℂ_[p])
      (x := (v PowerSeries.X) ^ e) (y := (p : PadicComplexInt p))).mp
    change ‖(PadicComplexInt p).subtype (v PowerSeries.X ^ e)‖ ≤
      ‖(PadicComplexInt p).subtype (p : PadicComplexInt p)‖
    simpa only [map_pow, map_natCast, norm_pow, norm_natCast_p] using! h
  have htrunc : (p : PadicComplexInt p) ∣ v (f.trunc e : PowerSeries R) := by
    rw [PowerSeries.trunc_apply, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, map_sum]
    refine Finset.dvd_sum fun i hi ↦ ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial,
      PowerSeries.monomial_eq_C_mul_X_pow, map_mul]
    apply dvd_mul_of_dvd_left
    simpa only [map_natCast, RingHom.comp_apply] using
      map_dvd (v.comp PowerSeries.C) (hf i (Finset.mem_Ico.mp hi).2)
  rw [PowerSeries.eq_X_pow_mul_shift_add_trunc e f, map_add, map_mul, map_pow]
  exact dvd_add (dvd_mul_of_dvd_left hX _) htrunc

end SectionConjecture.LocalCover

namespace SectionConjecture.LocalCover

open CpExt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]
  (E : IntermediateField k ℂ_[p])

/-- The kernel of reduction inside `𝒪_{ℂ_p}` is the same principal ideal in `𝒪_E`. -/
theorem ker_intSubringReduction (i : ℕ) :
    RingHom.ker (intSubringReduction p E i) = Ideal.span {(p : intSubring p E) ^ (i + 1)} := by
  ext x
  rw [RingHom.mem_ker, intSubringReduction, RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, hy⟩
    have hp : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hy' : E.val (x : E) = (p : ℂ_[p]) ^ (i + 1) * (y : ℂ_[p]) := by
      change ((intSubringToPadicComplexInt p E x) : ℂ_[p]) = _
      simpa using congrArg (algebraMap (PadicComplexInt p) ℂ_[p]) hy
    have hw : E.val ((x : E) / (p : E) ^ (i + 1)) = (y : ℂ_[p]) := by
      rw [map_div₀, map_pow, map_natCast, div_eq_iff (pow_ne_zero _ hp), mul_comm]
      exact hy'
    have hw' : (x : E) / (p : E) ^ (i + 1) ∈ intSubring p E := by
      change E.val ((x : E) / (p : E) ^ (i + 1)) ∈ PadicComplexInt p
      rw [hw]
      exact y.property
    refine ⟨⟨_, hw'⟩, Subtype.ext (E.val.injective ?_)⟩
    change E.val (x : E) = E.val ((p : E) ^ (i + 1) * ((x : E) / (p : E) ^ (i + 1)))
    rw [map_mul, map_pow, map_natCast, hw]
    exact hy'
  · intro hx
    simpa using map_dvd (intSubringToPadicComplexInt p E) hx

/-- The integers of a closed subfield of `ℂ_p` are adically complete for each positive
power of `p`, by the existence and uniqueness of the limit of compatible reductions. -/
theorem isAdicComplete_intSubring (hE : IsClosed (E : Set ℂ_[p])) (i : ℕ) :
    IsAdicComplete (Ideal.span {(p : intSubring p E) ^ (i + 1)}) (intSubring p E) := by
  let I : Ideal (intSubring p E) := Ideal.span {(p : intSubring p E) ^ (i + 1)}
  let J : Ideal (intSubring p E) := Ideal.span {(p : intSubring p E)}
  have hpow (n : ℕ) : I ^ n = J ^ ((i + 1) * n) := by
    dsimp only [I, J]
    rw [pow_mul, Ideal.span_singleton_pow (p : intSubring p E) (i + 1)]
  have hmod {n : ℕ} {a b : intSubring p E} :
      a ≡ b [SMOD (I ^ n • ⊤ : Submodule (intSubring p E) (intSubring p E))] ↔
        a - b ∈ J ^ ((i + 1) * n) := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hpow]
  have hred (n : ℕ) {a b : intSubring p E} :
      intSubringReduction p E n a = intSubringReduction p E n b ↔ a - b ∈ J ^ (n + 1) := by
    dsimp only [J]
    rw [← RingHom.sub_mem_ker_iff, ker_intSubringReduction, Ideal.span_singleton_pow]
  have hle (n : ℕ) : n ≤ (i + 1) * n := by
    calc
      n = 1 * n := (one_mul n).symm
      _ ≤ (i + 1) * n := Nat.mul_le_mul_right n (Nat.succ_le_succ (Nat.zero_le i))
  change IsAdicComplete I (intSubring p E)
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    obtain ⟨a, _, huniq⟩ := existsUnique_intSubringReduction_limit p E hE (fun _ => 0) fun _ => rfl
    have hxa : x = a := huniq x fun n => (hred n).mpr <|
      Ideal.pow_le_pow_right (hle (n + 1)) (hmod.mp (hx (n + 1)))
    exact hxa.trans (huniq 0 (fun _ => rfl)).symm
  · intro f hf
    let s (n : ℕ) := f (n + 1)
    have hs (n : ℕ) : intSubringReduction p E n (s (n + 1)) = intSubringReduction p E n (s n) :=
      (hred n).mpr <| Ideal.pow_le_pow_right (hle (n + 1)) <|
        hmod.mp (hf (Nat.le_succ (n + 1))).symm
    obtain ⟨a, ha, _⟩ := existsUnique_intSubringReduction_limit p E hE s hs
    refine ⟨a, fun n => hmod.mpr ?_⟩
    let m := (i + 1) * n
    have hfm : f n - s m ∈ J ^ m :=
      hmod.mp (hf ((hle n).trans (Nat.le_succ m)))
    have hma : s m - a ∈ J ^ m :=
      Ideal.pow_le_pow_right (Nat.le_succ m) ((hred m).mp (ha m).symm)
    simpa only [sub_add_sub_cancel] using (J ^ m).add_mem hfm hma

end SectionConjecture.LocalCover

namespace SectionConjecture.CpExt

open IsLocalRing

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- A finite extension of `k` inside `ℂ_p` is closed. -/
theorem isClosed_of_finiteDimensional (L : IntermediateField k ℂ_[p])
    (hL : FiniteDimensional k L) : IsClosed (L : Set ℂ_[p]) := by
  have : IsScalarTower ℚ_[p] k L := ⟨fun a b x => Subtype.ext (smul_assoc a b (x : ℂ_[p]))⟩
  have h : FiniteDimensional ℚ_[p] L := Module.Finite.trans k L
  have : FiniteDimensional ℚ_[p] (L.toSubalgebra.restrictScalars ℚ_[p]).toSubmodule := h
  exact Submodule.closed_of_finiteDimensional
    (L.toSubalgebra.restrictScalars ℚ_[p]).toSubmodule

/-- The ring of integers `O_L` of a finite extension `L` of `k` inside `ℂ_p` is Henselian. -/
theorem henselianLocalRing_intSubring (L : IntermediateField k ℂ_[p])
    (hL : FiniteDimensional k L) : HenselianLocalRing (intSubring p L) := by
  have : CompleteSpace L := (isClosed_of_finiteDimensional p L hL).completeSpace_coe
  have e : intSubring p L = OAI.NumberTheory.Transcendence.Arith.Local.integers L := by
    ext x
    rw [mem_intSubring_iff, OAI.NumberTheory.Transcendence.Arith.Local.mem_integers]
    rfl
  rw [e]
  infer_instance

omit [Fact p.Prime] in
/-- Two `n`-th roots of unity with the same residue are equal, for `n` invertible. -/
theorem eq_of_pow_eq_one_of_residue_eq {R : Type} [CommRing R] [IsLocalRing R] {n : ℕ}
    (hn : IsUnit (n : R)) (hn0 : n ≠ 0) {z w : R} (hz : z ^ n = 1) (hw : w ^ n = 1)
    (h : residue R z = residue R w) : z = w := by
  have : NeZero n := ⟨hn0⟩
  have := TauCeti.rootsOfUnityResidue_injective hn
    (a₁ := rootsOfUnity.mkOfPowEq z hz) (a₂ := rootsOfUnity.mkOfPowEq w hw) (by
      ext
      simp [h])
  simpa using congrArg (fun ζ : rootsOfUnity n R => ((ζ : Rˣ) : R)) this

omit [Fact p.Prime] in
/-- An `n`-th root of unity in the residue field of a Henselian local ring lifts to one in the
ring, for `n` invertible. -/
theorem exists_pow_eq_one_residue_eq {R : Type} [CommRing R] [HenselianLocalRing R] {n : ℕ}
    (hn : IsUnit (n : R)) (hn0 : n ≠ 0) {c : ResidueField R} (hc : c ^ n = 1) :
    ∃ z : R, z ^ n = 1 ∧ residue R z = c := by
  obtain ⟨x₀, rfl⟩ := residue_surjective c
  have hx₀ : IsUnit x₀ := by
    rw [← residue_ne_zero_iff_isUnit]
    rintro h
    rw [h, zero_pow hn0] at hc
    exact zero_ne_one hc
  obtain ⟨z, hz, hzx⟩ := TauCeti.HenselianLocalRing.exists_pow_eq_of_residue_pow_eq hn hx₀
    (u := 1) (by rw [hc, map_one])
  exact ⟨z, hz, hzx⟩

end SectionConjecture.CpExt

namespace SectionConjecture.LocalCover

open CpExt IsLocalRing

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]
  (E : IntermediateField k ℂ_[p])

/-- An integer in an unramified subfield whose residue vanishes is a multiple of `p`. -/
theorem dvd_intSubring_of_residue_zero
    (hE : ∀ x ∈ E, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ) ^ m)
    (x : intSubring p E) (hx : residue (PadicComplexInt p) (intSubringToPadicComplexInt p E x) = 0) :
    (p : intSubring p E) ∣ x := by
  rw [← pow_one (p : intSubring p E), ← norm_le_zpow_iff_dvd_intSubring]
  by_cases h : ((x : E) : ℂ_[p]) = 0
  · rw [h, norm_zero]
    positivity
  obtain ⟨m, hm⟩ := hE _ (x : E).2 h
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hl : ‖((x : E) : ℂ_[p])‖ < 1 := by
    refine lt_of_le_of_ne (mem_intSubring_iff.mp x.2) fun he ↦ ?_
    have : IsUnit (intSubringToPadicComplexInt p E x) := (isUnit_intSubring_iff.mpr he).map _
    exact ((residue_ne_zero_iff_isUnit _).mpr this) hx
  rw [hm] at hl ⊢
  have : m < 0 := (zpow_lt_one_iff_right₀ hp).mp hl
  exact zpow_le_zpow_right₀ hp.le (by omega)

/-- For a closed unramified subfield the ring of integers is complete at the maximal ideal. -/
theorem isAdicComplete_maximalIdeal_intSubring
    (hE : ∀ x ∈ E, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ) ^ m)
    (hcl : IsClosed (E : Set ℂ_[p])) :
    IsAdicComplete (maximalIdeal (intSubring p E)) (intSubring p E) := by
  have he : maximalIdeal (intSubring p E) = Ideal.span {(p : intSubring p E)} := by
    apply le_antisymm
    · intro x hx
      rw [Ideal.mem_span_singleton]
      apply dvd_intSubring_of_residue_zero p E hE
      have := isLocalHom_intSubringToPadicComplexInt p E
      rw [residue_eq_zero_iff]
      exact fun h ↦ hx (IsLocalHom.map_nonunit x h)
    · rw [Ideal.span_singleton_le_iff_mem]
      intro hu
      have h := isUnit_intSubring_iff.mp hu
      have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
      push_cast at h
      rw [norm_natCast_p] at h
      exact (inv_lt_one_of_one_lt₀ hp).ne h
  rw [he]
  simpa only [zero_add, pow_one] using isAdicComplete_intSubring p E hcl 0

end SectionConjecture.LocalCover

namespace SectionConjecture.LocalCover

open CpExt

private theorem isAdicComplete_of_pow {R : Type*} [CommRing R] (I : Ideal R) {e : ℕ}
    (he : 0 < e) (hcomplete : IsAdicComplete (I ^ e) R) : IsAdicComplete I R := by
  let : WithIdeal R := ⟨I⟩
  have hI : IsAdic I := rfl
  exact hI.isAdicComplete_iff.mpr ((is_ideal_adic_pow hI he).isAdicComplete_iff.mp hcomplete)

/-- A finite extension of the discretely valued base inside `ℂ_p` has a uniformizer
whose ramification-index power has norm `p⁻¹`. Its integers are complete for the
adic topology at that uniformizer. -/
theorem exists_uniformizer_intSubring (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]]
    [IsScalarTower ℚ_[p] k ℂ_[p]]
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (L : IntermediateField k ℂ_[p]) (hL : FiniteDimensional k L) :
    ∃ (π : intSubring p L) (e : ℕ),
      0 < e ∧ IsLocalRing.maximalIdeal (intSubring p L) = Ideal.span {π} ∧
        ‖((π : L) : ℂ_[p])‖ ^ e = (p : ℝ)⁻¹ ∧ IsAdicComplete (Ideal.span {π}) (intSubring p L) := by
  let A := intSubring p L
  have : IsDiscreteValuationRing A := isDiscreteValuationRing_intSubring hk L
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hp0 : (p : A) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨e, hassoc⟩ := IsDiscreteValuationRing.associated_pow_irreducible hp0 hπ
  let I : Ideal A := Ideal.span {π}
  have hspan : I ^ e = Ideal.span {(p : A)} := by
    dsimp only [I]
    rw [Ideal.span_singleton_pow]
    exact Ideal.span_singleton_eq_span_singleton.mpr hassoc.symm
  obtain ⟨u, hu⟩ := hassoc.symm
  let ι : A →+* ℂ_[p] := (L.val : L →+* ℂ_[p]).comp (intSubring p L).subtype
  have hunit : ‖ι (u : A)‖ = 1 := isUnit_intSubring_iff.mp u.isUnit
  have hnorm : ‖((π : L) : ℂ_[p])‖ ^ e = (p : ℝ)⁻¹ := by
    have h := congrArg (fun x : A ↦ ‖ι x‖) hu
    change ‖ι (π ^ e * (u : A))‖ = ‖ι (p : A)‖ at h
    rw [map_mul, map_pow, norm_mul, norm_pow, hunit, mul_one, map_natCast, norm_natCast_p] at h
    exact h
  have he : 0 < e := by
    by_contra! h
    have hz : e = 0 := Nat.eq_zero_of_le_zero h
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [hz, pow_zero] at hnorm
    exact (inv_lt_one_of_one_lt₀ hp).ne hnorm.symm
  refine ⟨π, e, he, hπ.maximalIdeal_eq, hnorm, ?_⟩
  have hcomplete : IsAdicComplete (I ^ e) A := by
    rw [hspan]
    simpa only [zero_add, pow_one] using
      isAdicComplete_intSubring p L (isClosed_of_finiteDimensional p L hL) 0
  exact isAdicComplete_of_pow I he hcomplete

end SectionConjecture.LocalCover
