import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.PeriodSystems.EquivariantFunctions
import OAI.NumberTheory.Transcendence.Curves.Patching

/-!
# Removing denominators from a continuous fraction on a smooth hall

Let `H` be a hall: a smooth, geometrically integral affine variety over a number field, with the
universal covering `H.Mark` of its complex points. If a continuous function `f` on `H.Mark`
satisfies `a = f * b` everywhere for regular functions `a` and `b ≠ 0`, then `f` is itself a
regular function (`regular_fraction`). This is C2.8 of the plan on issue #2721.

The local rings of `H.A` are regular, hence factorial, so near a given point the fraction can be
written in lowest terms `a' / b'` (`RegularFraction.exists_reduced`). The identity `a' = f * b'`
holds everywhere by continuity, since `b ≠ 0` on a dense set (`RegularFraction.eq_of_cross`).
An irreducible factor of `b'` in the local ring would define a prime ideal of `H.A` on whose zeros
`a'` vanishes, so by the Nullstellensatz it would divide `a'` as well. Thus `b'` is a unit at the
point (`RegularFraction.exists_denominator`), and the denominators of `f` generate the unit ideal.
The local algebra follows `OAI.NumberTheory.Transcendence.PeriodSystems.EquivariantFunctions`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Regular

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

namespace RegularFraction

attribute [local instance] RingHom.ker_isPrime IsRegularRing.isRegularLocalRing_localization
  IsRegularLocalRing.uniqueFactorizationMonoid

/-- A nonzero regular function is nonzero on a dense set of markings. -/
theorem dense_eval_ne_zero (H : Hall) {b : H.A} (hb : b ≠ 0) :
    Dense {s : H.Mark | H.eval s b ≠ 0} :=
  (Sol.dense_nonvanishing (algebraMap H.E ℂ) hb).preimage H.covering.isLocalHomeomorph.isOpenMap

/-- A fraction identity for a continuous function passes to every other representative of the
fraction, also at the zeros of the first denominator. -/
theorem eq_of_cross (H : Hall) {f : H.Mark → ℂ} (hf : Continuous f) {a b a' b' : H.A}
    (hb : b ≠ 0) (he : ∀ s, H.eval s a = f s * H.eval s b) (h : a' * b = a * b') (s : H.Mark) :
    H.eval s a' = f s * H.eval s b' := by
  have hc (c : H.A) : Continuous fun s => H.eval s c :=
    (Sol.continuous_apply c).comp H.loc.continuous
  refine congrFun (Continuous.ext_on (dense_eval_ne_zero H hb) (hc a') (hf.mul (hc b')) ?_) s
  intro t ht
  refine mul_right_cancel₀ (show H.eval t b ≠ 0 from ht) ?_
  change H.eval t a' * H.eval t b = f t * H.eval t b' * H.eval t b
  rw [← map_mul, h, map_mul, he t]
  ring

/-- In a domain whose localization at the prime `p` is factorial, every fraction has a
representative that is in lowest terms in that localization. -/
theorem exists_reduced {A : Type*} [CommRing A] [IsDomain A] (p : Ideal A) [p.IsPrime]
    [UniqueFactorizationMonoid (Localization.AtPrime p)] (a : A) {b : A} (hb : b ≠ 0) :
    ∃ a' b' : A, a' * b = a * b' ∧ b' ≠ 0 ∧
      IsRelPrime (algebraMap A (Localization.AtPrime p) a')
        (algebraMap A (Localization.AtPrime p) b') := by
  have inj : Function.Injective (algebraMap A (Localization.AtPrime p)) :=
    IsLocalization.injective _ p.primeCompl_le_nonZeroDivisors
  have hb' : algebraMap A (Localization.AtPrime p) b ≠ 0 := (map_ne_zero_iff _ inj).mpr hb
  obtain ⟨α, β, d, rp, eα, eβ⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors' (algebraMap A (Localization.AtPrime p) a)
      _ hb'
  obtain ⟨x, y, t, hx, hy⟩ := IsLocalization.surj₂ p.primeCompl (Localization.AtPrime p) α β
  have unit := IsLocalization.map_units (Localization.AtPrime p) t
  refine ⟨x, y, inj ?_, (map_ne_zero_iff _ inj).mp ?_, ?_⟩
  · rw [map_mul, map_mul, ← hx, ← hy, ← eα, ← eβ]
    ring
  · rw [← hy]
    rw [← eβ] at hb'
    exact mul_ne_zero (right_ne_zero_of_mul hb') unit.ne_zero
  · rw [← hx, ← hy, isRelPrime_mul_unit_right unit]
    exact rp

/-- Nullstellensatz for a prime ideal, tested on markings: a regular function that vanishes
wherever `q` does belongs to `q`. -/
theorem mem_of_forall_eval (H : Hall) (q : Ideal H.A) [q.IsPrime] {a : H.A}
    (h : ∀ s, (∀ r ∈ q, H.eval s r = 0) → H.eval s a = 0) : a ∈ q := by
  refine Ideal.Quotient.eq_zero_iff_mem.mp
    (Sol.eq_of_forall (k := H.E) (algebraMap H.E ℂ) fun x => ?_)
  obtain ⟨s, hs⟩ := H.surjective (x.comp (Ideal.Quotient.mkₐ H.E q))
  have e (r : H.A) : H.eval s r = x (Ideal.Quotient.mk q r) := DFunLike.congr_fun hs r
  rw [map_zero, ← e]
  exact h s fun r hr => by rw [e, Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero]

/-- A continuous fraction has, at every marking, a denominator that does not vanish there. -/
theorem exists_denominator (H : Hall) {f : H.Mark → ℂ} (hf : Continuous f) {a b : H.A}
    (hb : b ≠ 0) (he : ∀ s, H.eval s a = f s * H.eval s b) (v : H.Mark) :
    ∃ a' b' : H.A, H.eval v b' ≠ 0 ∧ ∀ s, H.eval s a' = f s * H.eval s b' := by
  have : IsRegularRing H.A := IsRegularRing.of_smooth H.E H.A
  let p := RingHom.ker (H.eval v)
  let L := algebraMap H.A (Localization.AtPrime p)
  obtain ⟨x, y, hxy, hy, rp⟩ := exists_reduced p a hb
  have e := eq_of_cross H hf hb he hxy
  refine ⟨x, y, fun h => ?_, e⟩
  have nu : ¬ IsUnit (L y) := fun hu =>
    (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p) p y).mp hu h
  have nz : L y ≠ 0 := (map_ne_zero_iff _
    (IsLocalization.injective _ p.primeCompl_le_nonZeroDivisors)).mpr hy
  obtain ⟨π, irr, dv⟩ := WfDvdMonoid.exists_irreducible_factor nu nz
  have : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  have mem (r : H.A) : r ∈ (Ideal.span {π}).comap L ↔ π ∣ L r := Ideal.mem_span_singleton
  refine irr.not_isUnit (rp ((mem x).mp (mem_of_forall_eval H _ fun s hs => ?_)) dv)
  rw [e, hs y ((mem y).mpr dv), mul_zero]

end RegularFraction

/-- A fraction continuous on the whole marking space has no poles.
There is no input concerning how a polarization transforms under field automorphisms. -/
theorem regular_fraction (H : Hall) (f : H.Mark → ℂ) (hf : Continuous f)
    (a b : H.A) (hb : b ≠ 0)
    (he : ∀ s, H.eval s a = f s * H.eval s b) :
    ∃ u : H.A, ∀ s, H.eval s u = f s := by
  let I : Ideal H.A :=
    { carrier := {d | ∃ c, ∀ s, H.eval s c = f s * H.eval s d}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro d d' ⟨c, hc⟩ ⟨c', hc'⟩
        exact ⟨c + c', fun s => by rw [map_add, map_add, hc, hc', mul_add]⟩
      smul_mem' := by
        rintro r d ⟨c, hc⟩
        exact ⟨r * c, fun s => by rw [smul_eq_mul, map_mul, map_mul, hc, mul_left_comm]⟩ }
  have hI : I = ⊤ := by
    by_contra hn
    obtain ⟨m, _, hm⟩ := Ideal.exists_le_maximal I hn
    obtain ⟨x, rfl⟩ := Sol.exists_over_maximal (algebraMap H.E ℂ) m
    obtain ⟨v, rfl⟩ := H.surjective x
    obtain ⟨c, d, hd, h⟩ := RegularFraction.exists_denominator H hf hb he v
    exact hd (hm (show d ∈ I from ⟨c, h⟩))
  obtain ⟨u, hu⟩ := (Ideal.eq_top_iff_one I).mp hI
  exact ⟨u, fun s => by rw [hu, map_one, mul_one]⟩

end SectionConjecture.LogBound.PlaneAnchor.Regular
