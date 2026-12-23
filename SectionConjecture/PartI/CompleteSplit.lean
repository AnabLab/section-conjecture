import Mathlib.Analysis.AbsoluteValue.Equivalence
import OAI.NumberTheory.ShaAV.Place.Extension
import OAI.NumberTheory.StrongArtin.Arithmetic.ClassicalPlaces
import OAI.NumberTheory.Transcendence.Arith.Local.Basic
import SectionConjecture.Curves.Pi1

/-!
# The local field at a split embedding

Identify the completion of the common field of definition with the
p-adic numbers at the place induced by a split embedding in draft §8.
-/

namespace SectionConjecture.PartI

open Filter IsDedekindDomain Topology
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar)
open scoped _root_.NumberField

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

private noncomputable def normOfEmbedding {L E : Type} [Field L] [NormedField E]
    (f : L →+* E) : AbsoluteValue L ℝ where
  toFun x := ‖f x‖
  map_mul' x y := by rw [map_mul, norm_mul]
  nonneg' _ := norm_nonneg _
  eq_zero' x := by rw [norm_eq_zero, map_eq_zero_iff f f.injective]
  add_le' x y := by simpa only [map_add] using norm_add_le (f x) (f y)

private theorem normOfEmbedding_completion_nontrivial {L : Type} [Field L] [NumberField L]
    (v : SAV.Place L) : (normOfEmbedding (algebraMap L v.Completion)).IsNontrivial := by
  cases v with
  | infinite w =>
    refine ⟨2, by norm_num, ?_⟩
    change ‖algebraMap L (SAV.Place.infinite w).Completion (2 : L)‖ ≠ 1
    rw [SAV.Place.norm_map_infinite, show w (2 : L) = (2 : ℝ) from w.map_natCast 2]
    norm_num
  | finite w =>
    let q := w.asIdeal.absNorm
    have hq : q ≠ 0 := (zero_lt_one.trans (_root_.NumberField.HeightOneSpectrum.one_lt_absNorm w)).ne'
    refine ⟨(q : L), Nat.cast_ne_zero.mpr hq, ne_of_lt ?_⟩
    change ‖NumberField.FinitePlace.embedding w (q : L)‖ < 1
    simpa only [map_natCast] using
      (NumberField.FinitePlace.norm_lt_one_iff_mem L w (q : 𝓞 L)).mpr w.asIdeal.absNorm_mem

/-- An embedding of a number field in `ℚₚ` identifies the completion at the induced finite
place with `ℚₚ`. This realizes the local degree-one field at a split prime in draft §8. -/
theorem exists_completion_equiv_of_padicEmbedding {L : Type} [Field L] [NumberField L]
    (p : ℕ) [Fact p.Prime] (f : L →+* ℚ_[p]) :
    ∃ (w : HeightOneSpectrum (𝓞 L)) (χ : (SAV.Place.finite w).Completion ≃+* ℚ_[p]),
      (∀ a : L, χ (algebraMap L (SAV.Place.finite w).Completion a) = f a) ∧
        ‖(p : (SAV.Place.finite w).Completion)‖ < 1 := by
  let i := algebraMap ℚ_[p] (PadicComplex p)
  obtain ⟨v, g, hg, he⟩ := SAV.exists_place_cp (i.comp f)
  have heq (x : L) : ‖g (algebraMap L v.Completion x)‖ = ‖f x‖ := by
    rw [he, RingHom.comp_apply, norm_algebraMap']
  have himp (x : L) (hx : ‖algebraMap L v.Completion x‖ < 1) : ‖f x‖ < 1 := by
    have h := (hg.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx)
    have h' : Tendsto (fun n : ℕ ↦ g (algebraMap L v.Completion x) ^ n) atTop (𝓝 0) := by
      simpa only [Function.comp_def, map_pow, map_zero] using h
    rw [← heq]
    exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp h'
  have hab : (normOfEmbedding (algebraMap L v.Completion)).IsEquiv (normOfEmbedding f) :=
    AbsoluteValue.isEquiv_of_lt_one_imp (normOfEmbedding_completion_nontrivial v) himp
  have hnorm (x : L) : ‖algebraMap L v.Completion x‖ < 1 ↔ ‖f x‖ < 1 :=
    hab.lt_one_iff
  have hp : ‖(p : v.Completion)‖ < 1 := by
    simpa only [map_natCast] using (hnorm (p : L)).mpr
      (by simpa only [map_natCast] using (Padic.norm_p_lt_one (p := p)))
  have hdf : DenseRange f := by
    apply (Padic.denseRange_ratCast p).mono
    rintro _ ⟨a, rfl⟩
    exact ⟨(a : L), by simp⟩
  cases v with
  | infinite w =>
    rw [← map_natCast (algebraMap L (SAV.Place.infinite w).Completion),
      SAV.Place.norm_map_infinite, w.map_natCast] at hp
    exact False.elim ((show (1 : ℝ) < p from by exact_mod_cast (Fact.out : p.Prime).one_lt).not_gt hp)
  | finite w =>
    obtain ⟨χ, _, _, hχ⟩ := OAI.NumberTheory.StrongArtin.equiv_extend_field
      (algebraMap L (SAV.Place.finite w).Completion) f (SAV.Place.denseRange_completionMap _) hdf hnorm
    exact ⟨w, χ, hχ, hp⟩

/-- A split embedding into the local algebraic closure induces a finite completion
identified with the local prime field, compatibly with the original embedding of the number
field. Draft Criterion 6.1 and §8 (`sec:joint`). -/
theorem exists_completion_equiv_of_split_embedding (L : Type) [Field L] [NumberField L]
    (p : Nat.Primes) (j : Kbar L L →+* Qpbar p)
    (hj : ∀ a : L, ∃ t : ℚ_[p.val], j (algebraMap L (Kbar L L) a) =
      algebraMap ℚ_[p.val] (Qpbar p) t) :
    ∃ (w : HeightOneSpectrum (𝓞 L)) (χ : (SAV.Place.finite w).Completion ≃+* ℚ_[p.val]),
      (∀ a : L, j (algebraMap L (Kbar L L) a) =
        algebraMap ℚ_[p.val] (Qpbar p) (χ (algebraMap L (SAV.Place.finite w).Completion a))) ∧
      ‖(p.val : (SAV.Place.finite w).Completion)‖ < 1 := by
  let jL := (j.comp (algebraMap L (Kbar L L))).toRatAlgHom
  let i := IsScalarTower.toAlgHom ℚ ℚ_[p.val] (Qpbar p)
  obtain ⟨f, hf⟩ := jL.factor_range i (fun a ↦ by
    obtain ⟨t, ht⟩ := hj a
    exact ⟨t, ht.symm⟩)
  obtain ⟨w, χ, hχ, hp⟩ := exists_completion_equiv_of_padicEmbedding p.val f.toRingHom
  refine ⟨w, χ, fun a ↦ ?_, hp⟩
  rw [hχ]
  exact (hf a).symm

end SectionConjecture.PartI
