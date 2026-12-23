import SectionConjecture.PartI.LogTestPlaces
import SectionConjecture.PartI.MarkedGraphs

/-!
# Integral embeddings of local closures

The local coefficient comparisons in the residue graphs of draft
Lemma 8.2 preserve integers. At a split embedding the comparison
can be chosen to extend the specified map on the original constants.
-/

namespace SectionConjecture.PartI

open Filter IsDedekindDomain Topology
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar integers mem_integers)
open scoped _root_.NumberField

private theorem norm_map_le_one_of_continuous {E H : Type*} [NormedField E] [ProperSpace E]
    [NormedField H] (j : E →+* H) (hj : Continuous j) {a : E} (ha : ‖a‖ ≤ 1) :
    ‖j a‖ ≤ 1 := by
  obtain ⟨r, hr⟩ := ((isCompact_closedBall (0 : E) 1).image hj).isBounded.subset_ball (0 : H)
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt r h
  have hm : a ^ n ∈ Metric.closedBall (0 : E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ha
  have hi := hr ⟨a ^ n, hm, rfl⟩
  rw [Metric.mem_ball, dist_zero_right, map_pow, norm_pow] at hi
  exact (not_lt_of_ge hn.le) hi

private theorem norm_map_lt_one_of_continuous {E H : Type*} [NormedField E] [NormedField H]
    (j : E →+* H) (hj : Continuous j) {a : E} (ha : ‖a‖ < 1) : ‖j a‖ < 1 := by
  have h := (hj.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha)
  apply tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
  simpa only [Function.comp_def, map_pow, map_zero] using h

variable {K F : Type} [Field K] [NumberField K]

/-- A continuous embedding of the completion extends to an integral local
embedding of its algebraic closure, with the original values on the completion. -/
theorem exists_integralLocalEmbedding_of_continuous {p : ℕ} [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 K)) (j : (SAV.Place.finite w).Completion →+* Qpbar p)
    (hj : Continuous j) :
    ∃ β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p,
      IsIntegralLocalEmbedding w β ∧
      ∀ a : (SAV.Place.finite w).Completion, β (algebraMap (SAV.Place.finite w).Completion _ a) = j a := by
  let V := (SAV.Place.finite w).Completion
  let : Algebra V (Qpbar p) := j.toAlgebra
  let β : AlgebraicClosure V →ₐ[V] Qpbar p := IsAlgClosed.lift
  have hβ (a : V) : β (algebraMap V (AlgebraicClosure V) a) = j a := β.commutes a
  refine ⟨β.toRingHom, fun a ha ↦ ?_, hβ⟩
  change β (algebraMap V (AlgebraicClosure V) a) ∈ integers (Qpbar p)
  rw [mem_integers]
  have ha' : ‖a‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.mpr ha
  exact (hβ (show V from a)).symm ▸ norm_map_le_one_of_continuous j hj ha'

/-- At a place above `p`, choose an integral embedding of the local algebraic closure. -/
theorem exists_integralLocalEmbedding {p : ℕ} [Fact p.Prime]
    (w : HeightOneSpectrum (𝓞 K)) (hw : ‖(p : (SAV.Place.finite w).Completion)‖ < 1) :
    ∃ β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p,
      IsIntegralLocalEmbedding w β := by
  let V := (SAV.Place.finite w).Completion
  obtain ⟨ι, hι, hfin⟩ := exists_padic_of_norm_lt_one p w hw
  let : Algebra ℚ_[p] V := ι.toAlgebra
  let : FiniteDimensional ℚ_[p] V := hfin
  let : ContinuousSMul ℚ_[p] V := continuousSMul_of_algebraMap _ _ hι
  let j : V →ₐ[ℚ_[p]] Qpbar p := IsAlgClosed.lift
  obtain ⟨β, hβ, -⟩ := exists_integralLocalEmbedding_of_continuous
    w j.toRingHom j.toLinearMap.continuous_of_finiteDimensional
  exact ⟨β, hβ⟩

/-- The place induced by a p-adic embedding admits an integral local comparison
that extends this same embedding of the number field. -/
theorem exists_integralLocalEmbedding_of_padicEmbedding {p : ℕ} [Fact p.Prime]
    (f : K →+* ℚ_[p]) :
    ∃ (w : HeightOneSpectrum (𝓞 K))
      (β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p),
      IsIntegralLocalEmbedding w β ∧ ∀ a : K,
        β (algebraMap (SAV.Place.finite w).Completion _
          (algebraMap K (SAV.Place.finite w).Completion a)) = algebraMap ℚ_[p] (Qpbar p) (f a) := by
  let i := algebraMap ℚ_[p] (PadicComplex p)
  obtain ⟨v, g, hg, hf⟩ := SAV.exists_place_cp (i.comp f)
  cases v with
  | infinite v =>
    have hp : 1 < ‖(p : (SAV.Place.infinite v).Completion)‖ := by
      rw [← map_natCast (algebraMap K (SAV.Place.infinite v).Completion),
        SAV.Place.norm_map_infinite, v.map_natCast]
      exact_mod_cast (Fact.out : p.Prime).one_lt
    have hp' : ‖((p : (SAV.Place.infinite v).Completion)⁻¹)‖ < 1 := by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hp
    have hlt := norm_map_lt_one_of_continuous g hg hp'
    rw [map_inv₀, map_natCast, norm_inv] at hlt
    have hpCp : ‖(p : PadicComplex p)‖ < 1 := by
      rw [← map_natCast i, norm_algebraMap']
      exact Padic.norm_p_lt_one
    have hp0 : 0 < ‖(p : PadicComplex p)‖ :=
      norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    exact False.elim ((not_lt_of_gt ((one_lt_inv₀ hp0).mpr hpCp)) hlt)
  | finite w =>
    let V := (SAV.Place.finite w).Completion
    have hi : Isometry i := Isometry.of_dist_eq fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_algebraMap']
    have hc : IsClosed (Set.range i) := hi.isUniformEmbedding.isClosedEmbedding.isClosed_range
    have hsub : Set.range (algebraMap K V) ⊆ g ⁻¹' Set.range i := by
      rintro _ ⟨a, rfl⟩
      exact ⟨f a, (hf a).symm⟩
    have hmap (x : V) : g x ∈ Set.range i :=
      closure_minimal hsub (hc.preimage hg) (SAV.Place.denseRange_completionMap (.finite w) x)
    obtain ⟨χ, hχ⟩ := g.toRatAlgHom.factor_range i.toRatAlgHom hmap
    have hχc : Continuous χ := hi.isEmbedding.continuous_iff.mpr (by
      rw [show i ∘ χ = g from funext hχ]
      exact hg)
    let j := (algebraMap ℚ_[p] (Qpbar p)).comp χ.toRingHom
    have hj : Continuous j := (continuous_algebraMap ℚ_[p] (Qpbar p)).comp hχc
    obtain ⟨β, hβ, he⟩ := exists_integralLocalEmbedding_of_continuous w j hj
    refine ⟨w, β, hβ, fun a ↦ ?_⟩
    rw [he]
    exact congrArg (algebraMap ℚ_[p] (Qpbar p))
      (i.injective ((hχ (algebraMap K V a)).trans (hf a)))

/-- At a split embedding of the algebraic constants, the integral comparison
can be taken to agree with the specified embedding on the number field. -/
theorem exists_integralLocalEmbedding_of_split_embedding [Field F] [Algebra K F]
    (p : Nat.Primes) [Fact p.val.Prime] (j : Kbar K F →+* Qpbar p)
    (hj : ∀ a : K, ∃ t : ℚ_[p.val], j (algebraMap K (Kbar K F) a) =
      algebraMap ℚ_[p.val] (Qpbar p) t) :
    ∃ (w : HeightOneSpectrum (𝓞 K))
      (β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p),
      IsIntegralLocalEmbedding w β ∧ ∀ a : K,
        β (algebraMap (SAV.Place.finite w).Completion _
          (algebraMap K (SAV.Place.finite w).Completion a)) =
            j (algebraMap K (Kbar K F) a) := by
  let jK := (j.comp (algebraMap K (Kbar K F))).toRatAlgHom
  let i := IsScalarTower.toAlgHom ℚ ℚ_[p.val] (Qpbar p)
  obtain ⟨f, hf⟩ := jK.factor_range i (fun a ↦ by
    obtain ⟨t, ht⟩ := hj a
    exact ⟨t, ht.symm⟩)
  obtain ⟨w, β, hβ, he⟩ := exists_integralLocalEmbedding_of_padicEmbedding f.toRingHom
  exact ⟨w, β, hβ, fun a ↦ (he a).trans (hf a)⟩

end SectionConjecture.PartI
