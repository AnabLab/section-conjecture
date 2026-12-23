import SectionConjecture.Standard.LogTrace
import SectionConjecture.Standard.TateTrace
import SectionConjecture.Standard.TateRestriction
import SectionConjecture.Standard.TraceWeights
import SectionConjecture.Standard.TriTrace
import SectionConjecture.Standard.EigenvalueBound

/-!
# Detecting the trace by Frobenius logarithms

For any finite family of integral endomorphisms commuting with the representation,
take one more Frobenius element than the number of endomorphisms. Use the same
enumeration of its eigenvalues for every member of the family. The coefficients in
the trace formula are algebraic. Shifting the logarithms gives the trace row in
the span of the logarithmic trace rows.
-/

namespace SectionConjecture.Standard

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodRelations.EffectivePlaces PadicLogarithms
open CompactRoots Filter TauCeti LogBound.FixedField
open LinearMap (trace)
open scoped TensorProduct

attribute [local instance 2000] Valued.completable

variable {p : ℕ} [Fact p.Prime]

private theorem isRoot_of_enumeration {k V ι : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module ℚ_[p] V] [Module.Finite ℚ_[p] V] [Algebra ℚ_[p] k]
    [Fintype ι] {X : Module.End ℚ_[p] V} {l : ι → k}
    (hl : (X.charpoly.map (algebraMap ℚ_[p] k)).roots =
      (Finset.univ : Finset ι).val.map l) (i : ι) :
    (X.charpoly.map (algebraMap ℚ_[p] k)).IsRoot (l i) := by
  apply Polynomial.isRoot_of_mem_roots
  rw [hl]
  exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩

private theorem mem_log_rows {ι J d : Type} [Fintype ι] [Fintype J] [Fintype d]
    {q : ι → ℕ} (hq : Function.Injective q) (hqprime : ∀ i, (q i).Prime) (hqp : ∀ i, q i ≠ p)
    {a : ι → J → ℂ_[p]} (ha : ∀ i j, Weighs (q i) (-1) (a i j))
    (hd : Fintype.card d < Fintype.card ι)
    (w : ι → d → J → ℂ_[p]) (hw : ∀ i t j, IsAlgebraic ℚ (w i t j))
    (c : d → ℂ_[p]) (hc : ∀ i t, c t = ∑ j, w i t j) :
    c ∈ Submodule.span ℂ_[p] (Set.range fun i t =>
      ∑ j, w i t j * PadicComplex.log (a i j)) := by
  let v : ι → J → d → cpAlg p := fun i j t =>
    ⟨_, mem_algebraicClosure_iff.mpr (hw i t j)⟩
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hd)
  let c' : d → cpAlg p := fun t => ∑ j, v i₀ j t
  have he (t) : algebraMap (cpAlg p) ℂ_[p] (c' t) = c t := by
    dsimp only [c']
    rw [map_sum, hc i₀]
    rfl
  have hv (i t) : ∑ j, v i j t = c' t := by
    apply (algebraMap (cpAlg p) ℂ_[p]).injective
    rw [map_sum, he, hc i]
    rfl
  rw [← show (fun t => algebraMap (cpAlg p) ℂ_[p] (c' t)) = c from funext he]
  exact mem_span_of_weighs p hq hqprime hqp (f := fun _ => -1) (by simp) ha hd v c' hv

private theorem trace_sum_eq_zero {d : Type} [Fintype d] {V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    (Y : d → Module.End ℚ_[p] V) (b : d → ℚ_[p])
    {ι : Type} (L : ι → Module.End ℚ_[p] V)
    (hspan : (fun t => algebraMap ℚ_[p] ℂ_[p] (trace ℚ_[p] V (Y t))) ∈
      Submodule.span ℂ_[p] (Set.range fun i t =>
        algebraMap ℚ_[p] ℂ_[p] (trace ℚ_[p] V (Y t * L i))))
    (h : ∀ i, trace ℚ_[p] V ((∑ t, b t • Y t) * L i) = 0) :
    trace ℚ_[p] V (∑ t, b t • Y t) = 0 := by
  let f := algebraMap ℚ_[p] ℂ_[p]
  let ψ : (d → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] :=
    ∑ t, f (b t) • LinearMap.proj t
  have hψ (x : d → ℚ_[p]) : ψ (fun t => f (x t)) = f (∑ t, b t * x t) := by
    simp [ψ, LinearMap.sum_apply]
  have hle : Submodule.span ℂ_[p] (Set.range fun i t =>
      f (trace ℚ_[p] V (Y t * L i))) ≤ LinearMap.ker ψ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hψ]
    simpa only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul, map_zero]
      using congrArg f (h i)
  have hy := LinearMap.mem_ker.mp (hle hspan)
  rw [hψ, map_eq_zero_iff f f.injective] at hy
  simpa only [map_sum, map_smul, smul_eq_mul] using hy

set_option maxHeartbeats 400000 in
/-- Each row of Frobenius logarithms is evaluated against the same finite
family of commuting integral endomorphisms. -/
theorem mem_span_trace_logs {ι d T : Type} [Fintype ι] [Fintype d] [AddCommGroup T]
    [Module ℤ_[p] T] [Module.Free ℤ_[p] T] [Module.Finite ℤ_[p] T]
    {q : ι → ℕ} (hq : Function.Injective q) (hqprime : ∀ i, (q i).Prime) (hqp : ∀ i, q i ≠ p)
    (hd : Fintype.card d < Fintype.card ι)
    (X L : ι → Module.End ℤ_[p] T)
    (hX : ∀ i, Cong (p^2) 1 (X i))
    (hL : ∀ i k, Cong (p^(2*k+1)) (1 + p^k • L i) (X i ^ (p^k)))
    (Y : d → Module.End ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] T))
    (hY : ∀ t, IsIntegral ℤ (Y t))
    (hXY : ∀ i t, Commute ((X i).baseChange ℚ_[p]) (Y t))
    (hP : ∀ i, PurePoly (q i) (-1) ((X i).baseChange ℚ_[p]).charpoly) :
    (fun t => algebraMap ℚ_[p] ℂ_[p] (trace ℚ_[p] _ (Y t))) ∈
      Submodule.span ℂ_[p] (Set.range fun i t =>
        algebraMap ℚ_[p] ℂ_[p] (trace ℚ_[p] _ (Y t * (L i).baseChange ℚ_[p]))) := by
  let a := algebraMap ℚ_[p] ℂ_[p]
  choose l hl using fun i => exists_eigenvalue_enumeration_baseChange (k := ℂ_[p])
    ((X i).baseChange ℚ_[p])
  have hr (i j) := isRoot_of_enumeration (hl i) j
  have hw (i j) : Weighs (q i) (-1) (l i j) := ((hP i).map a).weighs (hr i j)
  have hc (i j) : ‖l i j - 1‖ < 1 := norm_sub_one_lt_of_cong (hX i) (hr i j)
  choose μ hμ ht hpw using fun i t =>
    exists_eigenvalues_trace_mul_pow_baseChange (hXY i t) (l i) (hl i)
  have halg (i t j) : IsAlgebraic ℚ (μ i t j) :=
    isAlgebraic_of_isRoot_charpoly_map (Y t) (hY t) (isRoot_of_enumeration (hμ i t) j)
  have he : (fun i t => a (trace ℚ_[p] _ (Y t * (L i).baseChange ℚ_[p]))) =
      fun i t => ∑ j, μ i t j * PadicComplex.log (l i j) :=
    funext fun i => funext fun t =>
      trace_mul_log_eq_sum (hL i) (Y t) (l i) (μ i t) (hc i) (ht i t) (hpw i t)
  rw [← show a = algebraMap ℚ_[p] ℂ_[p] from rfl, he]
  exact mem_log_rows hq hqprime hqp hw hd μ halg _ ht

private theorem finite_distinct_primes {G : Type*} (P : Nat.Primes → G → Prop)
    (h : ∃ᶠ q : Nat.Primes in cofinite, ∃ g, P q g) (p n : ℕ) :
    ∃ (q : Fin n → Nat.Primes) (g : Fin n → G), Function.Injective q ∧
      (∀ i, (q i).val ≠ p) ∧ ∀ i, P (q i) (g i) := by
  have hi : ∃ᶠ q : Nat.Primes in cofinite, (∃ g, P q g) ∧ q.val ≠ p :=
    h.and_eventually (by
      filter_upwards [OAI.NumberTheory.Transcendence.primes_tendsto.eventually
        (eventually_gt_atTop p)] with q hq using hq.ne')
  let s := {q : Nat.Primes | (∃ g, P q g) ∧ q.val ≠ p}
  have : Infinite s := (frequently_cofinite_iff_infinite.mp hi).to_subtype
  let e : Fin n ↪ s := Fin.valEmbedding.trans (Infinite.natEmbedding s)
  choose g hg using fun i => (e i).property.1
  exact ⟨fun i => (e i).val, g, Subtype.val_injective.comp e.injective,
    fun i => (e i).property.2, hg⟩

set_option maxHeartbeats 400000 in
/-- Frobenius purity inside the open subgroup, together with the Faltings
theorems, gives the scalar in the Lie algebra of the Tate representation. -/
theorem one_mem_tateLogSpan_of_pure {F : Type} [Field F] [NumberField F]
    (A : SAV.AbVar F) (ℓ : ℕ) [Fact ℓ.Prime]
    (hpure : ∃ᶠ q : Nat.Primes in cofinite, ∃ γ : smallTateSubgroup A ℓ,
      TatePure A ℓ (AlgebraicClosure F) q γ.val) :
    1 ∈ tateLogSpan A ℓ := by
  let T := TateModule ℓ (A.Point (AlgebraicClosure F))
  let H := smallTateSubgroup A ℓ
  let φ := Module.End.baseChangeHom ℤ_[ℓ] ℚ_[ℓ] T
  obtain ⟨d,hd⟩ := AV.tate_card A (AlgebraicClosure F) ℓ
  have : Module.Free ℤ_[ℓ] T := TateModule.free_of_natCard hd
  have : Module.Finite ℤ_[ℓ] T := TateModule.finite_of_natCard hd
  apply one_mem_tateLogSpan_of_trace A ℓ
  dsimp only
  intro f hf hlog
  obtain ⟨n,b,y,hy⟩ := Submodule.mem_span_set'.mp
    (mem_span_integral_commutant_openGaloisTate A ℓ H f hf)
  let Y (t : Fin n) := (y t).val
  obtain ⟨q,g,hq,hqℓ,hP⟩ := finite_distinct_primes
    (fun q (γ : H) => TatePure A ℓ (AlgebraicClosure F) q.val γ.val) hpure ℓ (n+1)
  let X (i : Fin (n+1)) := integralTateRep A ℓ (g i).val
  have hX (i) : Cong (ℓ^2) 1 (X i) := (g i).property
  choose L hL using fun i => (existsUnique_log_limit (hX i)).exists
  have hXY (i t) : Commute ((X i).baseChange ℚ_[ℓ]) (Y t) := (y t).property.2 (g i)
  have htr := mem_span_trace_logs (q := fun i => (q i).val) (Subtype.val_injective.comp hq)
    (fun i => (q i).property) hqℓ (by simp : Fintype.card (Fin n) < Fintype.card (Fin (n+1)))
    X L hX hL Y (fun t => (y t).property.1) hXY (fun i => hP i)
  rw [← hy]
  refine trace_sum_eq_zero Y b (fun i => φ (L i)) htr (fun i => ?_)
  rw [show ∑ t, b t • Y t = f from hy]
  exact hlog (g i) (L i) (hL i)

end
end SectionConjecture.Standard
