import SectionConjecture.LogBound.JointPlan.Centres.Effects
import SectionConjecture.LogBound.MarkedJets.Descent
import SectionConjecture.LogBound.PointRoots.Field
import SectionConjecture.LogBound.TorusActions.Endpoint

/-!
# One fixed marking before the analytic displacement

Keep the named endpoint roots and generator. The remaining ordinary
coordinates need only an arbitrary algebraic root. The point field can
vary independently of the fixed number field of the basis and time.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PointRoots

open OAI.NumberTheory.Transcendence Arith Groups
open PadicSchanuel Encoding EncodingParameters TorusActions JointPlan.Centres

variable {I J : Type} {N : ℕ}

private theorem root_preimage (ψ : qbar →+* ℂ) (hN : 0 < N) {x : qbar} {a : ℂ}
    (hp : a ^ N = ψ x) : ∃ z : qbar, ψ z = a := by
  letI : Algebra qbar ℂ := ψ.toAlgebra
  have h : IsAlgebraic qbar a := by
    apply IsAlgebraic.of_pow hN
    rw [hp]
    exact isAlgebraic_algebraMap (A := ℂ) x
  exact MarkedJets.belongs h

/-- Descend a specified marking at one determination of the algebraic closure.
Neither the roots nor the generator are rechosen. -/
theorem descend_endpoint (ψ : qbar →+* ℂ) (hN : 0 < N) (x : J → qbar)
    {y : J → ℂˣ} (T : Endpoint N y) (hy : ∀ j, (y j).val = ψ (x j)) :
    ∃ y₀ : J → qbarˣ, (∀ j, (y₀ j).val = x j) ∧
      ∃ T₀ : Endpoint N y₀, ψ T₀.ζ.val = T.ζ.val ∧ ∀ j, ψ (T₀.r j).val = (T.r j).val := by
  have hz : T.ζ.val ^ N = ψ 1 := by
    rw [← Units.val_pow_eq_pow_val, T.primitive.pow_eq_one, Units.val_one, map_one]
  obtain ⟨ζ, hζ⟩ := root_preimage ψ hN hz
  have hp : IsPrimitiveRoot ζ N := by
    apply IsPrimitiveRoot.of_map_of_injective (f := ψ) _ ψ.injective
    rw [hζ]
    exact IsPrimitiveRoot.coe_units_iff.mpr T.primitive
  have hr (j : J) : (T.r j).val ^ N = ψ (x j) := by
    rw [← Units.val_pow_eq_pow_val, T.power, hy]
  choose r hr' using fun j => root_preimage ψ hN (hr j)
  have hx (j : J) : x j ≠ 0 := (map_ne_zero ψ).mp ((hy j).symm.trans_ne (y j).ne_zero)
  have hn (j : J) : r j ≠ 0 := (map_ne_zero ψ).mp ((hr' j).trans_ne (T.r j).ne_zero)
  let y₀ : J → qbarˣ := fun j => Units.mk0 (x j) (hx j)
  refine ⟨y₀, fun _ => rfl, ⟨Units.mk0 ζ (hp.ne_zero hN.ne'),
    IsPrimitiveRoot.coe_units_iff.mp hp, fun j => Units.mk0 (r j) (hn j), ?_⟩, hζ, hr'⟩
  intro j
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  change r j ^ N = x j
  apply ψ.injective
  rw [map_pow, hr', hr]

/-- Extend the supplied coordinates along an embedding, including when the
selected subset is empty. -/
theorem complete_roots (x : I → qbar) (sel : J ↪ I) (hN : 0 < N)
    {y : J → qbarˣ} (T : Endpoint N y) (hy : ∀ j, (y j).val = x (sel j)) :
    ∃ Y : I → qbar, (∀ i, Y i ^ N = x i) ∧ ∀ j, Y (sel j) = (T.r j).val := by
  have aux (i : I) : ∃ r : qbar, r ^ N = x i ∧ ∀ j, sel j = i → r = (T.r j).val := by
    by_cases h : i ∈ Set.range sel
    · obtain ⟨j, rfl⟩ := h
      refine ⟨(T.r j).val, ?_, fun j' hj => ?_⟩
      · rw [← Units.val_pow_eq_pow_val, T.power, hy]
      · rw [sel.injective hj]
    · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (x i) hN
      exact ⟨r, hr, fun j hj => (h ⟨j, hj⟩).elim⟩
  choose Y hpow hsel using aux
  exact ⟨Y, hpow, fun j => hsel _ j rfl⟩

/-- Enlarge the moving field with the chosen common marking. In particular
the powers used in the ordinary estimate hold before, and independently of,
any subsequent normalized perturbation series or choice of mesh. -/
theorem fixed_common_marking {F : Type} [Field F] [NumberField F] (φ : F →+* qbar)
    (E : IntermediateField ℚ qbar) [FiniteDimensional ℚ E]
    {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R} (a : JetData S H)
    (χ : a.field →+* qbar) (hx : ∀ i, a.ordinary i ≠ 0)
    (sel : J ↪ a.pointVariables.α) {y : J → qbarˣ} (T : Endpoint N y)
    (hy : ∀ j, (y j).val = χ (a.ordinary (sel j))) (hN : 0 < N) {D : ℕ} (hD : 0 < D)
    (G : EncodingParameters) (β θ : F) :
    ∃ K : IntermediateField ℚ qbar, FiniteDimensional ℚ K ∧ E ≤ K ∧
      ∃ (ι : F →+* K) (U : ShutterRoots.Marking N D G (ι β) (ι θ)) (P : a.pointVariables.α → K),
        (algebraMap K qbar).comp ι = φ ∧ algebraMap K qbar U.ζ = T.ζ.val ∧
        (∀ j, algebraMap K qbar (P (sel j)) = (T.r j).val) ∧
        (∀ i, P i ≠ 0) ∧ (∀ i, algebraMap K qbar (P i ^ N) = χ (a.ordinary i)) ∧
        ∀ ψ : qbar →+* ℂ, ψ.comp χ = a.embedding →
          ∀ i, (ψ.comp (algebraMap K qbar)) (P i ^ N) = a.common i := by
  obtain ⟨Y, hpow, hsel⟩ := complete_roots (χ ∘ a.ordinary) sel hN T hy
  obtain ⟨L, hL, he, _, Z, _, hZ⟩ := ShutterRoots.cover φ E Y
  have hζ : IsPrimitiveRoot T.ζ.val N := IsPrimitiveRoot.coe_units_iff.mpr T.primitive
  obtain ⟨K, hK, hl, ι, U, hi, hu⟩ := ShutterRoots.exists_marking φ L hζ hN hD G β θ
  let P : a.pointVariables.α → K := fun i => ⟨Z i, hl (Z i).property⟩
  have hp (i) : algebraMap K qbar (P i) = Y i := hZ i
  have power (i) : algebraMap K qbar (P i ^ N) = χ (a.ordinary i) := by
    rw [map_pow, hp]
    exact hpow i
  have hn (i) : P i ≠ 0 := by
    intro hz
    apply (map_ne_zero χ).mpr (hx i)
    rw [← power, hz, zero_pow hN.ne', map_zero]
  refine ⟨K, hK, he.trans hl, ι, U, P, hi, hu, fun j => (hp _).trans (hsel j),
    hn, power, ?_⟩
  intro ψ hψ i
  rw [RingHom.comp_apply, power]
  exact DFunLike.congr_fun hψ (a.ordinary i)

end SectionConjecture.LogBound.PointRoots
