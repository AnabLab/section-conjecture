import Mathlib.RingTheory.Valuation.Basic
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilDivisors.Fiber
import SectionConjecture.Standard.PicardDivisibility
import SectionConjecture.Standard.ValuationCentre

/-!
# Rational functions from divisible Picard classes

For §4, `lem:stable-edge-root`, of *The p-adic section conjecture*
(6 October 2026). A section of a line bundle whose class is divisible by
`n` gives a single rational function. At each centre its value agrees
modulo `n`-th powers with the value of the local equation of the section.
-/

namespace SectionConjecture.Standard.PicardDivisibility

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence

variable {X : Scheme.{0}} [IsIntegral X]

private theorem weight_pow (M : X.Line) (x : X) (n : ℕ) :
    (M ^ n).weight x = M.weight x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, LineBundle.weight_one]
  | succ n ih => rw [pow_succ, pow_succ, LineBundle.weight_mul, ih]

private theorem value_unit {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
    (x : X) (v : Valuation X.functionField Γ)
    (hv : ∀ a, v (Scheme.toFrac x a) ≤ 1) {a : X.Os x} (ha : IsUnit a) :
    v (Scheme.toFrac x a) = 1 := by
  obtain ⟨a, rfl⟩ := ha
  refine le_antisymm (hv _) ?_
  have h := mul_le_mul_of_nonneg_left (hv (↑a⁻¹)) (zero_le : 0 ≤ v (Scheme.toFrac x a))
  rwa [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one, mul_one] at h

/-- A section of a line bundle with an `n`-divisible Picard class gives a
rational function whose values agree with its local equations modulo
`n`-th powers. At a given point the correction factor works simultaneously
for every valuation containing the local ring. -/
theorem exists_function_of_nsmul {L : X.Line} {σ : X.Raw} (hσ : L.Reg σ)
    {n : ℕ} (hL : ∃ b, n • b = X.pic L) :
    ∃ g : X.functionField, ∀ x : X, ∃ y : X.functionField, y ≠ 0 ∧
      ∀ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation X.functionField Γ),
        (∀ a, v (Scheme.toFrac x a) ≤ 1) →
          v g = v (Scheme.toFrac x (σ x)) * v y ^ n := by
  obtain ⟨b, hb⟩ := hL
  obtain ⟨M, rfl⟩ := X.pic_surjective b
  obtain ⟨u, hu⟩ := LineBundle.isomorphic_iff.mp (X.pic_eq.mp
    (show X.pic L = X.pic (M ^ n) by rw [Scheme.pic_pow, hb]))
  have ht : (M ^ n).Reg (u.val * σ) := by
    rw [← hu, LineBundle.reg_principalLine_mul]
    exact hσ
  refine ⟨X.genericValue (u.val * σ), fun x ↦ ⟨M.weight x, M.weight_ne_zero x, ?_⟩⟩
  intro Γ _ v hv
  have hunit := value_unit x v hv ((Pi.isUnit_iff.mp u.isUnit) x)
  rw [(ht x).genericValue_eq, weight_pow, Pi.mul_apply, map_mul, map_mul, map_mul,
    hunit, one_mul, map_pow]

/-- On a proper integral model over a strictly henselian ring, suppose a
line bundle has degree divisible by ℓ on each smooth component of the geometric
closed fibre and a section invertible away from the vanishing of `π`. A valuation
detecting its local equation detects a rational function whose values are ℓ-th
powers for every valuation over the base where `π` is a unit. -/
theorem exists_detected_function {R κ : Type} [CommRing R] [StrictHenselian R]
    [Field κ] [IsAlgClosed κ] (ρ : R →+* κ) [IsLocalHom ρ]
    (f : X ⟶ Spec (.of R)) [IsProper f] {X₀ : Scheme.{0}} {i : X₀ ⟶ X}
    {f₀ : X₀ ⟶ Spec (.of κ)} (h : IsPullback i f₀ f (Spec.map (CommRingCat.ofHom ρ)))
    {ι : Type} [Finite ι] {C : ι → Scheme.{0}} (c : ∀ j, C j ⟶ X₀)
    [∀ j, IsClosedImmersion (c j)] (hc : ∀ x, ∃ j, x ∈ Set.range (c j))
    (hf : ∀ j k, j ≠ k → (Set.range (c j) ∩ Set.range (c k)).Finite)
    [∀ j, Smooth (c j ≫ f₀)] [∀ j, IsProjective (c j ≫ f₀)]
    [∀ j, ConnectedSpace (C j)] (hd : ∀ j, Order.krullDim (C j) = 1)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : R))
    {L : X.Line} {σ : X.Raw} (hσ : L.Reg σ)
    (hL : ∀ j, (ℓ : ℤ) ∣ ((c j).picMap (i.picMap (X.pic L))).degree (c j ≫ f₀))
    {K : Type} [Field K] (φ : X.functionField →+* K) (r : R →+* K)
    (hr : Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk (genericPoint X) ≫ f =
      Spec.map (CommRingCat.ofHom r))
    (π : R) (hvert : ∀ z : X, π ∉ (f z).asIdeal → IsUnit (σ z))
    (U : ValuationSubring K) (x : X) (hx : ∀ a, φ (Scheme.toFrac x a) ∈ U)
    (hdet : ∀ b, U.valuation (φ (Scheme.toFrac x (σ x))) ≠ U.valuation (φ b) ^ ℓ) :
    ∃ g : X.functionField,
      (∀ V : ValuationSubring K, (∀ a, r a ∈ V) → r π ∉ V.nonunits →
        ∃ b, V.valuation (φ g) = V.valuation (φ b) ^ ℓ) ∧
      ∀ b, U.valuation (φ g) ≠ U.valuation (φ b) ^ ℓ := by
  have : IsProper f₀ := MorphismProperty.of_isPullback h ‹IsProper f›
  have hℓ' : (ℓ : κ) ≠ 0 := by simpa using (hℓ.map ρ).ne_zero
  have hroot := exists_nsmul_of_closedFiber ρ f h hℓ (X.pic L)
    (exists_nsmul_of_dvd_component_degrees f₀ c hc hf hd hℓ' _ hL)
  obtain ⟨g, hg⟩ := exists_function_of_nsmul hσ hroot
  refine ⟨g, ?_, ?_⟩
  · intro V hV hπ
    obtain ⟨z, hz, hz'⟩ := exists_centre f φ r hr V hV
    have hu := hvert z (fun ha ↦ hπ ((hz' π).mp ha))
    let w := V.valuation.comap φ
    have hw : ∀ a, w (Scheme.toFrac z a) ≤ 1 := fun a ↦
      (V.valuation_le_one_iff _).mpr (hz a)
    obtain ⟨b, -, hb⟩ := hg z
    refine ⟨b, show w g = w b ^ ℓ from ?_⟩
    rw [hb w hw, value_unit z w hw hu, one_mul]
  · obtain ⟨y, hy, he⟩ := hg x
    let v := U.valuation.comap φ
    have hv : ∀ a, v (Scheme.toFrac x a) ≤ 1 := fun a ↦
      (U.valuation_le_one_iff _).mpr (hx a)
    intro b hb
    apply hdet (b / y)
    change v g = v b ^ ℓ at hb
    change v (Scheme.toFrac x (σ x)) = v (b / y) ^ ℓ
    rw [map_div₀, div_pow, ← hb, he v hv, mul_div_cancel_right₀ _
      (pow_ne_zero _ ((Valuation.ne_zero_iff v).mpr hy))]

end SectionConjecture.Standard.PicardDivisibility
