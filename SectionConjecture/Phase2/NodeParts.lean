import SectionConjecture.Phase2.AnnularUnit
import SectionConjecture.Phase2.CollarSplit
import SectionConjecture.Phase2.NodeDensity

/-!
# From annular factors to an algebraic sequence on a collar

Apply the unit root argument on each piece of the inverse annulus. Then
approximate the resulting analytic root on the whole inverse annulus by
functions regular over the punctured line.
-/

namespace SectionConjecture.Phase2

/-- On each of finitely many disjoint pieces of the closed collar, the
coordinate is a constant times a Laurent monomial times a principal unit.
The edge cover supplies a root of the annular parameter. These are the data
of `lem:annular-unit` and `lem:stable-edge-root` in §4 of *The p-adic
section conjecture*. The norm bound on the inverse of `ℓ` is the input
from `ℓ ≠ p`. -/
def HasAnnularFactors {A : Type} [CommRing A] (ℓ : ℕ) (x : A) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (B : ι → Type) (_ : ∀ i, NormedCommRing (B i))
    (_ : ∀ i, NormOneClass (B i)) (_ : ∀ i, IsUltrametricDist (B i))
    (_ : ∀ i, CompleteSpace (B i)) (e : A ≃+* (∀ i, B i)),
    ∀ i, ∃ (d c u : B i) (S : (B i)ˣ) (m : ℤ),
      (ℓ : B i) * d = 1 ∧ ‖d‖ ≤ 1 ∧ ‖u - 1‖ < 1 ∧
        (∃ a : B i, a ^ ℓ = c) ∧ (∃ T : (B i)ˣ, T ^ ℓ = S) ∧
          e x i = c * ((S ^ m : (B i)ˣ) : B i) * u

/-- Extract the root on each annular piece and glue on the disjoint union. -/
theorem HasAnnularFactors.exists_root {A : Type} [CommRing A] {ℓ : ℕ} {x : A}
    (h : HasAnnularFactors ℓ x) (hℓ : 0 < ℓ) : ∃ z : A, z ^ ℓ = x := by
  obtain ⟨ι, _, B, _, _, _, _, e, he⟩ := h
  have hr (i : ι) : ∃ z : B i, z ^ ℓ = e x i := by
    obtain ⟨d, c, u, S, m, hd, hn, hu, hc, hS, hfac⟩ := he i
    rw [hfac]
    exact exists_pow_eq_annular_factorization ℓ hℓ hd hn hu S m hc hS
  choose z hz using hr
  refine ⟨e.symm z, e.injective ?_⟩
  rw [map_pow, e.apply_symm_apply]
  exact funext hz

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- The restriction map to the closed annulus is obtained by base change.
Here `S` represents the Laurent polynomials and `B` the annulus algebra.
Only density of the tensor product in the analytic algebra is needed. -/
def IsDenseBaseChange (D : IntermediateField K₀ (Ω F)) (t : K₀) {A : Type}
    [NormedCommRing A] (f : collarRing D t →+* A) : Prop :=
  let S := Algebra.adjoin (Kbar k F) {(t : Ω F), (t : Ω F)⁻¹}
  ∃ (B : Type) (_ : CommRing B) (_ : TopologicalSpace B)
    (_ : Algebra S (collarRing D t)) (_ : Algebra S B) (_ : Algebra S A) (_ : Algebra B A)
    (_ : IsScalarTower S B A) (g : collarRing D t →ₐ[S] A),
    (∀ a : S, (algebraMap S (collarRing D t) a : Ω F) = a) ∧
      g.toRingHom = f ∧ DenseRange (algebraMap S B) ∧ Continuous (algebraMap B A) ∧
        DenseRange (AlgHom.liftEquiv S B (collarRing D t) A g)

/-- The regular functions are dense in the algebra of the inverse annulus. -/
theorem IsDenseBaseChange.denseRange {D : IntermediateField K₀ (Ω F)} {t : K₀}
    {A : Type} [NormedCommRing A] {f : collarRing D t →+* A}
    (h : IsDenseBaseChange D t f) : DenseRange f := by
  obtain ⟨B, _, _, _, _, _, _, _, g, -, rfl, hs, hc, hμ⟩ := h
  exact denseRange_of_dense_tensor_lift g hs hc hμ

/-- The algebra of the inverse image of a closed annulus with endpoints
`a/r` and `b/r`, as used in §4, `lem:etale-collars`. On this region the
annular parameters admit roots. Each rank-one point of the annulus
evaluates continuously at zero. The radius in this condition may depend
on the point. -/
def HasNodeData (p ℓ : ℕ) (W : ValuationSubring (Ω F))
    (D : IntermediateField K₀ (Ω F)) (t : K₀) (r a b : ℕ) : Prop :=
  ∃ (ht : t ≠ 0) (A : Type) (_ : NormedCommRing A) (f : collarRing D t →+* A),
    IsDenseBaseChange D t f ∧ ‖(p : A)‖ < 1 ∧
    HasAnnularFactors ℓ (f (collarUnit D t ht : collarRing D t)) ∧
      ∀ V : ValuationSubring (Ω F), IsCoatom V →
        (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) →
        V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) ^ r →
        V.valuation (t : Ω F) ^ r ≤ V.valuation (p : Ω F) ^ a →
        ∃ ε : ℝ, 0 < ε ∧ ∀ x : collarRing D t, ‖f x‖ < ε → (x : Ω F) ∈ V

private theorem isUnit_prime_collarRing [CharZero k] (D : IntermediateField K₀ (Ω F))
    (t : K₀) (p : ℕ) [Fact p.Prime] : IsUnit (p : collarRing D t) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hp : (p : Ω F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hi : (p : Ω F)⁻¹ ∈ collarRing D t := by
    refine ⟨D.inv_mem (D.natCast_mem p), fun P V hV _ ↦ ?_⟩
    simpa using coe_mem_of_liesOver hV ((p : Kbar k F)⁻¹)
  exact ⟨⟨p, ⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ hp),
    Subtype.ext (inv_mul_cancel₀ hp)⟩, rfl⟩

/-- Multiply an analytic root by `t ^ j` before approximation. The new
parameter is `t ^ (ℓ * j + 1)`, so integer endpoints express the
rational annulus of `lem:etale-collars`. -/
theorem HasNodeData.hasCollarRoot [CharZero k] {p ℓ N j a b : ℕ} [Fact p.Prime]
    {W : ValuationSubring (Ω F)} {D : IntermediateField K₀ (Ω F)} {t : K₀}
    (h : HasNodeData p ℓ W D t (ℓ * j + 1) a b)
    (hℓ : 0 < ℓ) (ha : (ℓ * j + 1) * N ≤ a) (hab : a < b) :
    HasCollarRoot p W D (t ^ (ℓ * j + 1)) ℓ ((ℓ * j + 1) * N) := by
  obtain ⟨ht, A, _, f, hbase, hp, hfac, hcont⟩ := h
  obtain ⟨z, hz⟩ := hfac.exists_root hℓ
  obtain ⟨c, hc⟩ := isUnit_prime_collarRing D t p
  let s : collarRing D t := collarUnit D t ht
  refine HasCollarRoot.of_denseRange_of_continuousAt ha hab (collarRing D t).subtype
    (fun x ↦ x.property.1) ?_ f hbase.denseRange c hc (by rwa [hc, map_natCast]) ?_
    (s := s ^ (ℓ * j + 1)) ?_ (z := f s ^ j * z) ?_
  · intro P V hV hval x
    apply x.property.2 P V hV
    apply (pow_left_inj₀ zero_le zero_le (Nat.succ_ne_zero (ℓ * j))).mp
    rw [one_pow, ← map_pow]
    exact hval
  · intro V hv hV hb ht'
    exact hcont V hv hV (by rw [← map_pow V.valuation (t : Ω F)]; exact hb)
      (by rw [← map_pow V.valuation (t : Ω F)]; exact ht')
  · rw [map_pow]
    rfl
  · rw [map_pow, mul_pow, hz, ← pow_mul, mul_comm j ℓ, pow_succ]

end SectionConjecture.Phase2
