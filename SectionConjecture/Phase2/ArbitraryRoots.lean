import SectionConjecture.Phase2.NodeDensity
import SectionConjecture.Phase2.PrincipalUnitRoot

/-!
# Arbitrary roots on a collar of the line

§5 of *The p-adic section conjecture* (6 October 2026), Proposition
`prop:arbitrary-roots`: a cover of the line with ramification indices dividing `ℓ`,
on which the coordinate has an analytic `m`-th root over an annulus. Functions regular
over the punctured line approximate this root uniformly on each closed collar inside
the annulus.
-/

namespace SectionConjecture.Phase2

section Collar

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- The elements of `L` regular over the punctured line `t ≠ 0, ∞`: they are integral
at every horizontal valuation at which `t` is a unit. For intermediate fields over `K₀`
this is `collarRing`. -/
def puncturedRing (L : Subfield (Ω F)) (t : K₀) : Subring (Ω F) where
  carrier := {x | x ∈ L ∧ ∀ (P : Place k F) (V : ValuationSubring (Ω F)),
    LiesOver k F V P → V.valuation (t : Ω F) = 1 → x ∈ V}
  zero_mem' := ⟨L.zero_mem, fun _ V _ _ ↦ V.zero_mem⟩
  one_mem' := ⟨L.one_mem, fun _ V _ _ ↦ V.one_mem⟩
  add_mem' hx hy := ⟨L.add_mem hx.1 hy.1, fun P V h h' ↦
    V.add_mem _ _ (hx.2 P V h h') (hy.2 P V h h')⟩
  neg_mem' hx := ⟨L.neg_mem hx.1, fun P V h h' ↦ V.neg_mem _ (hx.2 P V h h')⟩
  mul_mem' hx hy := ⟨L.mul_mem hx.1 hy.1, fun P V h h' ↦
    V.mul_mem _ _ (hx.2 P V h h') (hy.2 P V h h')⟩

/-- An analytic `m`-th root of `t` on the inverse image of the closed annulus
`|p|^b ≤ |t| ≤ |p|^a` in the cover with function field `L`, as in §5,
`prop:arbitrary-roots`. As in `HasNodeData`, the algebra of the inverse image is
represented by a normed ring `A` in which the functions regular over the punctured line
are dense, and evaluation at each rank-one point of the annulus is continuous at zero. -/
def HasAnnulusRoot (p : ℕ) (W : ValuationSubring (Ω F)) (L : Subfield (Ω F)) (t : K₀)
    (m a b : ℕ) : Prop :=
  ∃ (A : Type) (_ : NormedCommRing A) (f : puncturedRing L t →+* A),
    DenseRange f ∧ ‖(p : A)‖ < 1 ∧
      (∃ (s : puncturedRing L t) (z : A), (s : Ω F) = t ∧ z ^ m = f s) ∧
      ∀ V : ValuationSubring (Ω F), IsCoatom V →
        (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) →
        V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) →
        V.valuation (t : Ω F) ≤ V.valuation (p : Ω F) ^ a →
        ∃ ε : ℝ, 0 < ε ∧ ∀ x : puncturedRing L t, ‖f x‖ < ε → (x : Ω F) ∈ V

/-- The coordinate `t` factors as an `m`-th power times a principal unit `1 + h` with
`|h| < p^{-D}` on the inverse image of the closed annulus `|p|^b ≤ |t| ≤ |p|^a` in the cover
with function field `L`. This is the factorization in the proof of §5,
`prop:arbitrary-roots`: a slope-one character `u = c' t (1 + h)` with a root from
`lem:division-roots`, and an `m`-th root of the constant `c'`. As in `HasAnnulusRoot`, the
algebra of the inverse image is represented by a Banach algebra `A` over `ℚ_[p]` in which the
functions regular over the punctured line are dense. -/
def HasAnnulusFactorization (p : ℕ) [Fact p.Prime] (W : ValuationSubring (Ω F))
    (L : Subfield (Ω F)) (t : K₀) (m D a b : ℕ) : Prop :=
  ∃ (A : Type) (_ : NormedCommRing A) (_ : NormOneClass A) (_ : NormedAlgebra ℚ_[p] A)
    (_ : CompleteSpace A) (f : puncturedRing L t →+* A),
    DenseRange f ∧
      (∃ (s : puncturedRing L t) (d h : A), (s : Ω F) = t ∧ ‖h‖ < ((p : ℝ) ^ D)⁻¹ ∧
        f s = d ^ m * (1 + h)) ∧
      ∀ V : ValuationSubring (Ω F), IsCoatom V →
        (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) →
        V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) →
        V.valuation (t : Ω F) ≤ V.valuation (p : Ω F) ^ a →
        ∃ ε : ℝ, 0 < ε ∧ ∀ x : puncturedRing L t, ‖f x‖ < ε → (x : Ω F) ∈ V

/-- The principal unit in a factorization has an `m`-th root when `D > v_p(m) + 1/(p-1)`
(§5, proof of `prop:arbitrary-roots`, the root `exp(m⁻¹ log(1 + h))`), so the coordinate has
an analytic `m`-th root. -/
theorem HasAnnulusFactorization.hasAnnulusRoot {p : ℕ} [Fact p.Prime]
    {W : ValuationSubring (Ω F)} {L : Subfield (Ω F)} {t : K₀} {m D a b : ℕ} (hm : 0 < m)
    (hD : (padicValNat p m : ℝ) + 1 / ((p : ℝ) - 1) < D)
    (h : HasAnnulusFactorization p W L t m D a b) : HasAnnulusRoot p W L t m a b := by
  obtain ⟨A, _, _, _, _, f, hf, ⟨s, d, h, hs, hh, hfs⟩, hcont⟩ := h
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpD : (0 : ℝ) < (p : ℝ) ^ D := by positivity
  have hroot : ‖h‖ * (p : ℝ) ^ ((padicValNat p m : ℝ) + 1 / ((p : ℝ) - 1)) < 1 :=
    calc ‖h‖ * (p : ℝ) ^ ((padicValNat p m : ℝ) + 1 / ((p : ℝ) - 1))
        ≤ ‖h‖ * (p : ℝ) ^ D := by
          rw [← Real.rpow_natCast]
          gcongr
          exact hp1.le
      _ < ((p : ℝ) ^ D)⁻¹ * (p : ℝ) ^ D := mul_lt_mul_of_pos_right hh hpD
      _ = 1 := inv_mul_cancel₀ hpD.ne'
  obtain ⟨z, hz⟩ := exists_pow_eq_one_add hm hroot
  refine ⟨A, inferInstance, f, hf, ?_, ⟨s, d * z, hs, by rw [mul_pow, hz, hfs]⟩, hcont⟩
  rw [← map_natCast (algebraMap ℚ_[p] A) p, norm_algebraMap', Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ hp1

private theorem isUnit_prime_puncturedRing [CharZero k] (L : Subfield (Ω F))
    (t : K₀) (p : ℕ) [Fact p.Prime] :
    IsUnit (p : puncturedRing L t) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have hp : (p : Ω F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hi : (p : Ω F)⁻¹ ∈ puncturedRing L t := by
    refine ⟨inv_mem (natCast_mem L p), fun P V hV _ ↦ ?_⟩
    simpa using coe_mem_of_liesOver hV ((p : Kbar k F)⁻¹)
  exact ⟨⟨p, ⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ hp),
    Subtype.ext (inv_mul_cancel₀ hp)⟩, rfl⟩

/-- Approximate the analytic root uniformly on the closed collar by functions regular
over the punctured line, as in `HasCollarRoot`. -/
theorem HasAnnulusRoot.exists_collarBounds [CharZero k] {p m a b : ℕ} [Fact p.Prime]
    {W : ValuationSubring (Ω F)} {L : Subfield (Ω F)} {t : K₀}
    (h : HasAnnulusRoot p W L t m a b) :
    ∃ q : ℕ → Ω F, (∀ n, q n ∈ L) ∧
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        V.valuation (t : Ω F) = 1 → ∀ n, q n ∈ V) ∧ CollarBounds p W t m a b q := by
  obtain ⟨A, _, f, hf, hpA, ⟨s, z, hs, hz⟩, hcont⟩ := h
  obtain ⟨c, hc⟩ := isUnit_prime_puncturedRing L t p
  obtain ⟨q, hq⟩ := exists_collarBounds_of_continuousAt (puncturedRing L t).subtype f hf c hc
    (by rwa [hc, map_natCast]) hcont hs hz
  exact ⟨fun n ↦ q n, fun n ↦ (q n).property.1, fun P V hV ht n ↦ (q n).property.2 P V hV ht,
    hq⟩

end Collar

section ArbitraryRoots

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
  [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- **The factorization on the auxiliary branched cover**, *The p-adic section conjecture*
(6 October 2026), §5, proof of Proposition `prop:arbitrary-roots`, for the line with
coordinate `t`, where `D > v_p(m) + 1/(p-1)` and `v(α) > 2D`. Let `Z` be the cyclic cover
`y^ℓ = T(T-1)/(T-α)` of the line, with Jacobian `J`, and `Q` a connected component of
`Z ×_{J,[m]} J`. Its ramification indices over the line divide `ℓ`. Over each node annulus of
`Z`, a slope-one character of the toric uniformization of `J` is `u = c' t (1 + h)` with
`|h| ≤ p^{-min(s, v(α)-s)}` at `s = v(t)` (`lem:annular-unit`), and `u` has an `m`-th root on
`Q` by `lem:division-roots`. So on the inverse image of a closed annulus `a ≤ v(t) ≤ b`
with `D < a` and `b + D < v(α)`, the coordinate is an `m`-th power times the principal unit
`(1 + h)⁻¹`, whose distance from `1` is below `p^{-D}`.

The functions regular over the punctured line are dense in the algebra of that inverse image,
as in the proof of `exists_line_cover_with_collar_root`: they are finite over the Laurent
polynomials, whose scalar extensions to the annulus are dense. This needs further
decomposition. -/
theorem exists_line_cover_with_annulus_factorization
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (t : K₀) (ht : (t : Ω F) ∉ Kbar k F)
    (m : ℕ) (hm : 0 < m) (D : ℕ) (hD : (padicValNat p m : ℝ) + 1 / ((p : ℝ) - 1) < D)
    (α : Kbar k F) (hα : α ≠ 0)
    (hαD : W.valuation (α : Ω F) < W.valuation (p : Ω F) ^ (2 * D)) :
    ∃ y : Ω F,
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∀ x ∈ IntermediateField.adjoin (IntermediateField.adjoin (Kbar k F) {(t : Ω F)}) {y},
          ∃ a : IntermediateField.adjoin (Kbar k F) {(t : Ω F)},
            V.valuation x ^ ℓ = V.valuation (a : Ω F)) ∧
      ∀ a b : ℕ, D < a → a < b → W.valuation (α : Ω F) < W.valuation (p : Ω F) ^ (b + D) →
        HasAnnulusFactorization p W (IntermediateField.adjoin
          (IntermediateField.adjoin (Kbar k F) {(t : Ω F)}) {y}).toSubfield t m D a b := by
  sorry

/-- **An auxiliary branched cover**, *The p-adic section conjecture* (6 October 2026),
§5, Proposition `prop:arbitrary-roots`, for the line with coordinate `t`, where
`D > v_p(m) + 1/(p-1)` and `v(α) > 2D`. Let `Z` be the cyclic cover
`y^ℓ = T(T-1)/(T-α)` of the line, with Jacobian `J`. A connected component `Q` of
`Z ×_{J,[m]} J` is a cover of the line whose ramification indices divide `ℓ`. On the
inverse image of `A° = {D < v(T) < v(α) - D}` the coordinate has an analytic `m`-th
root: on each node annulus of `Z`, a slope-one character of the toric uniformization
of `J` gets a root on `Q` by `lem:division-roots`, and `lem:annular-unit` with the
logarithm and exponential gives a root of the remaining principal unit.

Restrict this root to the inverse image of a closed annulus with integer endpoints
inside `A°`. As in the proof of `exists_line_cover_with_collar_root`, the functions
regular over the punctured line are dense there: they are finite over the Laurent
polynomials, whose scalar extensions to the annulus are dense.

The proof combines the factorization `exists_line_cover_with_annulus_factorization` with the
binomial series for the root of the principal unit (`exists_pow_eq_one_add`). -/
theorem exists_line_cover_with_annulus_root
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (t : K₀) (ht : (t : Ω F) ∉ Kbar k F)
    (m : ℕ) (hm : 0 < m) (D : ℕ) (hD : (padicValNat p m : ℝ) + 1 / ((p : ℝ) - 1) < D)
    (α : Kbar k F) (hα : α ≠ 0)
    (hαD : W.valuation (α : Ω F) < W.valuation (p : Ω F) ^ (2 * D)) :
    ∃ y : Ω F,
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∀ x ∈ IntermediateField.adjoin (IntermediateField.adjoin (Kbar k F) {(t : Ω F)}) {y},
          ∃ a : IntermediateField.adjoin (Kbar k F) {(t : Ω F)},
            V.valuation x ^ ℓ = V.valuation (a : Ω F)) ∧
      ∀ a b : ℕ, D < a → a < b → W.valuation (α : Ω F) < W.valuation (p : Ω F) ^ (b + D) →
        HasAnnulusRoot p W (IntermediateField.adjoin
          (IntermediateField.adjoin (Kbar k F) {(t : Ω F)}) {y}).toSubfield t m a b := by
  obtain ⟨y, hy, hfac⟩ := exists_line_cover_with_annulus_factorization p k F hF W hW hp hr ℓ hℓ
    ho hne t ht m hm D hD α hα hαD
  exact ⟨y, hy, fun a b ha hab hb ↦ (hfac a b ha hab hb).hasAnnulusRoot hm hD⟩

end ArbitraryRoots

end SectionConjecture.Phase2
