import Mathlib.NumberTheory.Padics.PadicNumbers
import SectionConjecture.Curves.Pi1
import SectionConjecture.Phase2.NodeAnnulusDetection
import SectionConjecture.Phase2.NodeAnnulusLifting
import SectionConjecture.Phase2.NodeAnnulusNormClass
import SectionConjecture.Phase2.OuterNorm.Existence
import SectionConjecture.Phase2.NodeAnnulusTwo
import SectionConjecture.Phase2.NodeAnnulusSlope

/-!
# A torsion function of slope one on a node annulus

The step of §5 of *The p-adic section conjecture* (6 October 2026), proof of
`prop:arbitrary-roots`, which uses the Jacobian of the cyclic cover
`z ^ ℓ = t (t - 1) / (t - α)` and its uniformization, in terms of the function field.
-/

namespace SectionConjecture.Phase2

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
  [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (F : Type) [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- **The polynomial norm on the quadratic projection.** An algebraic route
to the slope-one character of §5, `prop:arbitrary-roots`, of *The p-adic section
conjecture* (6 October 2026), lines 118–158 and 185–198. Only the constants
and a prime different from two and the degree of the cover occur here.
The prime may be the residue characteristic.

Write `L = 1 + X^ℓ`, take two distinct roots `a = η` and `b`, and put
`J = (X-a)(X-b)`. For `α = u^q`, seek `P(P+LB) + α X^ℓ B² = H^q`, with
`P = J P₁ + u^(q-1)e` and `H = J H₁ + u c` for affine polynomials `e,c`.
In the reduction take `P = (X-b)(X-a)^(q-1)Q^q` and
`P+LB = (X-a)(X-b)^(q-1)R^q`. Interpolate so they agree at the other
roots of `L`. Fixing evaluations isolates this solution. To lift it we
divide the norm equation and its first derivative at the two roots by
`u^q` and `u^(q-1)`, respectively. The resulting system is square, and
isolation suffices even when the Jacobian matrix is singular. -/
theorem exists_outer_norm [CharZero k] (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (q : ℕ) (hq : q.Prime) (hq₂ : q ≠ 2) (hqt : q ≠ ℓ)
    (α : Kbar k F) (hα : α ≠ 0) (hα1 : W.valuation (α : Ω F) < 1)
    (η : Kbar k F) (hη : η ^ ℓ = -1) : NodeAnnulus.HasOuterNorm W α η ℓ q := by
  have : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
  let : Algebra ℚ_[p] (Kbar k F) := ((algebraMap k (Kbar k F)).comp (algebraMap ℚ_[p] k)).toAlgebra
  have : IsScalarTower ℚ_[p] k (Kbar k F) := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic ℚ_[p] (Kbar k F) := Algebra.IsAlgebraic.trans ℚ_[p] k (Kbar k F)
  have hℓ1 : W.valuation (ℓ : Ω F) = 1 :=
    Standard.CyclicNorm.valuation_natCast_eq_one W (p := p) (W.mem_nonunits_iff_or.mpr (.inr hp))
      fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq Fact.out hℓ).mp h).symm
  have hℓ2 : 2 < ℓ := by
    obtain ⟨m, hm⟩ := ho
    have := hℓ.two_le
    omega
  exact OuterNorm.exists_norm (K := Kbar k F) (p := p) W hW hp hℓ2 hℓ1
    (lt_of_le_of_ne hq.two_le (Ne.symm hq₂)) hα1 hη

/-- **Detect a prime on the chosen branch.** In §5 of *The p-adic section
conjecture* (6 October 2026), proof of `prop:arbitrary-roots`, choose a single
irrational level for all primes. The parameter itself works for `q = ℓ`.
A ramification point gives the function for two, and an outer norm suffices
for every remaining prime. -/
theorem exists_prime_class_detected_on_branch [CharZero k]
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (t : K₀) (ht : (t : Ω F) ∉ Kbar k F)
    (q : ℕ) (hq : q.Prime)
    (α : Kbar k F) (hα : α ≠ 0) (hα1 : W.valuation (α : Ω F) < 1)
    (z : Ω F) (hz : z ^ ℓ = (t : Ω F) * ((t : Ω F) - 1) / ((t : Ω F) - α))
    (η : Kbar k F) (hη : η ^ ℓ = -1) :
    let K := IntermediateField.adjoin (Kbar k F) {(t : Ω F)}
    ∃ g ∈ IntermediateField.adjoin K {z},
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∃ b ∈ IntermediateField.adjoin K {z}, V.valuation g = V.valuation b ^ q) ∧
      ∃ U ∈ NodeAnnulus.annulus W (t : Ω F) z α η,
        ∀ b ∈ IntermediateField.adjoin K {z}, U.valuation g ≠ U.valuation b ^ q := by
  intro K
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let : CharZero (Kbar k F) := charZero_of_injective_algebraMap (algebraMap k _).injective
  let : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
  have hℓ1 : W.valuation (ℓ : Ω F) = 1 :=
    Standard.CyclicNorm.valuation_natCast_eq_one W (p := p) (W.mem_nonunits_iff_or.mpr (.inr hp))
      fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq Fact.out hℓ).mp h).symm
  have D : NodeAnnulus.IsCyclicCover W (t : Ω F) z α η ℓ :=
    ⟨hr, trdeg_Kbar_eq_one hF, transcendental_of_notMem_Kbar ht, hℓ, ho, hℓ1, hα, hα1, hz, hη⟩
  obtain ⟨U, hU, hi, hu⟩ := NodeAnnulus.exists_detecting_point hF hW hp ht D
  by_cases hqt : q = ℓ
  · subst q
    have htZ : (t : Ω F) ∈ IntermediateField.adjoin K {z} :=
      IntermediateField.algebraMap_mem (IntermediateField.adjoin K {z})
        (⟨t, IntermediateField.mem_adjoin_simple_self _ _⟩ : K)
    exact ⟨_, htZ, fun _ _ hV ↦ NodeAnnulus.horizontal_power_parameter D
      (coe_mem_of_liesOver hV), U, hU, hu ℓ hℓ⟩
  by_cases hq₂ : q = 2
  · subst q
    obtain ⟨g, hg, hd, hv⟩ := NodeAnnulus.exists_square_function D
    exact ⟨g, hg, fun _ V hV ↦ hd V (coe_mem_of_liesOver hV), U, hU, by
      rw [hv U hU]; exact hu 2 hq⟩
  obtain ⟨g, hg, hd, hv⟩ := (exists_outer_norm p k F W hW hp hr ℓ hℓ ho hne q hq hq₂ hqt
    α hα hα1 η hη).exists_function D
  exact ⟨g, hg, fun _ V hV ↦ hd V (coe_mem_of_liesOver hV), U, hU, by
    rw [hv U hU hi]; exact hu q hq⟩

/-- **Detection of prime-power torsion on a node annulus**, *The p-adic section
conjecture* (6 October 2026), §5, proof of `prop:arbitrary-roots` (lines 118–158
and 185–198) and `lem:division-roots`.

For each prime power `q ^ r`, find a function with divisor divisible by `q ^ r`
and a single point of the chosen annulus where its value has no `q`-th root
among the values of the function field of the cyclic cover. The function can
have arbitrary zeros and poles on the annulus subject to the divisor condition.

In the descent described below, one can test the Kummer class at a point of
the skeleton whose radius is independent of the constant values. There the
value group of the function field modulo constants is generated freely by the
value of `t` (the annulus projects isomorphically to the base annulus). The
slope-one character gives a generator modulo `q`. This test also applies for
`q = p`.

Apply this test only at the prime. If `div(g) = q D`, write the degree-zero
divisor `D` as `div(f) + q^(r-1) E` using divisibility of the Jacobian.
Then `g / f^q` has divisor divisible by `q^r` and retains the obstruction
at the very same point. -/
theorem exists_torsion_class_detected_on_branch [CharZero k]
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (t : K₀) (ht : (t : Ω F) ∉ Kbar k F)
    (q r : ℕ) (hq : q.Prime) (hr₀ : 0 < r)
    (α : Kbar k F) (hα : α ≠ 0) (hα1 : W.valuation (α : Ω F) < 1)
    (z : Ω F) (hz : z ^ ℓ = (t : Ω F) * ((t : Ω F) - 1) / ((t : Ω F) - α))
    (η : Kbar k F) (hη : η ^ ℓ = -1) :
    let K := IntermediateField.adjoin (Kbar k F) {(t : Ω F)}
    ∃ g ∈ IntermediateField.adjoin K {z},
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∃ b ∈ IntermediateField.adjoin K {z}, V.valuation g = V.valuation b ^ (q ^ r)) ∧
      ∃ U ∈ NodeAnnulus.annulus W (t : Ω F) z α η,
        ∀ b ∈ IntermediateField.adjoin K {z}, U.valuation g ≠ U.valuation b ^ q := by
  intro K
  let Z := (IntermediateField.adjoin K {z}).restrictScalars (Kbar k F)
  obtain ⟨g, hg, hd, U, hU, hu⟩ := exists_prime_class_detected_on_branch p k F hF W hW
    hp hr ℓ hℓ ho hne t ht q hq α hα hα1 z hz η hη
  have hZ : IsCurveFunctionField (Kbar k F) Z := NodeAnnulus.curve_of_coordinates hF ht z
  obtain ⟨a, ha, hd', hu'⟩ := NodeAnnulus.lift_detected hF hZ hq.pos hr₀ hg hd hu
  exact ⟨a, ha, hd', U, hU, hu'⟩

/-- **A torsion function of slope one on a node annulus**, *The p-adic section conjecture*
(6 October 2026), §5, proof of `prop:arbitrary-roots` (`05-arbitrary-roots.tex`, lines 75–158 and
185–198), with `lem:division-roots` (lines 16–51) and `lem:annular-unit` of §4.

Let `Z` be the smooth projective curve `z ^ ℓ = t (t - 1) / (t - α)` over `k̄`, with
`0 < |α| < 1`, and `η ^ ℓ = -1`. The inverse image of the annulus `|α| < |t| < 1` in `Z` consists
of `ℓ` copies of it, and `|z - η| < 1` defines one of them, `A`. There is a rational function `g`
on `Z` whose divisor is a multiple of `m`, without zeros and poles on `A`, and with `|g| = |c t|`
on `A` for a constant `c`. The first condition is stated by the values at the horizontal
valuations, and the last one at all rank-one points of `A`. So the normalization of `Z` in the
extension of its function field generated by an `m`-th root of `g` is an étale cover of `Z`, and
the slope of `g` along `A` is one.

The preprint does not state this. It follows from its construction by the descent below.

*In the preprint.* The curve `Z` has a stable model with two rational components
which meet in `ℓ ≥ 3` nodes, and `A = A_j` is the annulus of one of them. Its Jacobian `J` is
totally degenerate, `q : 𝕋 → J` is its uniformization, and the Abel–Jacobi map lifts to
`A_j → 𝕋`. The character of the cycle `e_j - e_j'` of the skeleton, or its inverse, gives an
analytic unit `u` on `A_j` of slope one, that is `|u| = |c' t|` (lines 118–158). By
`lem:division-roots` `u` has an analytic `m`-th root on the inverse image of `A_j` in
`Z' = Z ×_{J, [m]} J` (lines 185–192).

*Descent to a function on `Z`.* The cover `Z' → Z` is a torsor under `J[m]`, defined over `k̄`. Let
`H ⊆ J[m]` be the stabilizer of a connected component `B` of the inverse image of `A_j`, so that
`B → A_j` is a torsor under `H`. For an `m`-th root `w` of `u` on `B` and `h ∈ H` the quotient
`h^* w / w` is a constant in `μ_m`; this is a character `H → μ_m`. It extends to a character `ψ` of
`J[m]`, since `J[m]` is a module over `ℤ / m` and `μ_m ≅ ℤ / m` is an injective module over this
ring. The pushout of `Z'` by `ψ` is a `μ_m`-torsor on `Z`. By Kummer theory it is given by the
`m`-th roots of a function `g ∈ k̄(Z)` with divisor in `m Div(Z)`. Over `A_j` the torsor `Z'` is
induced from `B`, so the restriction of the pushout is the torsor of the `m`-th roots of `u` (for
`ψ` or its inverse, according to the conventions). Hence `g = u v ^ m` with `v` meromorphic on
`A_j`. The zeros and poles of `v` on `A_j` are those of `g`: there are finitely many, at points
`(β, ζ)` with coordinates in `k̄`. The function `t - β` has a simple zero at `(β, ζ)` and no other
zero or pole on `A_j` (its other zeros lie on the other annuli and its pole over `t = ∞`), so
multiplying `g` by the `m`-th power of a product of powers of such functions removes the zeros and
poles of `v` on `A_j`, and keeps the divisor of `g` in `m Div(Z)`. Then `v` is an analytic unit on
`A_j`, so `|v| = |c'' t ^ n|` for an integer `n` (`lem:annular-unit`); multiply `g` by `t ^ (- m n)`
to make the slope of `v` zero. Then `|v|` is constant on `A_j`, so `g` has the required properties,
and the constant can be taken in `k̄`, as `k̄` and its completion have the same values.

*Another route.* The statement amounts to the surjectivity of the slope along `e_j`, as a map
`J[m] → ℤ / m`. Let `P` on `A_j` and `P'` on `A_j'` be points over `k̄` at distance `v(α) / m` from
the same end of the two edges. The piecewise linear function on the skeleton with slopes `1` and
`1 - m` along `e_j`, with the break at the image of `P`, the opposite slopes along `e_j'` and slope
`0` on the other edges has divisor `± m (P - P')`. So the class of `m (P - P')` in `J` has tropical
image zero. It lies therefore in the image of the points of `𝕋` at which all characters have
absolute value one, a divisible group, and `m (P - P') - m E` is the divisor of a function `g` for
some divisor `E` of degree zero with tropical class zero. The slope of `g` along `e_j` is congruent
to `1` modulo `m`, and one concludes as above.

No analytic function or norm on an algebra occurs in the statement. The remaining steps of the
proposition, from `g` to the root of the coordinate, are proved in `NodeAnnulus`,
`NodeAnnulusPoints`, `NodeAnnulusLaurent`, `NodeAnnulusUnit` and `NodeAnnulusPatching`
(approximation by Laurent polynomials and patching) and in `ArbitraryRoots`
(`exists_cyclic_cover_root`).

The formal proof below uses the detection test
`exists_torsion_class_detected_on_branch` separately for each prime power. -/
theorem exists_torsion_function_on_node_annulus [CharZero k]
    (hF : IsCurveFunctionField k F) (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (ho : Odd ℓ) (hne : ℓ ≠ p) (t : K₀) (ht : (t : Ω F) ∉ Kbar k F)
    (m : ℕ) (hm : 0 < m) (α : Kbar k F) (hα : α ≠ 0) (hα1 : W.valuation (α : Ω F) < 1)
    (z : Ω F) (hz : z ^ ℓ = (t : Ω F) * ((t : Ω F) - 1) / ((t : Ω F) - α))
    (η : Kbar k F) (hη : η ^ ℓ = -1) :
    let K := IntermediateField.adjoin (Kbar k F) {(t : Ω F)}
    ∃ g ∈ IntermediateField.adjoin K {z}, ∃ c : Kbar k F, c ≠ 0 ∧
      -- the divisor of `g` is a multiple of `m`
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∃ b ∈ IntermediateField.adjoin K {z}, V.valuation g = V.valuation b ^ m) ∧
      -- `g` has no zeros and poles at the points `(β, ζ)` of the annulus
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P → ∀ β ζ : Kbar k F,
        V.valuation ((t : Ω F) - β) < 1 → V.valuation (z - ζ) < 1 →
        W.valuation (α : Ω F) < W.valuation (β : Ω F) → W.valuation (β : Ω F) < 1 →
        W.valuation ((ζ : Ω F) - η) < 1 → V.valuation g = 1) ∧
      -- `|g| = |c t|` on the annulus
      ∀ V : ValuationSubring (Ω F), IsCoatom V →
        (∀ a : Kbar k F, (a : Ω F) ∈ V ↔ (a : Ω F) ∈ W) →
        V.valuation (α : Ω F) < V.valuation (t : Ω F) → V.valuation (t : Ω F) < 1 →
        V.valuation (z - η) < 1 →
          V.valuation g = V.valuation (c : Ω F) * V.valuation (t : Ω F) := by
  have hℓ1 : W.valuation (ℓ : Ω F) = 1 :=
    Standard.CyclicNorm.valuation_natCast_eq_one W (p := p) (W.mem_nonunits_iff_or.mpr (.inr hp))
      fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq Fact.out hℓ).mp h).symm
  have D : NodeAnnulus.IsCyclicCover W (t : Ω F) z α η ℓ :=
    ⟨hr, trdeg_Kbar_eq_one hF, transcendental_of_notMem_Kbar ht, hℓ, ho, hℓ1, hα, hα1, hz, hη⟩
  let K := IntermediateField.adjoin (Kbar k F) {(t : Ω F)}
  let Z := (IntermediateField.adjoin K {z}).restrictScalars (Kbar k F)
  have htZ : (t : Ω F) ∈ Z := IntermediateField.algebraMap_mem (IntermediateField.adjoin K {z})
    (⟨t, IntermediateField.mem_adjoin_simple_self _ _⟩ : K)
  let H : Set (ValuationSubring (Ω F)) := {V | ∃ P : Place k F, LiesOver k F V P}
  let B : Set (ValuationSubring (Ω F)) :=
    {V | ∃ β ζ, NodeAnnulus.OnBranch W (t : Ω F) z α η β ζ V}
  have htB : ∀ V ∈ B, V.valuation (t : Ω F) = 1 := by
    rintro V ⟨β, ζ, h⟩
    exact h.t_unit
  have hprime (q r : ℕ) (hq : q.Prime) (hr₀ : 0 < r) :
      NodeAnnulus.HasSlopeOne Z (t : Ω F) H B (NodeAnnulus.annulus W (t : Ω F) z α η) (q ^ r) := by
    obtain ⟨g, hg, hd, U, hU, hnp⟩ := exists_torsion_class_detected_on_branch p k F
      hF W hW hp hr ℓ hℓ ho hne t ht q r hq hr₀ α hα hα1 z hz η hη
    exact hasSlopeOne_of_detected_value hF ht D hq hr₀ hg hd hU hnp
  obtain ⟨g, hg, c, hc, hdiv, hunit, hval⟩ :=
    NodeAnnulus.hasSlopeOne_of_prime_powers htZ D.transcendental.ne_zero htB hprime hm
  refine ⟨g, hg, c, hc, fun P V hV ↦ hdiv V ⟨P, hV⟩, ?_, ?_⟩
  · intro P V hV β ζ hb hz hi ho hn
    exact hunit V ⟨β, ζ, isCoatom_of_liesOver hF hV, coe_mem_of_liesOver hV, hb, hz, hi, ho, hn⟩
  · exact fun V hr hV hi ho hn ↦ hval V ⟨hr, hV, hi, ho, hn⟩

end SectionConjecture.Phase2
