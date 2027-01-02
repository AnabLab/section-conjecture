import SectionConjecture.Phase2.OuterNorm.LiftTest
import SectionConjecture.Standard.IsolatedSolution.Padic

/-!
# Lifting the polynomial norm over the p-adic constants

For §5, `prop:arbitrary-roots`, of *The p-adic section conjecture*.
We choose a solution over the residue field, lift the sample values and
points arbitrarily, and then lift the full coefficient tuple by isolation.
Thus the generic equations hold while the chosen special solution, with
all its nonvanishing conditions, is preserved.
-/

namespace SectionConjecture.Phase2.OuterNorm

open Polynomial IsLocalRing

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra ℚ_[p] K]
  [Algebra.IsAlgebraic ℚ_[p] K] [IsAlgClosed K] {q n d : ℕ}

/-- Fix the parameters over the valuation ring. Lift a point of the
special fibre without changing the reduction of any coefficient. -/
private theorem lift_initial (U : ValuationSubring K)
    (hU : ∀ z : ℚ_[p], ‖z‖ ≤ 1 → algebraMap ℚ_[p] K z ∈ U)
    (hp : (p : K)⁻¹ ∉ U) (hq : 2 < q) (hn : n = q - 2 + q * d)
    (s : Parameters U d) (f : Unknowns (ResidueField U))
    (h : (s.map (residue U)).Initial q n f) :
    ∃ g : Unknowns U, g.Bounded n d ∧ g.map (residue U) = f ∧
      (g.map U.subtype).Vanishes q n (s.u : K) (s.a : K) (s.b : K) (s.D.map U.subtype) := by
  have hd : d ≤ n := (Nat.le_mul_of_pos_left d (show 0 < q by omega)).trans (by omega)
  choose c hc using fun i ↦ residue_surjective (f.coords n d i)
  have he : Unknowns.decode (residue U ∘ c) = f := by
    rw [show residue U ∘ c = f.coords n d from funext hc, h.bounded.decode_coords]
  obtain ⟨hF, hg⟩ := s.special_values (residue U) (x := c) (q := q) (by rwa [he])
  obtain ⟨z, hz, hr⟩ := Standard.IsolatedSolution.lift_padic U hU hp c (s.equations q n)
    (card_eqn_eq_card_var hd).le (fun i ↦ (residue_eq_zero_iff _).mp (hF i))
    (s.openTest n) (fun h' ↦ hg ((residue_eq_zero_iff _).mpr h'))
    (fun E _ _ _ x ↦ s.geometric_test (residue U) h.sample hq hn E x)
  refine ⟨Unknowns.decode z, Unknowns.bounded_decode z, ?_, ?_⟩
  · rw [Unknowns.map_decode, show residue U ∘ z = residue U ∘ c from funext hr, he]
  · rw [Unknowns.map_decode]
    exact s.vanishes_of_equations U.subtype hz

/-- For a lift of the two nodes and the complementary monic factor, the
norm equations have a solution upstairs with the selected special fibre.
Only the reductions of the sampling parameters enter the choice of the
special solution. -/
theorem exists_lift (U : ValuationSubring K) [IsAlgClosed (ResidueField U)]
    (hU : ∀ z : ℚ_[p], ‖z‖ ≤ 1 → algebraMap ℚ_[p] K z ∈ U)
    (hp : (p : K)⁻¹ ∉ U) (hq : 2 < q) (hn : n = q - 2 + q * d)
    (u a b : U) (D : U[X]) (hu : residue U u = 0) (hab : residue U a ≠ residue U b)
    (S : Finset (ResidueField U)) (ha : residue U a ∉ S) (hb : residue U b ∉ S)
    (hcard : S.card = d) (hD : D.map (residue U) = ∏ x ∈ S, (X - C x)) :
    ∃ (g : Unknowns U) (s : Parameters (ResidueField U) d),
      g.Bounded n d ∧ (g.map U.subtype).Vanishes q n u a b (D.map U.subtype) ∧
      s.a = residue U a ∧ s.b = residue U b ∧ s.Initial q n (g.map (residue U)) := by
  obtain ⟨v, w, t, r, f, h⟩ := Parameters.exists_initial hab hq hn S ha hb hcard hD
  choose v' hv using fun i ↦ residue_surjective (v i)
  choose w' hw using fun i ↦ residue_surjective (w i)
  obtain ⟨t', ht⟩ := residue_surjective t
  obtain ⟨r', hr⟩ := residue_surjective r
  let s := Parameters.mk u a b D v' w' t' r'
  have hs : (s.map (residue U)).Initial q n f := by
    dsimp only [s, Parameters.map]
    rw [hu, show residue U ∘ v' = v from funext hv, show residue U ∘ w' = w from funext hw,
      ht, hr]
    exact h
  obtain ⟨g, hg, he, hz⟩ := lift_initial U hU hp hq hn s f hs
  exact ⟨g, s.map (residue U), hg, hz, rfl, rfl, by rw [he]; exact hs⟩

end SectionConjecture.Phase2.OuterNorm
