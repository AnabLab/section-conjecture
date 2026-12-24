import SectionConjecture.Standard.EulerSequence
import SectionConjecture.Standard.FiniteEffacement

/-!
# Finiteness and dimension bounds from the Euler formula

For §5 (`lem:approx`), take the integral global Euler identity and finiteness of
degree one as inputs. Dimension shifting with finite coefficients gives finiteness
in all degrees. When all the real-place Tate groups vanish, this method also gives
vanishing in degrees at least three.
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti TauCeti.ContCohomology TauCeti.ContinuousCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type} [Fintype ι]

local notation "H[" n "," X "]" => continuousCohomology n (ofDiscreteModule ℤ G X)

/-- Low-degree inputs for dimension shifting in §5 (`lem:approx`). The order identity
is the integral form of the Euler formula so makes sense even before finiteness of
the second cohomology group is known. -/
structure EulerData (S : Set ℕ) (c : ι → G) (d : ℕ) : Prop where
  /-- All elements contributing to the fixed-point term have square one. -/
  sq : ∀ v, c v ^ 2 = 1
  /-- The Hermite–Minkowski input. -/
  finite_one (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [Finite M] : Finite H[1,M]
  /-- The Euler formula for the indicated prime support. -/
  euler (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [Finite M]
    (hs : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) :
    Nat.card H[1,M] * (∏ v, Nat.card {m : M // c v • m = m}) =
      Nat.card H[0,M] * Nat.card H[2,M] * Nat.card M ^ d

namespace EulerData

variable {S : Set ℕ} {c : ι → G} {d : ℕ} (D : EulerData S c d)
  {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M] [Finite M]

include D in
/-- Each factor on the left of the Euler formula has positive order. In particular
the natural cardinal of the second cohomology group is nonzero. -/
theorem finite_low (hs : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) (n : ℕ) (hn : n ≤ 2) :
    Finite H[n,M] := by
  have : Finite H[1,M] := D.finite_one M
  have hpos : 0 < Nat.card H[1,M] * (∏ v, Nat.card {m : M // c v • m = m}) := by
    refine Nat.mul_pos Nat.card_pos (Finset.prod_pos fun i _ ↦ ?_)
    let : Nonempty {m : M // c i • m = m} := ⟨0, smul_zero _⟩
    exact Nat.card_pos
  rw [D.euler M hs] at hpos
  interval_cases n
  · apply Nat.finite_of_card_ne_zero
    intro h
    simp [h] at hpos
  · assumption
  · apply Nat.finite_of_card_ne_zero
    intro h
    simp [h] at hpos

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem card_fixed_one (A : Type) [AddCommGroup A] [DistribMulAction G A] :
    Nat.card {x : A // (1 : G) • x = x} = Nat.card A :=
  Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ one_smul _ _)

variable {B : Type} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
  [DistribMulAction G B] [ContinuousSMul G B] [Finite B]
  {C : Type} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
  [DistribMulAction G C] [ContinuousSMul G C] [Finite C]

/-- The nonidentity elements among the involutions in the Euler formula. -/
def nontrivialPlaces (c : ι → G) : {v : ι // c v ≠ 1} → G := fun v ↦ c v

variable [CompactSpace G]

include D in
private theorem delta_two_eq_zero (E : DiscreteShortExact G M B C)
    (hs : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S)
    (hb : ∀ q : ℕ, q.Prime → q ∣ Nat.card B → q ∈ S)
    (hc : ∀ q : ℕ, q.Prime → q ∣ Nat.card C → q ∈ S)
    (ht : TateVanishing (nontrivialPlaces c) M) (z : H[2,C]) :
    E.delta 2 z = 0 := by
  apply (E.longExact_exact₃ 2 z).mpr
  refine surjective_continuousCohomology_two_of_euler E c d (D.finite_low hs)
    (D.finite_low hb) (D.finite_low hc) (D.euler M hs) (D.euler B hb) (D.euler C hc) ?_ z
  intro v
  by_cases hv : c v = 1
  · rw [hv, card_fixed_one, card_fixed_one, card_fixed_one, card_of_discreteShortExact E]
  · exact card_fixed_of_tateVanishing E (c := nontrivialPlaces c) (fun i ↦ D.sq i) ht ⟨v, hv⟩

variable [TotallyDisconnectedSpace G]

include D in
/-- In degrees at least three, cohomology vanishes when the two real-place Tate groups
vanish. Efface a class by finite coinduction and express it as a connecting class.
In degree three the Euler formula kills this class. In higher degrees use the quotient,
which again has vanishing real-place Tate groups. -/
theorem subsingleton_of_tateVanishing (hs : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S)
    (ht : TateVanishing (nontrivialPlaces c) M) (n : ℕ) (hn : 3 ≤ n) :
    Subsingleton H[n,M] := by
  induction n using Nat.strong_induction_on generalizing M with
  | h n ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    have hnt : ∀ i, nontrivialPlaces c i ^ 2 = 1 := fun i ↦ D.sq i
    obtain ⟨U, _, _, hfin, hb, hx, ht'⟩ :=
      exists_coindShortExact_effaces S hs (nontrivialPlaces c) hnt (fun _ i ↦ i.property) n x
    let E := coindShortExact G U M
    have hc (q : ℕ) (hq : q.Prime) (hd : q ∣ Nat.card (CoindQuotient G U M)) : q ∈ S :=
      hb q hq (dvd_trans hd (by rw [card_of_discreteShortExact E]; exact dvd_mul_left _ _))
    obtain ⟨z, rfl⟩ := (E.longExact_exact₁ n x).mp hx
    by_cases h : n = 2
    · subst n
      exact D.delta_two_eq_zero E hs hb hc ht z
    · have hq := TateVanishing.quotient E hnt ht ht'
      have := ih n (by omega) hc hq (by omega)
      rw [Subsingleton.elim z 0, _root_.map_zero]

include D in
/-- Finiteness in all degrees. An embedding into a module with vanishing higher
cohomology exhibits each higher group as a quotient of one in the preceding degree. -/
theorem finite (hs : ∀ q : ℕ, q.Prime → q ∣ Nat.card M → q ∈ S) (n : ℕ) :
    Finite H[n,M] := by
  induction n generalizing M with
  | zero => exact D.finite_low hs _ (by decide)
  | succ n ih =>
    by_cases hn : n + 1 ≤ 2
    · exact D.finite_low hs _ hn
    obtain ⟨U, _, _, hfin, hb, _, ht'⟩ :=
      exists_coindShortExact_effaces S hs (nontrivialPlaces c) (fun i ↦ D.sq i)
        (fun _ i ↦ i.property) n 0
    let E := coindShortExact G U M
    have hc (q : ℕ) (hq : q.Prime) (hd : q ∣ Nat.card (CoindQuotient G U M)) : q ∈ S :=
      hb q hq (dvd_trans hd (by rw [card_of_discreteShortExact E]; exact dvd_mul_left _ _))
    have := ih hc
    have := D.subsingleton_of_tateVanishing hb ht' (n + 1) (by omega)
    exact Finite.of_surjective (E.delta n) fun x ↦
      (E.longExact_exact₁ n x).mp (Subsingleton.elim _ _)

end EulerData

end SectionConjecture.Standard
