import SectionConjecture.LogBound.GridProfiles.Cell

/-!
# Induction on the weight range

[A, Corollary G.11, lines 13366–13390]. Each enlargement
covers one more possible sum of the coordinates at each end.
Only the widths and the sign comparison enter this step.
-/

namespace SectionConjecture.LogBound.GridProfiles

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open scoped Alphabet

local instance : FullBandLaws := FullBandLaws.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm}

variable {P : PairGauge} {K : LogScale B.U} {N : ℕ} {s : ℕ → ℝ}
  {W : Square B t} {x y : ℤ × ℤ}
  {J : α → Region} {l u : ℝ}

/-- The band radius after n enlargements. -/
def reach (n : ℕ) : ℝ := 2 + 6 * n

/-- Propagate from weights zero through two in both directions.
The smaller band is chosen independently of the vertex needing
the estimate. -/
theorem seen (ht : B.Trace K) (g : Grid.Core P K N s W) (q : Grid.Signs P B K t)
    (b : Bases N W) (n : ℕ) (h : B.Box J l u) (lo : l ≤ -reach n) (hi : reach n ≤ u)
    (hx : Grid.In N x) (hw : Within n x) : Seen W J x := by
  induction n generalizing J l u x with
  | zero =>
    simp only [reach, Nat.cast_zero, mul_zero, add_zero] at lo hi
    have hw' : Grid.total x = 0 ∨ Grid.total x = 2 ∨ Grid.total x = 1 := by
      unfold Within at hw
      omega
    rcases hw' with e|e|e
    · exact b.ends g h lo hi hx (.inl e)
    · exact b.ends g h lo hi hx (.inr e)
    · exact b.middle g h lo hi hx e
  | succ n ih =>
    have hR : reach (n+1) = reach n + 6 := by unfold reach; push_cast; ring
    rw [hR] at lo hi
    have same : ∀ i, Grid.In N i → Within n i → Seen W J i :=
      fun _ a e => ih h (by linarith) (by linarith) a e
    by_cases prev : Within n x
    · exact same _ hx prev
    obtain ⟨i, j, d, wi, wj, corner⟩ := step hx hw prev
    have pos : 0 ≤ reach n := by unfold reach; positivity
    let L := Region.macro K (-reach n) (reach n)
    have hL : B.Box L (-reach n) (reach n) := ht.macro_box (neg_le_self pos)
    have small : ∀ i, Grid.In N i → Within n i → Seen W L i :=
      fun _ a e => ih hL le_rfl le_rfl a e
    have transfer := cell g q d (inside ht pos h lo hi) (small i d.left wi) (small j d.right wj)
    rcases corner with ⟨rfl, out⟩ | ⟨rfl, out⟩
    · have z := d.left.sup d.right
      have key := transfer (.inr (small _ z out))
      exact (show (W.node (0,0)).Resolved _ J from same _ z out).trans key.symm
    · have z := d.left.inf d.right
      have key := transfer (.inl (small _ z out))
      exact (show (W.node (0,0)).Resolved _ J from same _ z out).trans key

/-- Both extremes lie within 2N enlargements of the central
weights. Compare each with the same origin and cancel it. -/
theorem whole (ht : B.Trace K) (g : Grid.Core P K N s W) (q : Grid.Signs P B K t)
    (b : Bases N W) (h : B.Box J l u) (lo : l ≤ -Grid.radius N) (hi : Grid.radius N ≤ u) :
    (W.node (Grid.bottom N)).Resolved (W.node (Grid.top N)) J := by
  have e : Grid.radius N = reach (2 * N) := by
    unfold Grid.radius reach
    push_cast
    ring
  rw [e] at lo hi
  have all (i) (a : Grid.In N i) : (W.node (0,0)).Resolved (W.node i) J := by
    apply seen ht g q b (2 * N) h lo hi a
    unfold Within Grid.total
    unfold Grid.In at a
    omega
  exact (all _ (Grid.in_bottom N)).symm.trans (all _ (Grid.in_top N))

end
end SectionConjecture.LogBound.GridProfiles
