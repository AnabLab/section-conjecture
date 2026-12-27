import SectionConjecture.LogBound.PriceRows.ProgramModes
import SectionConjecture.LogBound.TraceCharts.SeedCloud

/-!
# The orders of the two gates at a physical mode

Trmark 465–483 and trchoice 33–44, 89–97. Both polynomial orders
come from the moving cutoff. The common order estimate also pays
for the Taylor cutoff. No additional factor depending on k is
required in this use of the replica estimate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open MarkedSystems HodgeBounds PuiseuxBounds Arith Filter
open CompositeHeights (Wage)
open Schanuel.ThermalPrice InternalSheets FullRows PriceRows SignedSamples RowLaws MovingGates
open Scales PriceBounds
open Real (exp)
open scoped Classical

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable {k b N : ℕ} {v : Parameters} {band : Band}
  (P : ProgramModes v band N k) (x : band.ProgramMode N) (hb : P.orders.start ≤ b) (j : ℕ)

/-- The order bounds for the two gates, including the fixed multiplier
on the auxiliary order and the fixed pole offset of the seed. -/
theorem mode_orders (c₀ l₀ : ℕ) (F : ℝ) :
    let y := P.cutoffs x hb j
    let D := (2 : ℝ) ^ y.moving
    let T := (2 : ℝ) ^ y.taylor
    let d := (2 : ℕ) ^ y.moving
    Orders k b j D T 5 ∧ (5 : ℝ) ≤ (k : ℝ) ^ 8 ∧
    ∀ c ≤ c₀, ((d : ℝ) + (↑(c * d) : ℝ)) ≤ (c₀ + 1 : ℝ) * (D + T) ∧
      ∀ l ≤ l₀, ∀ f : ℕ, (f : ℝ) ≤ F →
        ((2 * (30 * l * ((c + 1) * d)) + f : ℕ) : ℝ) ≤
          60 * l₀ * (c₀ + 1 : ℝ) * (D + T) + F := by
  intro y D T d
  have ho : Orders k b j D T (5 * 1) := P.priced x hb j le_rfl
  have hD : (d : ℝ) = D := by simp [D, d]
  have hT : 0 ≤ T := by unfold T; positivity
  have hd : (d : ℝ) ≤ D + T := hD.le.trans (le_add_of_nonneg_right hT)
  have hdt : 0 ≤ D + T := (Nat.cast_nonneg d).trans hd
  refine ⟨by simpa using ho, ?_, fun c hc => ⟨?_, ?_⟩⟩
  · exact (show (5 : ℝ) ≤ 2 ^ 8 by norm_num).trans (pow_le_pow_left₀ (by norm_num) P.two 8)
  · rw [Nat.cast_mul, show (d : ℝ) + c * d = (c + 1 : ℝ) * d by ring]
    gcongr
  · intro l hl f hf
    exact (seed_pole_allowance l c d f hd).trans (by gcongr)

/-- The coefficient on the stationary factor for the entire family. -/
noncomputable def seedRate (C : ℝ) (c₀ l₀ : ℕ) :=
  1 + 3 * (C * (60 * l₀ * (c₀ + 1 : ℝ)))

/-- Uniformity over the finite choice of seed routes and all occurrences
of the actual programme modes. B and F bound only the fixed offsets. -/
theorem seed_modes (hk : 2 ≤ (k : ℝ)) {C : ℝ} (hC : 0 ≤ C) (c₀ l₀ : ℕ) (B F : ℝ) :
    ∀ᶠ b in atTop, ∀ {v : Parameters} {band : Band} {N : ℕ} (P : ProgramModes v band N k)
      (x : band.ProgramMode N) (hb : P.orders.start ≤ b) (j : ℕ),
    let D := (2 : ℕ) ^ (P.cutoffs x hb j).moving
    ∀ (c l f : ℕ), c ≤ c₀ → l ≤ l₀ → (f : ℝ) ≤ F →
      ∀ {n : ℕ} {q : ℝ} {ι X : Type} [Fintype X] [DecidableEq X]
        (m : MarkedRows hk b j n q (v.ordinary + v.privateDim)) (z : Arch v b ι)
        (ψ : Unit ↪ m.L) (w : Wage m.K) (g : Air Unit qbar X),
        m.S (ψ ()) ≤ C * k → w.b none ((palette m z).1.1.comp m.ι) ≤ B →
        ∀ (hg : Stored m.ι (paid w (m.e ∘ ψ) () (2 * (30 * l * ((c + 1) * D)) + f)) g)
          (hs : ∀ i, w.a none ((palette m z).1.1.comp m.ι) ≤ m.S (ψ i))
          {d : ℕ} {ζ : m.K} (hζ : IsPrimitiveRoot ζ d) (r : Fin d),
        let y := evalUnit (palette m z).1.1 _ g (absolute_seed_cusp m z hg hs hζ rfl r)
        let R := exp (seedRate C c₀ l₀ * (units hk b j).R / (units hk b j).lam)
        Op y.val R ∧ Op y⁻¹.val R := by
  filter_upwards [seed_cloud hk hC (show 0 ≤ 60 * l₀ * (c₀ + 1 : ℝ) by positivity) B F] with b h
  intro v band N P x hb j D c l f hc hl hf n q ι X _ _ m z ψ w g hm hw hg hs d ζ hζ r
  obtain ⟨ho, hG, hp⟩ := mode_orders P x hb j c₀ l₀ F
  exact h j ho hG m z ψ w _ g ((hp c hc).2 l hl f hf) hm hw hg hs hζ r

end SectionConjecture.LogBound.TraceCharts
