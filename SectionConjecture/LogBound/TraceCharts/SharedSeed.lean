import SectionConjecture.LogBound.InternalSheets.SharedSlot
import SectionConjecture.LogBound.TraceCharts.SeedOrbit

/-!
# A fixed seed across observations of the shared cusp

Trmean 217–250 and 316–323. Fix the outer observation and price the seed
once at a reference row. On every row sharing the cusp, the seed reads
the very same complex unit at a given branch. The label, perturbation
angles and sigma sample may all vary.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open OAI.Analysis.Harmonic InternalSheets FullRows PriceRows RowLaws SignedSamples TraceRows
open scoped OAI.Analysis.Harmonic Classical

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable {κ : ℝ} {hk : 2 ≤ κ} {b j n g : ℕ} {q : ℝ} {c : Parameters}
  {s : Slots c g} (o : s.Outer b) {I : Type} (a a' : I) (t t' : UnitAddTorus (Fin g))
  {m m' : MarkedRows hk b j n q (c.ordinary + c.privateDim)}
  {jc : m.L} {js' jc' : m'.L} (hc : SharedSlot s m m' jc jc')
  {ψ : Unit ↪ m.L} {ψ' : Unit ↪ m'.L} (hψ : ψ () = jc) (hψ' : ψ' () = jc')
  {N d : ℕ} {ζ : m.K} {ζ' : m'.K} (h : IsPrimitiveRoot ζ d)
  (hζ : m.ι ζ = m'.ι ζ') (hj' : js' ≠ jc')

local notation "x₀" => s.recover b (o, a, t)
local notation "x₁" => s.recover b (o, a', t')
local notation "p₀" => palette m x₀
local notation "p₁" => palette m' x₁
local notation "w₀" => tint m.e m.S (Prod.snd p₀)
local notation "w₁" => tint m'.e m'.S (Prod.snd p₁)

include hc hψ'

include hζ hj' in
/-- Equal images of the roots suffice for agreement of the branch phases.
The embeddings of the two coefficient fields need not coincide. -/
theorem seed_read_shared_cusp (l : Fin N) (k : Fin d) :
    FourierPump.read js' jc' ((p₁).1.1 (m'.ι ζ')) w₁ l k ∘ ψ' =
      fun _ => w₀ jc * (p₀).1.1 (m.ι ζ) ^ k.val := by
  rw [seed_read_cusp hj' hψ', ← hc.tint_eq o a a' t t', ← hζ]
  rfl

variable {X : Type} [Fintype X] [DecidableEq X]
  {G : Air Unit qbar X} {price : GrowthBudget m.K (m.e ∘ ψ)}
  (hG : Stored m.ι price G)
  (hS : ∀ j, price.h none ((palette m (s.recover b (o, a, t))).1.1.comp m.ι) j ≤ m.S (ψ j))

include hψ hG hS

/-- The unphased seed converges on the second row by the first row's price. -/
theorem absolute_seed_shared : AbsoluteGate (p₁).1.1 (w₁ ∘ ψ') G := by
  have he : w₁ ∘ ψ' = w₀ ∘ ψ := by
    funext u
    cases u
    rw [Function.comp_apply, Function.comp_apply, hψ', hψ]
    exact (hc.tint_eq o a a' t t').symm
  rw [he]
  exact absolute_seed m x₀ hG hS

include h hζ hj'

/-- The same price suffices for all Fourier arguments on the second row. -/
theorem absolute_seed_read_shared (l : Fin N) (k : Fin d) :
    AbsoluteGate (p₁).1.1 (FourierPump.read js' jc' ((p₁).1.1 (m'.ι ζ')) w₁ l k ∘ ψ') G := by
  rw [seed_read_shared_cusp o a a' t t' hc hψ' hζ hj']
  exact absolute_seed_cusp m x₀ hG hS h hψ k

/-- One seed unit per branch gives the reading on every shared row. -/
theorem evalUnit_seed_read_shared (l : Fin N) (k : Fin d) :
    evalUnit (p₀).1.1 _ G (absolute_seed_cusp m x₀ hG hS h hψ k) =
      evalUnit (p₁).1.1 _ G
        (absolute_seed_read_shared o a a' t t' hc hψ hψ' h hζ hj' hG hS l k) := by
  apply Units.ext
  rw [evalUnit_val, evalUnit_val, seed_read_shared_cusp o a a' t t' hc hψ' hζ hj']
  rfl

end SectionConjecture.LogBound.TraceCharts
