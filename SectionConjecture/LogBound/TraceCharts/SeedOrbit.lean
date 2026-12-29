import SectionConjecture.LogBound.FourierPump.LocalEval
import SectionConjecture.LogBound.TraceCharts.Endpoints
import SectionConjecture.LogBound.TraceCharts.PriceCorner

/-!
# The fixed seed on the cusp orbit

Trmean 217–250. At the actual palette the seed sees only the cusp
branch. Its stored slopes suffice even at equality, and the same
complex unit works for every sample of the sigma variable.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open InternalSheets FullRows PriceRows SignedSamples RowLaws
open scoped Classical

/-- The seed receives the unmodified cusp root times the branch phase. -/
theorem seed_read_cusp {L : Type} [DecidableEq L] {js jc : L} (hj : js ≠ jc)
    {ψ : Unit ↪ L} (hψ : ψ () = jc) (ω : ℂ) (w : L → ℂ)
    {N d : ℕ} (l : Fin N) (k : Fin d) :
    FourierPump.read js jc ω w l k ∘ ψ = fun _ => w jc * ω ^ k.val := by
  funext u
  cases u
  simp [FourierPump.read, hψ, hj.symm]

variable {κ : ℝ} {hk : 2 ≤ κ} {b j n : ℕ} {q : ℝ} {c : Parameters} {ι : Type}
  (m : MarkedRows hk b j n q (c.ordinary + c.privateDim)) (x : Arch c b ι)
  {X : Type} [Fintype X] [DecidableEq X]

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

local notation "endpoint" => palette m x
local notation "point₀" => tint m.e m.S (Prod.snd (palette m x))

variable {ψ : Unit ↪ m.L} {G : Air Unit qbar X} {price : GrowthBudget m.K (m.e ∘ ψ)}
  (hG : Stored m.ι price G)
  (hS : ∀ j, price.h none ((palette m x).1.1.comp m.ι) j ≤ m.S (ψ j))

include hG hS

/-- The unphased seed converges at the actual observation. -/
theorem absolute_seed : AbsoluteGate (endpoint).1.1 (point₀ ∘ ψ) G :=
  absoluteGate_of_stored hG (endpoint).1.1 (S := m.S ∘ ψ) hS
    (fun j => norm_tint m.e m.S (endpoint).2 (ψ j))

variable {N d : ℕ} {ζ : m.K} (h : IsPrimitiveRoot ζ d) {js jc : m.L}
  (hψ : ψ () = jc) (hj : js ≠ jc)

include h hψ

/-- The cusp phase preserves the radius, independently of the sigma sample. -/
theorem absolute_seed_cusp (k : Fin d) :
    AbsoluteGate (endpoint).1.1 (fun _ => point₀ jc * (endpoint).1.1 (m.ι ζ) ^ k.val) G := by
  have hω : ‖(endpoint).1.1 (m.ι ζ)‖ = 1 :=
    FourierPump.norm_eq_one_of_pow_eq_one (Nat.ne_of_gt (Fin.pos k))
      (by rw [← map_pow, ← map_pow, h.pow_eq_one, map_one, map_one])
  apply absoluteGate_of_stored hG (endpoint).1.1 (S := m.S ∘ ψ) hS
  rintro ⟨⟩
  simp only [norm_mul, norm_pow, hω, one_pow, mul_one, norm_tint, rad,
    Function.comp_apply, hψ]

include hj

/-- Convergence at each Fourier argument of the renamed seed. -/
theorem absolute_seed_read (l : Fin N) (k : Fin d) :
    AbsoluteGate (endpoint).1.1
      (FourierPump.read js jc ((endpoint).1.1 (m.ι ζ)) point₀ l k ∘ ψ) G := by
  rw [seed_read_cusp hj hψ]
  exact absolute_seed_cusp m x hG hS h hψ k

/-- A single cusp evaluation supplies the seed unit for all sigma samples. -/
theorem evalUnit_seed_read (l : Fin N) (k : Fin d) :
    evalUnit (endpoint).1.1 _ G (absolute_seed_cusp m x hG hS h hψ k) =
      evalUnit (endpoint).1.1 _ G (absolute_seed_read m x hG hS h hψ hj l k) := by
  apply Units.ext
  rw [evalUnit_val, evalUnit_val, seed_read_cusp hj hψ]

end SectionConjecture.LogBound.TraceCharts
