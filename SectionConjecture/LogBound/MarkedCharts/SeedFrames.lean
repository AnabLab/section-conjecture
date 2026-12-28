import SectionConjecture.LogBound.LegendreBlock.BlockFrames
import SectionConjecture.LogBound.MarkedCharts.HallChosenFrames

/-!
# Frame towers of the moving seeds

Trmark 189–220 and trperiod 1129–1154. Each moving seed has its own
punctured line and integral system. The tower used to compare with the
Betti markings must use exactly the torsors used for the formal sheets.
Only the root order is shared between systems of different ranks.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open MarkedCharts LevelTorsors

namespace MarkedCharts

/-- Full binary frames on one seed line, with its actual rank and monodromy. -/
structure SeedFrames (H : Hall) where
  I : Type
  [finite : Fintype I]
  [dec : DecidableEq I]
  system : ArithmeticSystem 2 H I
  integral : system.Integral
  level : ∀ b : ℕ, Torsor H.A (GL I (ZMod (2 ^ b)))
  frames : ∀ b, IsFrameTorsor integral.onAnchorZ b (level b)

attribute [instance] SeedFrames.finite SeedFrames.dec

namespace SeedFrames

variable {H : Hall}

/-- Equip a given integral system with full frames at each level. -/
def ofIntegral {I : Type} [Fintype I] [DecidableEq I] {X : ArithmeticSystem 2 H I}
    (h : X.Integral) : SeedFrames H where
  I := I
  system := X
  integral := h
  level b := (exists_frameTorsor _ h.continuous_onAnchorZ b).choose
  frames b := (exists_frameTorsor _ h.continuous_onAnchorZ b).choose_spec

variable (F : SeedFrames H)

/-- Reduction stays within the original system of the factor. -/
theorem reduces {b₀ b : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ b) :
    Reduces 2 (F.level b) (F.level b₀) :=
  reduces_of_isFrameTorsor _ h₀ hb (F.frames b) (F.frames b₀)

local instance : Digit := ⟨2, Nat.prime_two⟩

/-- Use the tags of these very torsors at the analytic markings. -/
def tower : ArithmeticSystem.TorsorFrame F.integral :=
  HallFrames.chosen F.frames

theorem tower_level (b : ℕ) : F.tower.T b = F.level b := rfl

/-- The order sufficient for the cusp of this one seed. -/
def order (b : ℕ) : ℕ+ := ⟨Nat.card (GL F.I (ZMod (2 ^ b))), Nat.card_pos⟩

variable {ι : Type} [Fintype ι] {line : ι → Hall}
    (family : ∀ i, SeedFrames (line i)) (levels : ι → ℕ)

/-- One order for the entire finite family, also when it is empty. -/
def commonOrder : ℕ+ :=
  ⟨Finset.univ.lcm (fun i => ((family i).order (levels i)).val),
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ => ((family i).order (levels i)).ne_zero)⟩

theorem dvd_commonOrder (i : ι) :
    Nat.card (GL (family i).I (ZMod (2 ^ levels i))) ∣ (commonOrder family levels).val :=
  Finset.dvd_lcm (Finset.mem_univ i)

end SeedFrames

/-- Retain the very same torsor, frames and reduction, and use the
common cusp order from the start of the formal sheet construction. -/
def MarkedChart.withOrder {S : Bottom} (M : MarkedChart S) (e : ℕ+)
    (h : Nat.card M.G ∣ e.val) : MarkedChart S :=
  { M with e := e, pitch := fun _ => h }

theorem MarkedChart.withOrder_self {S : Bottom} (M : MarkedChart S)
    (h : Nat.card M.G ∣ M.e.val) : M.withOrder M.e h = M := rfl

end MarkedCharts

namespace LegendreBlock

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

variable {H : Hall} {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {P : Cage H} {a : Pair c} {f : Pass P.W (chart c).U}

/-- The Legendre specialization retains every chosen frame. -/
def BlockFrames.toSeedFrames (F : BlockFrames P a f) : SeedFrames P.W where
  I := Ix × Ix
  system := _
  integral := a.good.integral.pull f
  level := F.level
  frames := F.frames

theorem BlockFrames.toSeedFrames_level (F : BlockFrames P a f) (b : ℕ) :
    F.toSeedFrames.level b = F.level b := rfl

end LegendreBlock
end SectionConjecture.LogBound
