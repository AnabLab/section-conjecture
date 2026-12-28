import SectionConjecture.LogBound.TraceCharts.MovingAtom
import SectionConjecture.LogBound.MarkedCharts.CommonLevel
import SectionConjecture.LogBound.MovingGates.Vertical.Trail

/-!
# Moving atoms at the common level

Trmark 187–219. The level and the label actions precede the
choice of markings. Each ideal path permutation can still be
computed in the requested lower quotient, including its endpoint
changes of marking. The shears and jet orders are unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)
open PriceRows
open Schanuel.ThermalPrice Groups FourierGates Arith

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ W : Type} [Fintype W]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (need : W → ℕ) (b₀ cutoff : ℕ)

local notation "Γ" b => GL (Ix × Ix) (ZMod (2 ^ b))
local notation "b₁" => commonLevel need b₀ cutoff

/-- One cusp order for every coordinate, centre and occurrence. -/
def commonOrder : ℕ+ := ⟨Nat.card (Γ b₁), Nat.card_pos⟩

/-- The exact order required by both the physical window and the scalar pool. -/
theorem marked_common_order (h₀ : 1 ≤ b₀) (i : Λ₀) (v : R.M.D.R →+* qbar) :
    (R.marked (frames i) h₀ (bottom_le_common need b₀ cutoff) v).e =
      commonOrder need b₀ cutoff := rfl

variable (w : W) {X : Type} [Fintype X] [DecidableEq X]
  (ρ : (Γ (need w)) →* Equiv.Perm X) (i : Λ₀) (v : R.M.D.R →+* qbar)
  {l : ℕ} (pr : Fin (l + 1) → J) (g : J → Γ (commonLevel need b₀ cutoff))
  (q₀ : (R.lineLevel (frames i) (commonLevel need b₀ cutoff)).A →+* ℂ)
  (d m : ℕ) (shear : Fin (l + 1) → Equiv.Perm X)

/-- Install an action on the high cover before evaluating any gate.
The index of the action can differ from the index of the block. -/
def commonAtom : R.MovingAtom paths frames (fun _ => b₁) b₀ where
  i := i
  hi := bottom_le_common need b₀ cutoff
  v := v
  l := l
  pr := pr
  g := g
  q₀ := q₀
  Y₀ := X
  act := commonAction need b₀ cutoff w ρ
  d := d
  m := m
  shear := shear

open MovingGates.Vertical Matrix

local notation "atom₀" =>
  R.commonAtom paths frames need b₀ cutoff w ρ i v pr g q₀ d m shear
local notation "π₀" => reduce (n := Ix × Ix) (need_le_common need b₀ cutoff w)

/-- The entire ideal permutation of this atom is read on the lower
labels. The integral edge matrices may be the transports between
successive marks on any arithmetic route. -/
theorem commonAtom_ideal (T : Fin l → GL (Ix × Ix) ℤ_[2]) :
    idealPermutation d shear (fun j =>
      ((atom₀).act (g (pr j.succ) * GeneralLinearGroup.map (PadicInt.toZModPow b₁) (T j) *
        (g (pr j.castSucc))⁻¹)).prodCongr (Equiv.refl (Fin d))) =
    idealPermutation d shear (fun j =>
      (ρ (π₀ (g (pr j.succ)) * GeneralLinearGroup.map (PadicInt.toZModPow (need w)) (T j) *
        (π₀ (g (pr j.castSucc)))⁻¹)).prodCongr (Equiv.refl (Fin d))) := by
  apply congrArg (idealPermutation d shear)
  funext j
  exact congrArg (fun p : Equiv.Perm X => p.prodCongr (Equiv.refl (Fin d)))
    (commonAction_edge need b₀ cutoff w ρ _ _ (T j))

end BlockModel
end SectionConjecture.LogBound.TraceCharts
