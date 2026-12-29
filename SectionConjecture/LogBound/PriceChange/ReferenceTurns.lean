import SectionConjecture.LogBound.PriceChange.GateSquare
import SectionConjecture.LogBound.PriceChange.MarkedSchedule

/-!
# Return both paid gates to the same endpoint markings

Pojunction 154–201 and trcal 449–495. Start with any one marking at
each of the two outer vertices. Turn to the prescribed roots on input
and undo the prescribed change on output. The resulting matrices of
the two schedules agree on all entries.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.TerminalBudget

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Groups
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds PriceBounds ScalarSteps
open PadicSchanuel FourierFrames Polylogarithm TorusActions TorusCovariance
open Equiv (Perm)
open scoped Kronecker

attribute [local instance] Run.fin Run.dec

variable {s : Shape} {n : ℕ} [NeZero n] {μ : AbsoluteValue ℂ ℝ} {o x : Vertex s n}

namespace Schedule

variable {E : Type} {m : ℕ} {q : Ordered μ o x}

variable {k : ℝ} (c : GateScale k) {L : ℕ} (orders : SharedOrders k L) (r i : ℕ)
    (Y : ThermalReg c.pod.W.thermalScale)
    (pc : GL s.Wire (ZMod n) →* Perm (Y i))

local notation "width₀" => Calendar.width orders r i
local notation "reg₀" j:max => Safe.post (transportModes c orders r j)
local notation "raw₀" => (reg₀ 0 ◇ Y ⇝ reg₀ 0 ◇ Y)

open OAI.Analysis.PermutationMatrix

private theorem pair_comp {X : Type} (D : Type)
    (p : GL s.Wire (ZMod n) →* Equiv.Perm X) {y : s.Q → ℂˣ} (a b d : Endpoint n y) :
    (Equiv.refl D).prodCongr (p (between (s := s) b d)) *
      (Equiv.refl D).prodCongr (p (between (s := s) a b)) =
      (Equiv.refl D).prodCongr (p (between (s := s) a d)) := by
  have eq := congrArg p (middle (s := s) a b d)
  rw [map_mul] at eq
  exact congrArg (fun u : Perm X => (Equiv.refl D).prodCongr u) eq

/-- Turn from a reference marking on the page, acting identically
on all accumulated Taylor indices. -/
def pageTurn (m : ℕ) {y : s.Q → ℂˣ} (a b : Endpoint n y) :
    Perm ((reg₀ m) i × Y i) :=
  (Equiv.refl _).prodCongr (pc (between (s := s) a b))

private theorem two_changes {X : Type} [Fintype X] [DecidableEq X] (F G : Matrix X X ℂ)
    (u v a b c d : Perm X) (left : u * a = b) (right : v * c = d)
    (square : G * u.pmat ℂ = v.pmat ℂ * F) :
    d.symm.pmat ℂ * G * b.pmat ℂ = c.symm.pmat ℂ * F * a.pmat ℂ := by
  subst b d
  have inv : (v * c).symm = c.symm * v.symm := rfl
  rw [inv, Equiv.pmat_mul_perm, Equiv.pmat_mul_perm, Matrix.mul_assoc,
    ← Matrix.mul_assoc G, square, ← Matrix.mul_assoc _ _ (a.pmat ℂ),
    ← Matrix.mul_assoc _ _ F, Matrix.mul_assoc _ _ (v.pmat ℂ), pmat_symm_mul, Matrix.mul_one]

/-- After the two changes at the ends the gate matrices agree, even
when neither of the original markings is the reference marking. -/
theorem gate_in_reference (g : Bool → E → raw₀) (l : Schedule E width₀ q m)
    (marked : ∀ a, Marked c orders r i Y pc (g a) a l) (hv : Radicals.Tame n μ)
    (a : Endpoint n o.y) (d : Endpoint n x.y) :
    let read := fun arc =>
      (pageTurn c orders r i Y pc m d (roots arc x)).symm.pmat ℂ *
        (gate c orders r Y (g arc) l.tags).mat i *
        (pageTurn c orders r i Y pc m a (roots arc o)).pmat ℂ
    read true = read false := by
  exact two_changes _ _
    (pageTurn c orders r i Y pc m o.first o.second) (pageTurn c orders r i Y pc m x.first x.second)
    (pageTurn c orders r i Y pc m a o.first) (pageTurn c orders r i Y pc m a o.second)
    (pageTurn c orders r i Y pc m d x.first) (pageTurn c orders r i Y pc m d x.second)
    (pair_comp ((reg₀ m) i) pc a o.first o.second)
    (pair_comp ((reg₀ m) i) pc d x.first x.second)
    (gate_endpoint_square c orders r i Y pc g l marked hv)

end Schedule
end
end SectionConjecture.LogBound.PriceChange.TerminalBudget
