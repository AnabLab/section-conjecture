import SectionConjecture.LogBound.RankTests.Limits
import SectionConjecture.LogBound.MeasuredFlags.Geometry

/-!
# From jet tests to the ten entries of Lemma 17.1

The five upper entries all use common-centre frames. For the
other five use morphisms, allowing the full containing spaces of
point jets, jets vanishing on the arc, and parameter jets.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.RankTests

noncomputable section

open ScalarCopy Ranks Flags DigitBlocks
open Active Stage MeasuredFlags
variable {u v w : ℕ → ℕ} {c R h d : ℕ} {U : Ultrafilter (Stage u v c)}
variable {I J L M : OAI.NumberTheory.Transcendence.Groups.FI}
variable {p : Diagram h d} [∀ k, Alphabet (p.A k)] [∀ k, Alphabet (p.B k)]
variable {a : ℕ → Registers} [∀ k, Alphabet (a k).A] [∀ k, Alphabet (a k).B]
variable {b : Labels (fun j => (p.r (w j)).f) I J} {e : Labels (fun j => (a (w j)).f) L M}
variable {P : States p.r w u v c} {Q : States a w u v c}
variable {η η₀ : ℝ} {H : Ranks.Hodge h d R}
variable {hU : Tendsto Stage.world U.toFilter World.good}

/-- The ten numerical tests with their ordinary subgroups. The
measured lengths, including their existence, do not occur in the
conditions. The common and arc coordinate lists can be different. -/
structure Tests (U : Ultrafilter (Stage u v c)) (p : Diagram h d)
    [∀ k, Alphabet (p.A k)] [∀ k, Alphabet (p.B k)]
    (b : Labels (fun j => (p.r (w j)).f) I J) (e : Labels (fun j => (a (w j)).f) L M)
    (P : States p.r w u v c) (Q : States a w u v c) (B : Costs h d R) (η : ℝ) : Prop where
  PI : Primary .lower R U b P (fun k => (p.r k).U 0)
    (B.base + B.full η + B.eqs - 2 * η * B.charges.sumX)
  equations : Primary .upper R U b P (fun k => (p.r k).U (p.s + 1))
    (B.base + B.eqs - 2 * η * B.charges.sumC)
  pc : Primary .upper R U b P (fun k => (p.r k).present (p.layout k).pc ⊥)
    (B.base + B.L - 2 * η * R)
  pcC : Primary .lower R U b P (fun k => (p.r k).present (p.layout k).pc (p.r k).c)
    (B.base + 2 * B.L - 2 * η * R)
  top : Primary .upper R U b P (fun k => (p.r k).full)
    (B.base + B.full η + B.eqs + 2 * B.X + B.L + B.out)
  G : Primary .lower R U e Q (fun k => (a k).G)
    (B.base + B.hyperplane η + B.eqs + B.X - 2 * η * B.sumG)
  CX : Scalar .upper R U b P (fun k => (p.r k).cx) (B.L + B.X - 2 * η * B.sumCX)
  C : Scalar .upper R U b P (fun k => (p.r k).c) (B.L - 2 * η * R)
  CXO : Scalar .lower R U b P (fun k => (p.r k).cxo) (B.L + B.X + B.out)
  CN : Scalar .lower R U e Q (fun k => (a k).cn) (B.L + B.X - 2 * η * B.sumCN)

/-- Lemma 17.1 (`lem:table`) for the simultaneous readings of the
two measured families. The arc rank uses the kernel on the sum,
so the time summand is included before taking the kernel. -/
def Tests.rows (t : Tests U p b e P Q H.costs η) (hη : η₀ ≤ η ∧ η ≤ 1)
    (x : Values P hU) (y : Values Q hU) : Rows (table p x y) R η₀ where
  b := H
  η := η
  interval := hη
  upper := ⟨t.equations.sound x, t.pc.sound x, t.top.sound x, t.CX.sound x, t.C.sound x⟩
  induced :=
    { point := fun i => (H.costs.jets i).point
      arc := fun i => (H.costs.jets i).vanish
      parameter := fun i => (H.costs.jets i).time
      point_le := fun _ => le_rfl
      joint := fun _ => inf_le_left
      graph := fun _ _ hv => LinearMap.mem_ker.mp hv.2
      parameter_le := fun _ => le_rfl
      PI := t.PI.sound x
      pcC := t.pcC.sound x
      G := t.G.sound y
      CXO := t.CXO.sound x
      CN := t.CN.sound y }

end
end SectionConjecture.LogBound.RankTests
