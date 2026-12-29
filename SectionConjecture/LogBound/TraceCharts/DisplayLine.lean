import SectionConjecture.LogBound.TraceCharts.SeedTable
import SectionConjecture.LogBound.SeedEstimates.LedgerTickets

/-!
# Read an issued seed on its displayed punctured line

Identify the line, the chosen tower, the cusp and all the ordered stops
simultaneously. The identification is made before the level and ticket
are selected. At each level the deck comparison acts on the original frame.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

/-- The frame ledger together with its original line and its named sections. -/
abbrev DisplayLine (V : Type) :=
  Σ J : Hall, Σ C : Cage J, Σ _ : SeedFrames C.W, J.A × (V → J.A)

namespace DisplayLine

variable {V : Type} {x y : DisplayLine V} {S : Bottom} {M : MarkedChart S} {n : ℕ}

/-- Transport the comparison once for the whole line. No independent
choice of coordinates at an auxiliary visit is allowed. -/
theorem on_line (same : x = y) (a : TableLevel M x.2.1 (x.2.2.1.level n))
    {c : S.A} {z : V → S.A} (hc : a.base c = x.2.2.2.1)
    (hz : ∀ j, a.base (z j) = x.2.2.2.2 j) :
    ∃ d : TableLevel M y.2.1 (y.2.2.1.level n),
      d.base c = y.2.2.2.1 ∧ (∀ j, d.base (z j) = y.2.2.2.2 j) ∧
      (∀ r, HEq (d.base r) (a.base r)) ∧ (∀ r, HEq (d.line r) (a.line r)) ∧
      (∀ r, HEq (d.read r) (a.read r)) ∧ (∀ g, HEq (d.deck.symm g) (a.deck.symm g)) := by
  subst y
  exact ⟨a, hc, hz, fun _ => HEq.rfl, fun _ => HEq.rfl, fun _ => HEq.rfl, fun _ => HEq.rfl⟩

/-- The condition on an internal vertex uses the holes of this particular
line, independently of all other factors in the joint cover. -/
theorem holes (same : x = y) (j : V) :
    x.2.2.2.2 j ∈ x.2.1.holes ↔ y.2.2.2.2 j ∈ y.2.1.holes := by
  subst y
  rfl

end DisplayLine
variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace SeedLine

variable {c₀ : T} (R : SeedLine C p q P Q c₀)
variable [IsAlgClosed k] [IsDomain T] (F : SeedFrames R.cage.W)
variable {F} {b : ℕ} {e : ℕ+} (he : Nat.card (GL F.I (ZMod (2 ^ b))) ∣ e.val)
variable {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ b)

open SeedEstimates.RootedSweep

variable {V₀ I₀ : Type} [Fintype I₀] [DecidableEq I₀] {N₀ bound : ℕ}
    (Q₀ : FrameCover I₀ N₀ bound) (pr : V₀ → J) (z₀ : V₀ → Q₀.J.A)

/-- At the joint order the displayed seed still has the full table on
the specified frame cover, with every named vertex in its original place. -/
theorem displayed_table
    (same : (⟨R.hall, R.cage, F, R.M.cusp, R.M.centre ∘ pr⟩ : DisplayLine V₀) =
      ⟨Q₀.J, Q₀.C, Q₀.toSeedFrames, 0, z₀⟩) (u : R.M.D.R →+* qbar) :
    ∃ d : TableLevel (R.seedMarked he h₀ hb u) Q₀.C (Q₀.G.levels b),
      d.base R.M.cusp = 0 ∧ (∀ j, d.base (R.M.centre (pr j)) = z₀ j) ∧
      (∀ j, R.M.centre (pr j) ∈ R.M.line.holes ↔ z₀ j ∈ Q₀.C.holes) ∧
      (∀ r, HEq (d.base r) r) ∧ (∀ r, HEq (d.line r) r) ∧
      (∀ r, HEq (d.read r) r) ∧ (∀ g, HEq (d.deck.symm g) g) := by
  obtain ⟨a, base, ln, read, deck⟩ := R.seed_table he h₀ hb u
  obtain ⟨d, cusp, centres, base', ln', read', deck'⟩ :=
    DisplayLine.on_line (n := b) same a (c := R.M.cusp) (z := R.M.centre ∘ pr)
      (base _) (fun _ => base _)
  refine ⟨d, cusp, centres, DisplayLine.holes same,
    fun r => (base' r).trans (heq_of_eq (base r)),
    fun r => (ln' r).trans (heq_of_eq (ln r)),
    fun r => (read' r).trans (heq_of_eq (read r)), fun g => ?_⟩
  exact (deck' g).trans (heq_of_eq ((a.deck.symm_apply_eq).mpr (deck g).symm))

end SeedLine
end SectionConjecture.LogBound.TraceCharts
end
