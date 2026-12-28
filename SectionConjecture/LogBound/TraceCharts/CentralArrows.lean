import SectionConjecture.LogBound.TraceCharts.ActualDesks

/-!
# Central arrows of the H diagram

oai-miner #518356 and #3672 (comment 8157434443), [M] 4964–4985: the only maps between
systems in the H diagram are central identifications. Each one is read on the product of the
frame torsors of its two endpoints over their common desk, each endpoint in its own factor.
The consumers read them only as the cleared plan matrix modulo `2 ^ K` in the two endpoint
frames (worker-1 #521166: `PlanGraph.graph`, `copZ K` on both copies, `copZ_eq` after `dropZ K`).

* `CentralArrow v₁ v₂`: the input. A matrix of the arrow in the frames at `v₁` and `v₂`, read
  on the actual desk (`SeedLines.actualDesk`), constant along its étale loops (the arrow is
  horizontal over the desk), and changed by the changes of frame at the two endpoints
  (`PairDesk.deck`) as `act` prescribes. The last property is what `FibreOrbit` needs.
* `ReadIncidence.ofCentralArrow`: the incidence of kind `systemMap`. A change of frames `g`
  acts by `A ↦ (g v₂)⁻¹ * A * g v₁`, reduced to `2 ^ K`. By `JointDiagram.ofIncidences_readable`
  it is readable.

The residue lattice enters only through these arrows (saturation before reduction is a
property of the matrix, not a separate reading). The intermediate quotients of the output
lie on the fixed wires and need no incidence.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)
variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [Nontrivial (C.P.Cover B.ring)]

/-- **A central arrow of the H diagram** from the system at `v₁` to the system at `v₂`. Its
matrix modulo `2 ^ K` in the two frames, read on the actual desk of the two vertices. It is
constant along the étale loops of the desk: the arrow is horizontal. -/
structure CentralArrow (v₁ v₂ : Σ t, J t) where
  /-- The precision at which the consumers read the arrow. -/
  K : ℕ
  le₁ : K ≤ levels v₁.1
  le₂ : K ≤ levels v₂.1
  /-- The base point of the desk where the matrix is given. -/
  base : (EtSite (Sp (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀)).pt
  /-- The matrix of the arrow in the frames of its two endpoints. -/
  matrix : Sol base.rv (a.actualDesk F levels e₀ he₀ v₁ v₂).Alg →
    Matrix (F v₂.1).I (F v₁.1).I (ZMod (2 ^ K))
  /-- The arrow is horizontal over the desk. -/
  horizontal : ∀ (g : EtPath base base) x, matrix (g.trSol x) = matrix x
  /-- Changing the frames at the two endpoints changes the matrix accordingly. This gives
  `FibreOrbit` (section-worker-3, #5031) for the incidence. -/
  equivariant : ∀ (g₁ : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1)))
    (g₂ : GL (F v₂.1).I (ZMod (2 ^ levels v₂.1))) x,
    matrix (x.comp ((a.actualDesk F levels e₀ he₀ v₁ v₂).deck g₁ g₂)) =
      (reduce le₂ g₂⁻¹).val * matrix x * (reduce le₁ g₁).val

variable {a F levels e₀ he₀}

variable (a F levels e₀ he₀) in
/-- **The incidence of a central arrow.** A change of the frames at the two endpoints acts on
the matrix by `A ↦ (g v₂)⁻¹ * A * g v₁` at the precision of the arrow. -/
def ReadIncidence.ofCentralArrow {v₁ v₂ : Σ t, J t}
    (A : a.CentralArrow F levels e₀ he₀ v₁ v₂) : a.ReadIncidence F levels e₀ he₀ :=
  ReadIncidence.ofPair (a.actualDesk F levels e₀ he₀ v₁ v₂) .systemMap A.base
    A.matrix A.horizontal fun g₁ g₂ M => (reduce A.le₂ g₂⁻¹).val * M * (reduce A.le₁ g₁).val

end SeedLines
end SectionConjecture.LogBound.TraceCharts
