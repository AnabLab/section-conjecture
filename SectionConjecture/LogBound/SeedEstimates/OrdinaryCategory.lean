import SectionConjecture.LogBound.SeedEstimates.MovingDiagram
import SectionConjecture.LogBound.SeedEstimates.OrdinaryMaps

/-!
# Ordinary objects of the paired construction

Step 4 of #2721 (trperiod 1129–1155). Use a directed family P,
intended to be the principal refinements of one initial spread,
with fraction field K inside ℂ. Each finite diagram has its own open. The final objects are ordinary
panels, including plain quotients. A finite Laurent construction can have
intermediate vertices with nonzero logarithm. Each witnessed arrow has
one rational matrix over all returns on the chosen refinement.

This specifies the target of the category construction. The input
predicate will impose the chart and estimate conditions at every fuel
occurrence. Its stability under refinement and the seed operations, the
category laws and the realization of the actual generators remain to prove.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport
open scoped LaurentSeries

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
  {I J : Type} [DecidableEq I] [Fintype I]
  [DecidableEq J] [Fintype J]

variable [Tangent.Current]

/-- A condition on the supplied pair, kept on every occurrence in order. -/
abbrev Inputs (P : Desk K → Prop) :=
  ∀ D : Subtype P, Input D.1.A (EmbeddingReturn D.1) → Prop

/-- This root uses the zero logarithm of the pulled panel. No such
restriction is imposed on the intermediate vertices of the plan. -/
def Realizes (ok : Inputs P) (X : Object P I) (F : ModuleFlag K⸨X⸩ I) : Prop :=
  F.Good ∧ ∃ (D : Subtype P) (h : X.D ≤ D)
    (Y : ∀ (L : Type) [Field L], (D.1.A →+* L) → ModuleFlag L⸨X⸩ I)
    (d : Plan (fun p : EmbeddingReturn D.1 => D.1.eval p.y) (FI.of I)
      (fun p => p.shot (X.atDesk h)) Y) (W : ModuleFlag ℚ I),
    Y K D.1.val = F ∧ d.Strict W ∧ ∀ s ∈ d.inputs, ok D s

/-- Stage.GenK keeps specialization separate from central restrictions
and quotients. Stage.GenL also allows the pre-specialization operations. -/
def stage [IsDirectedOrder (Subtype P)] (ok : Inputs P) : FormalFlags.Stage K where
  Obj := Object P
  plus := Object.plus
  Map := Object.Map
  Seed := Realizes ok

/-- Interface to the forcing theorem. Structural comparisons keep the
original coordinates on the common desk. In particular, no equality
between an arbitrary chosen refinement and this desk is needed. -/
structure Model [IsDirectedOrder (Subtype P)] (ok : Inputs P) where
  C : FlagCategory.{1} K
  obj {I : Type} [DecidableEq I] [Fintype I] : Object P I ≃ C.Obj I
  maps {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    (X : Object P I) (Y : Object P J) (M : Matrix J I K) :
    C.Map (obj X) (obj Y) M ↔ X.Map Y M
  laurent {I : Type} [DecidableEq I] [Fintype I] (X : Object P I)
    (F : ModuleFlag K⸨X⸩ I) : C.LR (obj X) F ↔ Realizes ok X F
  central {I : Type} [DecidableEq I] [Fintype I] (X : Object P I)
    (F : ModuleFlag K I) : C.CR (obj X) F ↔ (stage ok).GenK X F
  unit (D : Subtype P) : C.Map C.unit (obj ⟨D, Panel.tate 2 D.1 0⟩) 1
  sum {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    (D : Subtype P) (X : Panel 2 D.1 I) (Y : Panel 2 D.1 J) :
    C.Map (C.sum (obj ⟨D,X⟩) (obj ⟨D,Y⟩)) (obj ⟨D, X.sum Y⟩) 1
  tensor {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    (D : Subtype P) (X : Panel 2 D.1 I) (Y : Panel 2 D.1 J) :
    C.Map (C.tensor (obj ⟨D,X⟩) (obj ⟨D,Y⟩)) (obj ⟨D, X.tensor Y⟩) 1
  dual {I : Type} [DecidableEq I] [Fintype I] (D : Subtype P) (X : Panel 2 D.1 I) :
    C.Map (C.dual (obj ⟨D,X⟩)) (obj ⟨D, X.dual⟩) 1

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
