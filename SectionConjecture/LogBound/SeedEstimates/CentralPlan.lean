import SectionConjecture.LogBound.SeedEstimates.LivePlan
import SectionConjecture.LogBound.SeedEstimates.OrdinaryImages

/-!
# Post-specialization operations on the common desk

For #2721, trperiod 1129–1157 and trmark 7–19. Extract an ordered
Laurent plan before specialization and actual panel arrows after it.
The index of each central constructor records the output flag. Images
and inverse images are applied only to the already specialized result.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Filter
open scoped LaurentSeries

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}

/-- Each specialization leaf includes its Laurent plan. The sum index
concatenates the actual occurrences. A central arrow keeps its rational
Betti matrix along with the de Rham matrix on the same refinement. -/
inductive CentralPlan (ok : Inputs P) (D : Subtype P) :
    ∀ {I : Type} [DecidableEq I] [Fintype I],
      Panel 2 D.1 I → ModuleFlag K I → LivePlan ok D → Type 1
  | sp {I : Type} [DecidableEq I] [Fintype I] (X : Panel 2 D.1 I)
      {F : ∀ (L : Type) [Field L], (D.1.A →+* L) → ModuleFlag L⸨X⸩ I}
      (t : Plan (fun p : EmbeddingReturn D.1 => D.1.eval p.y) (FI.of I)
        (fun p => p.shot X) F)
      (W : ModuleFlag ℚ I) (strict : t.Strict W) (a : ∀ s ∈ t.inputs, ok D s) :
      CentralPlan ok D X (F K D.1.val).sp (.leaf X t W strict a)
  | plus {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
      {X : Panel 2 D.1 I} {Y : Panel 2 D.1 J} {F G s t}
      (lhs : CentralPlan ok D X F s) (rhs : CentralPlan ok D Y G t) :
      CentralPlan ok D (X.sum Y) (F.plus G) (s.join t)
  | comap {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
      {X : Panel 2 D.1 I} {Y : Panel 2 D.1 J} {G t}
      (u : X.Map Y) (mono : Function.Injective (u.dR.map D.1.val).mulVec)
      (child : CentralPlan ok D Y G t) :
      CentralPlan ok D X (G.comap (u.dR.map D.1.val)) t
  | map {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
      {X : Panel 2 D.1 I} {Y : Panel 2 D.1 J} {F t}
      (u : X.Map Y) (epi : Function.Surjective (u.dR.map D.1.val).mulVec)
      (child : CentralPlan ok D X F t) :
      CentralPlan ok D Y (F.map (u.dR.map D.1.val)) t

variable [IsDirectedOrder (Subtype P)] {ok : Inputs P}
    {I : Type} [DecidableEq I] [Fintype I]

/-- Every sufficiently refined desk works for the whole central
calculation. The choice of a desk is made before taking any scales. -/
def Spreads (ok : Inputs P) (X : Object P I) (F : ModuleFlag K I) : Prop :=
  ∀ᶠ D in atTop, ∃ (i : X.D ≤ D) (t : LivePlan ok D),
    Nonempty (CentralPlan ok D (X.atDesk i) F t)

/-- Extract the plans from the actual central constructors of the
forcing category, retaining maps and their order after specialization. -/
theorem Model.spreads (M : Model ok) (stable : ok.Stable)
    {X : Object P I} {F : ModuleFlag K I} (h : M.C.CR (M.obj X) F) :
    Spreads ok X F := by
  have laurent {J : Type} [DecidableEq J] [Fintype J] {Y : Object P J}
      {G : ModuleFlag K⸨X⸩ J} (g : (stage ok).GenL Y G) : Realizes ok Y G := by
    exact Stage.GenL.rec (C := stage ok)
      (motive := @fun _ _ _ Y G _ => Realizes ok Y G)
      (fun seed => seed)
      (fun _ _ left right => Realizes.plus left stable right)
      (fun a inj _ child => Realizes.comap child stable a inj)
      (fun a surj _ child => Realizes.map child stable a surj) g
  refine Stage.GenK.rec (C := stage ok) (motive := @fun _ _ _ Y G _ => Spreads ok Y G)
    ?_ ?_ ?_ ?_ ((M.central X F).mp h)
  · intro _ _ _ Y G g
    unfold Spreads
    filter_upwards [(laurent g).eventually stable] with D r
    obtain ⟨_, i, L, t, W, eq, strict, inputs⟩ := r
    refine ⟨i, .leaf _ t W strict inputs, ?_⟩
    rw [← eq]
    exact ⟨.sp _ t W strict inputs⟩
  · intro _ _ _ _ _ _ X Y F G _ _ a b
    unfold Spreads at a b ⊢
    filter_upwards [a, b, eventually_ge_atTop (X.plus Y).D] with D A B k
    obtain ⟨i, s, ⟨l⟩⟩ := A
    obtain ⟨j, t, ⟨r⟩⟩ := B
    refine ⟨k, s.join t, ?_⟩
    change Nonempty (CentralPlan ok D ((X.plus Y).atDesk k) (F.plus G) (s.join t))
    rw [X.atDesk_plus Y i j k]
    exact ⟨.plus l r⟩
  · intro _ _ _ _ _ _ X Y f G u inj _ ih
    unfold Spreads at ih ⊢
    filter_upwards [ih, Object.Map.eventually u] with D A B
    obtain ⟨_, s, ⟨g⟩⟩ := A
    obtain ⟨i, _, v, eq⟩ := B
    refine ⟨i, s, ?_⟩
    rw [← eq]
    exact ⟨.comap v (by rwa [eq]) g⟩
  · intro _ _ _ _ _ _ X Y f F u surj _ ih
    unfold Spreads at ih ⊢
    filter_upwards [ih, Object.Map.eventually u] with D A B
    obtain ⟨_, s, ⟨g⟩⟩ := A
    obtain ⟨_, j, v, eq⟩ := B
    refine ⟨j, s, ?_⟩
    rw [← eq]
    exact ⟨.map v (by rwa [eq]) g⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
