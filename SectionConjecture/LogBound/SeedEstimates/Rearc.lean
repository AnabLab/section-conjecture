import OAI.AlgebraicGeometry.ZilberPink.Transport.TensorVariation.TensorExcitation
import SectionConjecture.LogBound.SeedEstimates.TupleDisk
import SectionConjecture.LogBound.SeedEstimates.CompositeSystem

/-!
# Changing the arcs keeps the tensor frame

Trmark 155–220. The tuple of arcs is evaluated at a moved mark.
The horizontal data, local system and integral structure are the
ones fixed on the ordered model before that evaluation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Transport Tangent
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups Matrix FormalFlags
open SectionConjecture.LogBound.LegendreBlock

variable {O U : VariationTuple} {I J : Type} [DecidableEq I] [Fintype I]
    [DecidableEq J] [Fintype J]

/-- Transport the presentation itself, without changing basis. -/
def onArcs (V : TensorPresentation O I) (a : ∀ j, Arc (O.B j)) :
    TensorPresentation (withArcs O a) I where
  B := V.B
  F := V.F
  tr := V.tr
  shift := V.shift
  continuous_tr := V.continuous_tr
  tr_then := V.tr_then
  tr_sail := V.tr_sail
  tr_shift := V.tr_shift
  isom := V.isom
  flag := V.flag
  positive := V.positive
  horizontal := V.horizontal

theorem onArcs_system (V : TensorPresentation O I) (a : ∀ j, Arc (O.B j))
    {H : Hall} (f : ∀ j, Pass H (O.U j)) :
    compositeSystem (onArcs V a) f = compositeSystem V f := rfl

/-- Indexed by the original two subexpressions, including repetitions. -/
def sumArcs (O U : VariationTuple) (a : ∀ j, Arc (O.B j)) (b : ∀ j, Arc (U.B j)) :
    ∀ i, Arc ((O.join U).B i)
  | .inl i => a i
  | .inr i => b i

variable [Tangent.Current] {V : TensorPresentation O I} {W : TensorPresentation U J}

/-- Transfer a ray from the evaluated presentation to the fixed one.
Use the same lift to compare both the flag and the entire transport.
This stronger relation composes through tensor products. -/
structure ReadsOn {P : VariationTuple} (V : TensorPresentation O I) (a : ∀ j, Arc (O.B j))
    (X : TensorPresentation P I) : Prop where
  pairing : X.B = V.B
  flags : ∀ {φ s τ} (l : P.RayLift φ s τ),
    ∃ r : (withArcs O a).RayLift φ s τ, X.F l.mark = V.F r.mark ∧ X.tr l.route = V.tr r.route

namespace ReadsOn

variable {a : ∀ j, Arc (O.B j)} {b : ∀ j, Arc (U.B j)}
    {P Q : VariationTuple} {X : TensorPresentation P I} {Y : TensorPresentation Q J}

theorem hit (h : ReadsOn V a X) {φ : ℂ →+* ℂ} {s τ : ℂ} {x : Smooth I}
    (k : X.Hit φ s τ x) : (onArcs V a).Hit φ s τ x := by
  obtain ⟨l, rfl⟩ := k
  obtain ⟨r, flag, route⟩ := h.flags l
  exact ⟨r, Smooth.ext flag h.pairing (congrArg VariationTuple.padic route)⟩

theorem dual (h : ReadsOn V a X) : ReadsOn V.dual a X.dual := by
  refine ⟨?_, ?_⟩
  · simp only [TensorPresentation.dual, h.pairing]
  intro φ s τ l
  obtain ⟨r, flag, route⟩ := h.flags l
  refine ⟨r, ?_, ?_⟩ <;> simp only [TensorPresentation.dual, flag, route]

theorem tensor (h : ReadsOn V a X) (k : ReadsOn W b Y) :
    ReadsOn (V.tensor W) (sumArcs O U a b) (X.tensor Y) := by
  refine ⟨?_, ?_⟩
  · simp only [TensorPresentation.tensor, h.pairing, k.pairing]
  intro φ s τ l
  let p : P.RayLift φ s τ := fun j => l (.inl j)
  let q : Q.RayLift φ s τ := fun j => l (.inr j)
  obtain ⟨r, f, t⟩ := h.flags p
  obtain ⟨r', f', t'⟩ := k.flags q
  let z : (withArcs (O.join U) (sumArcs O U a b)).RayLift φ s τ
    | .inl j => r j
    | .inr j => r' j
  refine ⟨z, ?_, ?_⟩
  · change ModuleFlag.tensor (X.F p.mark) (Y.F q.mark) =
      ModuleFlag.tensor (V.F r.mark) (W.F r'.mark)
    rw [f, f']
  · change glTens (X.tr p.route, Y.tr q.route) = glTens (V.tr r.route, W.tr r'.route)
    rw [t, t']

theorem same (V : TensorPresentation O I) : ReadsOn V O.a V :=
  ⟨rfl, fun l => ⟨l, rfl, rfl⟩⟩

theorem side {F : SeedFamily I} {d : ℕ} (r : F.Ready d) (x y : Arc F.B) :
    ReadsOn (r.side x) (fun _ => y) (r.side y) :=
  ⟨rfl, fun l => ⟨l, rfl, rfl⟩⟩

theorem pair {F : SeedFamily I} {d : ℕ} (r : F.Ready d) (x y x' y' : Arc F.B) :
    ReadsOn (r.front x y) (sumArcs (F.limb x) (F.limb y) (fun _ => x') (fun _ => y'))
      (r.front x' y') :=
  (side r x x').tensor (side r y y').dual

end ReadsOn

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
