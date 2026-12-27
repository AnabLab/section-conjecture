import SectionConjecture.LogBound.JointPlan.Centres.IssuedFrames
import SectionConjecture.LogBound.TorusCharts.JointDegree

/-!
# One order for the actual level covers at both centres

Trmark 188–220 and trchoice 235–255. Count over the fixed integral
spread. A finite étale algebra can be merely locally free there, and the
translated base can be disconnected. Number its sections in the original
fibre and then evaluate that order at every embedding.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence PeriodBounds TorusCharts TorusCharts.LevelMarkings
open OperandLetters
open scoped TensorProduct

/-- A family before translation. The indices are names, so repeated
visits in different operands use a single frame. -/
structure SpreadFrames (U : Type) [CommRing U] (h d : ℕ) (A : Type) where
  J : Request h d → A → Type
  [finite : ∀ ν a, Fintype (J ν a)]
  F : ∀ ν a, J ν a → Type
  [ring : ∀ ν a j, CommRing (F ν a j)]
  [algebra : ∀ ν a j, Algebra U (F ν a j)]
  [finiteModule : ∀ ν a j, Module.Finite U (F ν a j)]
  [nonzero : ∀ ν a j, Nontrivial (F ν a j)]
  [etale : ∀ ν a j, Algebra.Etale U (F ν a j)]
  five : Request h d → A → Five

namespace SpreadFrames

attribute [local instance] finite ring algebra finiteModule nonzero etale

variable {U S E K L : Type} [CommRing U] [IsDomain U] [CommRing S] [CommRing E]
    [Algebra S E] [Algebra U E] [Nontrivial E] [Module.Free S E]
    [Module.Finite S E]
    [Field K] [IsAlgClosed K] [Field L]
    {h d : ℕ} {A : Type} [Fintype A] {k : ℝ}
    (B : SpreadFrames U h d A) (P : LiftPairing (S := S) E K)
    (delay : ℕ → ℕ) (hk : 1 < k) (i : ℕ) (ν : Request h d) (a : A)

open LiftPairing
attribute [local instance] fibreFintype fibreNonempty

/-- The counts used to issue the actual requests. -/
def table (lifts : ℕ+) : FibreTable h d A where
  five := B.five
  lifts := lifts
  degree ν a := LevelMarkings.degree U (B.F ν a)

/-- The number in each half, read back from the issued product. -/
def count : ℕ+ :=
  (B.table ⟨Module.finrank S E, degree_pos (P.common i)⟩).copies delay hk ν a

/-- The full pullback of the frame choices at a geometric lift. -/
abbrev Fibre (x : E →+* K) := Frames (fun j => E ⊗[U] B.F ν a j) x

/-- One numbering over each original lift, independent of the place. -/
def order (x : E →+* K) : Fin (B.count P delay hk i ν a) ≃ B.Fibre ν a x :=
  let t := B.table ⟨Module.finrank S E, degree_pos (P.common i)⟩
  (t.order delay hk ν a (Equiv.refl (E →+* K))
    (B.Fibre ν a) (fun y => card_after_pullback (B.F ν a) y)).frame x

/-- All geometric points have already split at the original place.
Thus even a further place with nonclosed target has exactly this list. -/
def changePlace (x : E →+* K) (v : K →+* L) :
    B.Fibre ν a x ≃ B.Fibre ν a (v.comp x) := by
  refine Equiv.ofBijective (fun f l => (f l).map v) ⟨?_, ?_⟩
  · intro f g h
    exact funext fun l => Sol.ext fun z => v.injective (DFunLike.congr_fun (congrFun h l) z)
  · intro g
    let j := algebraMap L (AlgebraicClosure L)
    obtain ⟨f, hf⟩ := (atPlace (B.F ν a) x (j.comp v)).surjective (fun l => (g l).map j)
    refine ⟨f, funext fun l => Sol.ext fun z => j.injective ?_⟩
    exact DFunLike.congr_fun (congrFun hf l) z

/-- Enumerate all assignments, including at the new place. -/
def send (x : E →+* K) (v : K →+* L) :
    Fin (B.count P delay hk i ν a) ≃ B.Fibre ν a (v.comp x) :=
  (B.order P delay hk i ν a x).trans (B.changePlace ν a x v)

/-- Evaluation on the unpulled frame algebras commutes with the
enumeration. This includes every torus, system and path vertex. -/
theorem send_apply (x : E →+* K) (v : K →+* L)
    (j : Fin (B.count P delay hk i ν a)) (l : B.J ν a) (z : B.F ν a l) :
    pullback (B.F ν a) (v.comp x) (B.send P delay hk i ν a x v j) l z =
      v (pullback (B.F ν a) x (B.order P delay hk i ν a x j) l z) := rfl

/-- Every issued mark has the same underlying lift on both sides,
and each of the two full geometric fibres is enumerated exactly once. -/
theorem paired (x : P.Γ i) (j : Fin (B.count P delay hk i ν a)) :
    let u := x.toRingHom
    let w := (P.pair i x).toRingHom
    ∃ (b : Frames (B.F ν a) (u.comp (algebraMap U E)))
      (c : Frames (B.F ν a) (w.comp (algebraMap U E))),
      ∀ (v : K →+* L) (l : B.J ν a) (z : B.F ν a l),
        B.send P delay hk i ν a u v j l (1 ⊗ₜ[U] z) = v (b l z) ∧
        B.send P delay hk i ν a w v j l (1 ⊗ₜ[U] z) = v (c l z) := by
  intro u w
  exact ⟨pullback _ u (B.order P delay hk i ν a u j),
    pullback _ w (B.order P delay hk i ν a w j), fun _ _ _ => ⟨rfl, rfl⟩⟩

end SpreadFrames
end SectionConjecture.LogBound.JointPlan.Centres
