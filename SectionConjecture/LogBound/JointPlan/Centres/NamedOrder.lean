import SectionConjecture.LogBound.MarkedCharts.LevelFactors
import SectionConjecture.LogBound.JointPlan.Centres.SpreadFrames

/-!
# Issuing the system and coordinate factors

Trmark 188–220 and 386–404. Locate a nominated tuple in the full
geometric order before choosing an embedding. At every place, the
entry at this address is exactly the image of the original tuple.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.SpreadFrames

open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OperandLetters MarkedCharts.LevelFactors TorusCharts.LevelMarkings

variable {U A : Type} [CommRing U] [IsDomain U] {h d : ℕ}

/-- A system frame for each name, one common generator, and a root
for each nonvanishing coordinate of the fixed diagram. -/
def named {N I : Type} [Fintype N] [Fintype I] {ι : N → Type}
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (x : U →+* ℂ) (h₂ : IsUnit (2 : U)) (b : Request h d → A → ℕ)
    (F : ∀ ν a n, Torsor U (GL (ι n) (ZMod (2 ^ (b ν a + 1)))))
    (u : Request h d → A → I → Uˣ) (five : Request h d → A → Five) :
    SpreadFrames U h d A where
  J _ _ := N ⊕ Option I
  F ν a := family (F ν a) (u ν a)
  nonzero ν a := MarkedCharts.LevelFactors.nonzero (F ν a) (u ν a) x
  etale ν a := MarkedCharts.LevelFactors.etale (F ν a) (u ν a) h₂
  five := five

attribute [local instance] finite ring algebra finiteModule nonzero etale

variable {S E K L : Type} [CommRing S] [CommRing E] [Algebra S E] [Algebra U E]
    [Nontrivial E] [Module.Free S E] [Module.Finite S E] [Field K] [IsAlgClosed K]
    [Field L] [Fintype A] {k : ℝ}
    (B : SpreadFrames U h d A) (P : LiftPairing (S := S) E K)
    (delay : ℕ → ℕ) (hk : 1 < k) (i : ℕ) (ν : Request h d) (a : A)
    (x : E →+* K)

/-- The nominated tuple on the original covers has a unique address. -/
def address :
    Frames (B.F ν a) (x.comp (algebraMap U E)) ≃ Fin (B.count P delay hk i ν a) :=
  (pullback (B.F ν a) x).symm.trans (B.order P delay hk i ν a x).symm

/-- In particular, take the algebraic tuple `LevelFactors.nominate`
and continue the right hand side by `LevelFactors.nominated`. -/
theorem send_address (f : Frames (B.F ν a) (x.comp (algebraMap U E))) (v : K →+* L) :
    pullback (B.F ν a) (v.comp x)
      (B.send P delay hk i ν a x v (B.address P delay hk i ν a x f)) =
        fun j => (f j).map v := by
  funext j
  apply Sol.ext
  intro z
  rw [send_apply]
  unfold address
  rw [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

end SectionConjecture.LogBound.JointPlan.Centres.SpreadFrames
