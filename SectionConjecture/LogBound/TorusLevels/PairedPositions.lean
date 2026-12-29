import SectionConjecture.LogBound.JointPlan.Centres.NamedOrder
import SectionConjecture.LogBound.TorusLevels.Admissible

/-!
# One position on the two original frame fibres

Trmark 188–220 and 386–404. Match the tuple on the paired lift before
either embedding is specified. Both physical seats use the original
numbering, even when a name occurs several times in a program.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.SpreadFrames

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OperandLetters TorusCharts.LevelMarkings TorusLevels.PriceSequence MarkedWires

attribute [local instance] finite ring algebra finiteModule nonzero etale

variable {U S E K : Type} [CommRing U] [IsDomain U] [CommRing S] [CommRing E]
  [Algebra S E] [Algebra U E] [Nontrivial E] [Module.Free S E] [Module.Finite S E]
  [Field K] [IsAlgClosed K] {A : Type} [Fintype A] {h d : ℕ} {k : ℝ}
  (B : SpreadFrames U h d A) (P : LiftPairing (S := S) E K)
  (delay : ℕ → ℕ) (hk : 1 < k) (i : ℕ) (ν : Request h d) (a : A)

/-- The enumeration on the original algebras at the receiving place. -/
def positions {L : Type} [Field L] (x : E →+* K) (v : K →+* L) :
    Fin (B.count P delay hk i ν a) ≃ Frames (B.F ν a) ((v.comp x).comp (algebraMap U E)) :=
  (B.send P delay hk i ν a x v).trans (pullback (B.F ν a) (v.comp x))

/-- The arc tuple paired to a common tuple by the issued order. The
geometric pairing of lifts is fixed independently of this order. -/
def pairedTuple (x : P.Γ i) :
    Frames (B.F ν a) (x.toRingHom.comp (algebraMap U E)) ≃
      Frames (B.F ν a) ((P.pair i x).toRingHom.comp (algebraMap U E)) :=
  (B.address P delay hk i ν a x.toRingHom).trans
    (B.address P delay hk i ν a (P.pair i x).toRingHom).symm

/-- Prescribe the common tuple. Its partner has the same unique ordinal
at every place. In particular the two readings do not need a simultaneous
choice of splittings in the receiving field. -/
theorem paired_position (x : P.Γ i)
    (f : Frames (B.F ν a) (x.toRingHom.comp (algebraMap U E))) :
    let g := B.pairedTuple P delay hk i ν a x f
    ∃! j : Fin (B.count P delay hk i ν a), ∀ (L : Type) [Field L] (v : K →+* L),
      B.positions P delay hk i ν a x.toRingHom v j = (fun l => (f l).map v) ∧
      B.positions P delay hk i ν a (P.pair i x).toRingHom v j = (fun l => (g l).map v) := by
  intro g
  let j := B.address P delay hk i ν a x.toRingHom f
  have same : B.address P delay hk i ν a (P.pair i x).toRingHom g = j :=
    (B.address P delay hk i ν a (P.pair i x).toRingHom).apply_symm_apply j
  refine ⟨j, fun L _ v => ⟨B.send_address P delay hk i ν a x.toRingHom f v, ?_⟩, ?_⟩
  · rw [← same]
    exact B.send_address P delay hk i ν a (P.pair i x).toRingHom g v
  · intro t ht
    apply (B.positions P delay hk i ν a x.toRingHom (RingHom.id K)).injective
    exact (ht K (RingHom.id K)).1.trans
      (B.send_address P delay hk i ν a x.toRingHom f (RingHom.id K)).symm

variable {W : MarkedWires.Systems} {D : Region} {R : Ingress W D h d}

/-- At the selected position retain the original ingress and marking.
Only the tuple of frames depends on the ordinal. -/
def issuedSeat (x : E →+* K) (v : K →+* ℂ)
    (m : MarkedFibre R (Frames (B.F ν a) ((v.comp x).comp (algebraMap U E))))
    (j : Fin (B.count P delay hk i ν a)) : Seat W D h d :=
  ⟨R, _, m, B.positions P delay hk i ν a x v j⟩

/-- The physical seat of a nominated tuple carries exactly its evaluated
mark, including the root and the common generator on a named family. -/
theorem issuedSeat_address (x : E →+* K) (v : K →+* ℂ)
    (m : MarkedFibre R (Frames (B.F ν a) ((v.comp x).comp (algebraMap U E))))
    (f : Frames (B.F ν a) (x.comp (algebraMap U E))) :
    B.issuedSeat P delay hk i ν a x v m (B.address P delay hk i ν a x f) =
      ⟨R, _, m, fun l => (f l).map v⟩ :=
  congrArg (fun ω => Seat.mk R _ m ω) (B.send_address P delay hk i ν a x f v)

end SectionConjecture.LogBound.JointPlan.Centres.SpreadFrames
