module

public import SectionConjecture.LogBound.MovingGates.ArchTransfer
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Comparison
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.TaylorVariation

/-!
# Reading an entire script at a pair of arguments

Use one matrix unit over the product for each permitted leaf. The two
projections of its script denotation then have the required traces,
including the inverse. Both use the same recipe depth.
-/

set_option autoImplicit false

@[expose] public noncomputable section
namespace SectionConjecture.LogBound.MovingGates.ArchTransfer

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds CompositeHeights VolumeComparison
open Schanuel Presentation Matrix Filter Jet
open FourierGates

variable {ι : Type} {X : Reg ι} {P : Leaves (ℂ × ℂ)} {L : ℕ}
    {p q : Port Bool ℂ .arch}

/-- Both evaluations of a gate are projections of the same unit. -/
def Paired (P : Leaves (ℂ × ℂ)) (L : ℕ) (p q : Port Bool ℂ .arch)
    {Y : Type} [Fintype Y] [DecidableEq Y] (A : Air Bool ℂ Y) : Prop :=
  ∃ U : GL Y (ℂ × ℂ), Splice P L U ∧
    p.Traces A (GeneralLinearGroup.map (RingHom.fst ℂ ℂ) U) ∧
    q.Traces A (GeneralLinearGroup.map (RingHom.snd ℂ ℂ) U)

/-- The two evaluation maps commute with every operation of the script. -/
theorem paired_denote (s : Script (Fleet Bool ℂ) X) (i : ι)
    (h : s.All fun _ a => Paired P L p q (a i)) :
    Paired P (L + s.depth) p q (s.fleet i) := by
  classical
  have pick (Y : Reg ι) (a : Fleet Bool ℂ Y) :
      ∃ U : GL (Y i) (ℂ × ℂ), Paired P L p q (a i) →
        Splice P L U ∧ p.Traces (a i) (GeneralLinearGroup.map (RingHom.fst ℂ ℂ) U) ∧
          q.Traces (a i) (GeneralLinearGroup.map (RingHom.snd ℂ ℂ) U) := by
    by_cases e : Paired P L p q (a i)
    · exact ⟨e.choose, fun _ => e.choose_spec⟩
    exact ⟨1, fun u => (e u).elim⟩
  choose u hu using pick
  refine ⟨s.denote i u, Jet.splice_denote u s (h.imp fun Y a ha => (hu Y a ha).1), ?_, ?_⟩
  · rw [s.map_denote]
    exact Script.traces_denote (a := fun _ a => a i) (h.imp fun Y a ha => (hu Y a ha).2.1)
  · rw [s.map_denote]
    exact Script.traces_denote (a := fun _ a => a i) (h.imp fun Y a ha => (hu Y a ha).2.2)

variable {ℓ : PrescribedBranch ℂ} {F : Pod ι} {κ : Type} {S : κ → ℝ}
    {Q : κ → ∀ X : Reg ι, Fleet Bool ℂ X → Prop}

local notation "idC" => RingHom.id ℂ

/-- Identify the two matrix projections with the actual actions on
the cloud, including the inverse at the first argument. -/
theorem paired_action (rate : UniformRate F idC ℓ S Q) {j : κ}
    (s : Script (Fleet Bool ℂ) X) (hs : s.All (Q j)) (u v : ι → Spin)
    (L : ℕ) (P : ι → Leaves (ℂ × ℂ))
    (leaves : ∀ Y a, Q j Y a → ∀ᶠ i in F.b.U,
      Paired (P i) L (ℓ.port idC (u i)) (ℓ.port idC (v i)) (a i)) :
    ∀ᶠ i in F.b.U, ∃ U : GL (X i) (ℂ × ℂ),
      Splice (P i) (L + s.depth) U ∧
      U⁻¹.val.map (RingHom.fst ℂ ℂ) = (s.eval (ℓ.play F.b idC u)).back i ∧
      U.val.map (RingHom.snd ℂ ℂ) = (s.eval (ℓ.play F.b idC v)).mat i := by
  obtain ⟨C,_,rates⟩ := rate
  have trace (w : ι → Spin) := Script.eventually_traces_pilot (s := s) (m := F.b.arch)
    (p := fun i => ℓ.port idC (w i)) (c := C * S j)
    (hs.imp fun Y a ha => (rates j Y a ha).mono fun _ h => h _)
  filter_upwards [Script.eventually_all.mpr (hs.imp leaves), trace u, trace v] with i hi hu hv
  obtain ⟨U,hU,h₁,h₂⟩ := paired_denote s i hi
  exact ⟨U,hU,h₁.2.2.trans hu.2.2.symm,h₂.2.1.trans hv.2.1.symm⟩

end SectionConjecture.LogBound.MovingGates.ArchTransfer
