import SectionConjecture.LogBound.MarkedWindows.LiftOrder

/-!
# Recovering the two permutations on full receiver lists

The receiver matching of `manuscript/trlist.tex` lines 45–63, 87–94 and
`blueprint/Proof-PrescribedRows.md` §§8.1–8.2, on the full lists before any bad lift is
discarded. Two enumerations of the sections, compatible with forgetting the markings, determine
the matching `m` of the lifts and the permutations `σ` of the markings over each lift. Keeping
the window unchanged then forces exactly `LeafRows.receiverPerm A m σ`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedWindows.LeafRows

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Nonstandard Grid ValuedLattice
open Flags DigitBlocks ScalarCopy Ranks Realization MarkedWires ShortTranslations
open FlagChanges PadicSchanuel RegisterMatch JointFlags NominatedFrames TorusCovariance
open TerminalFrames LocalWeights EndpointFlags
open scoped Classical

attribute [local instance] Lifts.finite

variable {h d : ℕ} {K : Region} {Z : Systems} {S : Polylogarithm.Shape}
    {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}
    [HasFullValueGroup] [OperatorBounds]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}
    {D : Lifts h d} {i₀ : ℕ} {P : ℕ} [NeZero P] {β : ChargeScale ℕ}
    {s : ℕ → Schanuel.Presentation.Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)} {X : Type} [PseudoMetricSpace X]
    {R : Ingress Z K h d} {n l : ℕ} {τ : ℕ → ℕ} {L : Type}
    (F : LeafRows D i₀ b K C i P β s p X R n l τ L)

def fullMatchingGoal {J Sec Mark : Type}
    (A : Fin (F.M * P) ≃ (J × Fin F.c) × Fin P)
    (f : D.Γ i₀ ≃ Sec) (g : J ≃ Sec)
    (e : D.Γ i₀ × Fin F.c ≃ Mark) (a : J × Fin F.c ≃ Mark)
    (base : Mark → Sec) : Prop :=
  (∀ x, base (e x) = f x.1) →
  (∀ x, base (a x) = g x.1) →
  ∃ (m : D.Γ i₀ ≃ J) (σ : D.Γ i₀ → Equiv.Perm (Fin F.c)),
    (∀ x, g (m x) = f x) ∧
    (∀ x, a ((m.prodShear σ) x) = e x) ∧
    ∀ ρ : Equiv.Perm (Fin (F.M * P)), ρ = F.receiverPerm A m σ ↔
      ∀ z, a (A (ρ z)).1 = e (F.labels z).1 ∧ (A (ρ z)).2 = (F.labels z).2

/-- The matching of the full lists: `m` matches the two enumerations of the sections, and over
each lift `σ` matches the markings. Any permutation that carries markings to markings and keeps
the window is `receiverPerm A m σ`. -/
theorem full_matching {J Sec Mark : Type}
    (A : Fin (F.M * P) ≃ (J × Fin F.c) × Fin P)
    (f : D.Γ i₀ ≃ Sec) (g : J ≃ Sec)
    (e : D.Γ i₀ × Fin F.c ≃ Mark) (a : J × Fin F.c ≃ Mark)
    (base : Mark → Sec) : F.fullMatchingGoal A f g e a base := by
  intro he ha
  let m : D.Γ i₀ ≃ J := f.trans g.symm
  let φ := e.trans a.symm
  -- The matching of markings lies over the matching of the lifts.
  have hφ (x : D.Γ i₀ × Fin F.c) : (φ x).1 = m x.1 := by
    have hg : g (φ x).1 = f x.1 := by
      rw [← ha (φ x), ← he x]
      simp [φ]
    simp [m, ← hg]
  have inj (x : D.Γ i₀) : Function.Injective fun k => (φ (x, k)).2 := by
    intro k k' hk
    have h : φ (x, k) = φ (x, k') := Prod.ext (by rw [hφ, hφ]) hk
    simpa using φ.injective h
  let σ (x : D.Γ i₀) : Equiv.Perm (Fin F.c) :=
    Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (inj x))
  have hs (x : D.Γ i₀ × Fin F.c) : (m.prodShear σ) x = φ x :=
    Prod.ext (by simp [hφ]) (by simp [σ])
  have hmark (x : D.Γ i₀ × Fin F.c) : a ((m.prodShear σ) x) = e x := by
    simp [hs, φ]
  refine ⟨m, σ, fun x => by simp [m], hmark, fun ρ => ⟨?_, fun hρ => ?_⟩⟩
  · rintro rfl z
    rw [receiverPerm, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact ⟨hmark _, rfl⟩
  · refine Equiv.ext fun z => A.injective ?_
    rw [receiverPerm, Equiv.trans_apply, Equiv.apply_symm_apply]
    refine Prod.ext (a.injective ?_) (hρ z).2
    rw [(hρ z).1]
    exact (hmark _).symm

end SectionConjecture.LogBound.MarkedWindows.LeafRows
