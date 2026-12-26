import SectionConjecture.LogBound.LeafLinks.Letters
import SectionConjecture.LogBound.LeafLinks.Row

/-!
# The two sampled trees on the physical chart at infinity

Trmean 53–58 and 74–88. Addendum W1 and W5. Keep the same phase,
reference inputs and tray through the Fourier change and the shears.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open Filter Topology OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open FinitePanels PassiveWindows ArchProducts PlacementMean Schanuel.Pairing
open scoped Alphabet Classical

local instance : InterpolationSystem := recovery.sky

variable {P d n : ℕ} {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {p : Factors c} {z : UnitAddTorus (Fin d)} {I R : Type} {E : SignalTerms.Tree (I ⊕ R)}
    {J K : Type} [Field K] [Fintype J] {Y : c.ι → Type}
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {units : (I ⊕ R) → ∀ i, (Matrix (Y i) (Y i) (Puiseux J K))ˣ}
    {port : Circle → Port J K .arch}
    (S : Factors.SampledLeaves p z E Y units port)

attribute [local instance] WindowErrors.Arch.nonzero
variable [NeZero P] {g : I ⊕ R → ℕ} (f : ∀ l, Fin (g l) → unitInterval)
    (G : GHZ.System c.F.W) (t : ℝ)
    {m : ℕ} (v : Roots d m) (j : Fin m) {F : Type} [Field F]
    (ℓ : PrescribedBranch F) (σ : F →+* ℂ)
    (s : I → LeafColumns.Source c.F c.X) (y : R → Hall c.F.C c.X)
    (D : I → ∀ i, Air Bool F (c.X i))
    (B : c.ι → Type) [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (rel : ∀ i, (beltP P c.w.m ◇ (c.X.post ◇ ampR c.X.post n)) i ≃ B i)

local notation "phase" => (fun a : Circle => BoundaryCosts.angles v j (z, a))
local notation "src" => (Sum.elim s (fun a => LeafColumns.Source.fixed (y a)))

set_option maxHeartbeats 400000 in
/-- Use the actual days of the chart as the raw rows at infinity.
The permutation and the unit are retained separately so that the same
preparations can be tested against the receiver row. -/
theorem exists_archLeaves
    (fixed : ∀ a b, v.shift a j = v.shift b j)
    (hr : ∀ l, ∀ᶠ i in c.F.W.U, ∀ t : Spin, LeafGates.Reads (ℓ.port σ t) (D l i)
      (((s l).f fun _ => t).mat i) (((s l).f fun _ => t).back i))
    (hg : ∀ l u, S.gate l u = LeafColumns.column (src l).tracks p.t (fun _ => phase u))
    (hx : ∀ l, S.x l = (src l).x ⊠ hallO c.F.C p.t.reg)
    {Q : ThermalReg c.F.W.thermalScale}
    (hd : p.t.reg.post = ampR c.X.post n ◇ Q)
    (hpre : ∀ l, ∃ (A : Fin (g l) → ThermalReg c.F.W.thermalScale)
      (_cf : ∀ j i, GHZ.Config (A j i)) (π : ∀ i, c.X.post i ≃ ∀ j, A j i),
      (∀ j, (A j).Warm) ∧
        (src l).x.toCell = run (MatrixIso.perm (X := row A) (Y := c.X.post) fun i => (π i).symm)
          (templates G A fun j => (f l j : ℝ) * t)) :
    let entry := fun i l => paddedPump (P * c.w.m i) (Equiv.refl (c.X i)) true false
      (rel i) (D l i)
    let b₀ := fun i => ℓ.port σ (phase (c.angles z i))
    let U₀ := fun l => fourier c (src l) phase z
    ∃ (A : ∀ l, Fin (g l) → ThermalReg c.F.W.thermalScale)
      (cf : ∀ l j i, GHZ.Config (A l j i)) (π : ∀ l i, c.X.post i ≃ ∀ j, A l j i),
      (∀ l j, (A l j).Warm) ∧
        Nonempty (ArchLeaves S n f G c.X.post t A cf π B entry
          (fun i l r => (rel i).permCongr (templatesPorts π cf n (l, some r) i))
          id b₀ rel (templatesGate U₀ (fun l => shearGate (π l) (cf l)) n)) := by
  intro entry b₀ U₀
  obtain ⟨ha, he⟩ := all_readings c z n rel v j ℓ σ fixed s y D hr
  choose A cf π hw ht using hpre
  let prep := fun i l r => (rel i).permCongr (templatesPorts π cf n (l, some r) i)
  exact ⟨A, cf, π, hw, ⟨archLeaves S src phase f G t hg hx cf π B entry prep id b₀ rel
    hd ht ha he (fun _ _ => .of_forall fun _ => rfl)⟩⟩

end
end SectionConjecture.LogBound.LeafLinks
