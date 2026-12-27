import SectionConjecture.LogBound.SeedEstimates.WireVisits
import SectionConjecture.LogBound.SeedEstimates.WireVertical
import SectionConjecture.LogBound.MovingGates.Vertical.Halo

/-!
# Vertical comparison from one labelled path

Trcal 289–312. Check the ideal transport before amplification, on the
same row labels that occur in the horizontal visits. The path at unit
displacement and the vertical circle have a common interior. Derive
the latter fact from the exponents in the actual substituted series.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open AnnularComparison DiagramBounds HodgeBounds.FourierGates MarkedCharts
open VolumeComparison Puiseux Exterior Matrix Real MovingGates MovingGates.Vertical
open PeriodCalibration
open scoped Alphabet Classical
open scoped OAI.AlgebraicGeometry.ZilberPink.Grid

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ}

namespace Letters

/-- The forward transport in arithmetic labels. Take the inverse of each
row shear to read the induced permutation of columns. -/
def transport {n : ℕ} (row : Fin (n + 1) → Token b) (edge : Fin n → Token b) : Token b :=
  ((List.finRange n).map (fun j => (row j.succ)⁻¹ * edge j)).reverse.prod * (row 0)⁻¹

/-- Amplification commutes with the ordered product, for every mode count. -/
theorem transport_stamp {n : ℕ} (row : Fin (n + 1) → Token b) (edge : Fin n → Token b)
    (l : ℕ → ℕ) (i d : ℕ) :
    Transit.stamp b l i d (transport row edge) =
      idealPermutation d (fun j => pageBoth l (row j) i)
        (fun j => Transit.stamp b l i d (edge j)) := by
  rw [transport, map_mul, map_list_prod, List.map_reverse, List.map_map]
  simp only [Function.comp_def, map_mul, map_inv]
  rfl

variable {S : Bottom} {P : MarkedChart S} {a : S.A →+* ℂ}

/-- Short edges and the transported shear at unit displacement. The
interior is read directly from the evaluation at vertical angle one. -/
inductive Crossing (F : Patches P a) (c : ℂ) (main : P.G →* Equiv.Perm b.X)
    (target : Token b) : {m : ℕ} → (Fin (m + 1) → Token b) →
      (Fin (m + 1) → P.F.A →+* ℂ) → Prop where
  | mk {n : ℕ} {row : Fin (n + 3) → Token b} {δ : Fin (n + 3) → P.F.A →+* ℂ}
      (γ : Fin (n + 3) → P.F.A →+* ℂ) (g : Fin (n + 2) → P.G)
      (first : row 0 = 1) (last : row (Fin.last (n + 2)) = 1)
      (loop : γ (Fin.last (n + 2)) = γ 0)
      (middle : ∀ j : Fin (n + 1), γ j.castSucc.succ = δ j.castSucc.succ)
      (center : fibreLit P a c 1 (γ 0))
      (along : ∀ j, F.Along (γ j.castSucc) (γ j.succ) (g j))
      (ideal : transport row (fun j => left b (main (g j))) = target) :
      Crossing F c main target (m := n + 2) row δ

/-- The same short path works for every page. The full action on each
page, including its passive register, is prescribed by the wire. -/
theorem Crossing.read {F : Patches P a} {c p : ℂ} {halo : CircleQuotient}
    {main : P.G →* Equiv.Perm b.X} {target : Token b} {m : ℕ}
    {row : Fin (m + 1) → Token b} {δ : Circle → Fin (m + 1) → P.F.A →+* ℂ}
    (h : Crossing F c main target row (δ 1))
    (base : ∀ j, (δ 1 j).comp (Jet.origin S.C P.F) = a)
    (loop : ∀ θ, δ θ (Fin.last m) = δ θ 0)
    (fixed : ∀ θ j, j ≠ 0 → j ≠ Fin.last m → δ θ j = δ 1 j)
    (rim : ∀ θ, fibreLit P a c (p / (halo.turn θ : ℂ)) (δ θ 0))
    (l : ℕ → ℕ) (i : ℕ) (ρ : P.G →* Equiv.Perm (b.area l i))
    (action : ∀ g, ρ g = pageBoth l (left b (main g)) i) :
    VerticalRead F c p halo ρ (fun d => Transit.stamp b l i d target)
      (fun j => pageBoth l (row j) i) δ := by
  cases h with
  | mk γ g first last closed mid center along ideal =>
    refine .mk (fun j => δ 1 j.castSucc.succ) γ g ?_ (fun j => base _) ?_ ?_
      ⟨closed, mid⟩ (fun θ => ⟨loop θ, fun j => fixed θ _ (Fin.succ_ne_zero _) ?_⟩)
      center rim along ?_
    · intro h
      exact ⟨rowMap l (main h) i, action h⟩
    · rw [first, pageBoth_one]
    · rw [last, pageBoth_one]
    · intro e
      have := congrArg Fin.val e
      simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at this
      omega
    · intro d
      rw [← ideal, transport_stamp]
      simp only [modeAction, action]
      rfl

end Letters
end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
