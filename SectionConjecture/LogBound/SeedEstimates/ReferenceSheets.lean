import SectionConjecture.LogBound.SeedEstimates.ReferenceCrossing
import SectionConjecture.LogBound.SeedEstimates.ReferencePatches
import SectionConjecture.LogBound.PadicMatch.Compare

/-!
# Crossing with the issued interior markings

Trmark 177–182, trcal 289–312. At the reference displacement one,
take the two ends on the same lift in the half-plane. Match every
interior point to its actual wet evaluation by the torsor action.
Only the auxiliary insertions need a comparison with Betti labels.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds ShearCalibration Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates MovingGates.Vertical
open Matrix
open scoped Grid Alphabet UpperHalfPlane

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ}

/-- A zero arc is evaluated at precisely its original centre over the
common horizontal foot, including any returns to the reference point. -/
theorem lift_centre (wet : w.Wet) (x : Circle) (j : Fin (w.r.n + 1))
    (hz : w.r.arc j = 0) :
    lift wet x 1 j (Jet.coord w.S.C w.M.F) = foot wet x (w.r.centre j) := by
  rw [← lift_base wet x 1 j, RingHom.comp_apply]
  change eval σ _ (w.s.run ((w.γ j).1 (algebraMap w.S.C.B w.M.F.A w.S.C.w))) =
    eval σ _ (w.s.run ((w.γ j).1 (algebraMap w.S.C.B w.M.F.A
      (algebraMap w.S.A w.S.C.B (w.r.centre j)))))
  rw [(w.γ j).2.line, (w.γ j).2.base, vertexLine, hz, Polynomial.eval₂_zero, add_zero]

namespace Letters

variable {U : TopologicalSpace.Opens ℂ} {p : ℍ → U} {S : Bottom} {M : MarkedChart S}
    {n : ℕ}

/-- The comparison needed at one auxiliary stop. Only the unique
deck element matching the issued marking can occur here. -/
def Reads (m : MarkedLine M p b) (main : M.G →* Equiv.Perm b.X)
    (s : Equiv.Perm b.X) (y : ℍ) (δ : M.F.A →+* ℂ) (row : Token b)
    (i : b.n) (a : b.n → ℤ) : Prop :=
  ∀ g, M.F.push g (m.β y) = δ →
    left b (s * (main g)⁻¹) * row⁻¹ = flick b false i a * left b (s * (main g)⁻¹)

theorem crossing (m : MarkedLine M p b) (main : M.G →* Equiv.Perm b.X)
    (s : Equiv.Perm b.X) (c : ℂ) (v : Fin (n + 1) → ℍ) (δ : Fin (n + 1) → M.F.A →+* ℂ)
    (row : Fin (n + 1) → Token b) (pos : b.n ↪ Fin n) (A : Matrix b.n b.n ℤ)
    (long : 2 ≤ n) (loop : v (Fin.last n) = v 0) (center : (p (v 0)).val = c + 1)
    (short : ∀ j : Fin n, Jump p (v j.castSucc) (v j.succ) ∨ Jump p (v j.succ) (v j.castSucc))
    (base : ∀ j, (δ j).comp (Jet.origin S.C M.F) = m.base)
    (matchAt : ∀ j, j ≠ 0 → j ≠ Fin.last n → δ j (Jet.coord S.C M.F) = (p (v j)).val)
    (first : row 0 = 1) (last : row (Fin.last n) = 1)
    (inside : ∀ i, (pos i).succ ≠ Fin.last n)
    (skip : ∀ j : Fin n, j ∉ Set.range pos → row j.succ = 1)
    (read : ∀ i, Reads m main s (v (pos i).succ) (δ (pos i).succ)
      (row (pos i).succ) i (A.col i)) :
    ∃ F : Patches M m.base, Crossing F c main (placedIdeal b A s false) row δ := by
  have chooseSheet (j : Fin (n + 1)) : ∃ g : M.G,
      ((j = 0 ∨ j = Fin.last n) → g = 1) ∧
      (j ≠ 0 → j ≠ Fin.last n → M.F.push g (m.β (v j)) = δ j) := by
    by_cases e : j = 0 ∨ j = Fin.last n
    · exact ⟨1, fun _ => rfl, fun h k => (e.elim h k).elim⟩
    have ne := e
    push Not at e
    obtain ⟨g, hg, -⟩ := PadicMatch.existsUnique_push_eq M (y := m.β (v j)) (z := δ j)
      (fun x => RingHom.congr_fun ((m.fixed (v j)).trans (base j).symm) x)
      ((m.coord (v j)).trans (matchAt j e.1 e.2).symm)
    exact ⟨g, fun a => (ne a).elim, fun _ _ => hg⟩
  choose α ends mid using chooseSheet
  have h₀ := ends 0 (.inl rfl)
  have h₁ := ends _ (.inr rfl)
  have hit (j : Fin n) : left b (s * (main (α j.succ))⁻¹) * (row j.succ)⁻¹ =
      leaf b (columns (b := b) A pos j) * left b (s * (main (α j.succ))⁻¹) := by
    by_cases h : j ∈ Set.range pos
    · obtain ⟨i, rfl⟩ := h
      rw [columns_at A pos.injective]
      exact read i _ (mid _ (Fin.succ_ne_zero _) (inside i))
    · rw [columns_skip A h, leaf_zero, skip _ h, inv_one, mul_one, one_mul]
  have ideal := transport_columns main s α row A pos (h₁.trans h₀.symm) first hit
  rw [h₀, map_one, inv_one, mul_one] at ideal
  obtain ⟨F, along⟩ := m.patches v short
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' long
  refine ⟨F, .mk (fun j => M.F.push (α j) (m.β (v j)))
    (fun j => α j.succ * (α j.castSucc)⁻¹) first last ?_ ?_ ?_ (along α) ideal⟩
  · rw [h₁, loop, h₀]
  · intro j
    apply mid _ (Fin.succ_ne_zero _)
    intro eq
    have e := congrArg Fin.val eq
    simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at e
    omega
  · rw [h₀, MarkedSystems.Torsor.push_one]
    exact ⟨m.fixed _, (m.coord _).trans center⟩

end Letters
end

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
