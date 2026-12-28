import SectionConjecture.LogBound.AbelianPanel.ShiftedLogarithm

/-!
# The rational period above a torsion logarithm

The integral numerator is computed in the marking used for division
points, so the same numerator specifies the shifted dyadic roots.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open AGp

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {ι : Type} [Fintype ι] [DecidableEq ι]
    (E : G.VecExt)

set_option maxHeartbeats 400000 in
/-- A logarithm of an `N`-torsion point has a unique rational period
lift. Its numerator comes from the given integral marking of the base. -/
theorem torsion_log_lift [ExpTheory] [PreconnectedSpace (G.pt (base H))]
    (h : G.AbVar) (m : G.Mark (base H) ι) (hm : m.Integral)
    (N : ℕ) (hN : 0 < N) (v : G.Lie (base H)) (hv : N • G.exp (base H) v = 0) :
    ∃ (L₀ : E.total.Lie (base H)) (h₀ : L₀ ∈ E.total.latticeQ (base H)),
      E.p.d (base H) L₀ = v ∧
      (∀ w : E.total.latticeQ (base H), E.p.d (base H) w.val = v → w.val = L₀) ∧
      ∃ z : ι → ℤ, (m.int hm z).val = N • v ∧
        N • L₀ = (E.liftZ (base H) (m.int hm z)).val ∧
        ∀ i, (N : ℚ) * bettiOffset E h m.betti L₀ h₀ i = (z i : ℚ) := by
  have hn : N • v ∈ G.lattice (base H) := by
    rw [AGp.mem_lattice, map_nsmul]
    exact hv
  let x : G.latticeQ (base H) := ⟨v, AGp.mem_latticeQ.mpr ⟨N, hN, hn⟩⟩
  let y := E.liftQ (base H) x
  obtain ⟨z, hz⟩ := (m.int hm).surjective (⟨N • v, hn⟩ : G.lattice (base H))
  have lift : N • y.val = (E.liftZ (base H) (m.int hm z)).val := by
    have eq : N • x = G.incQ (base H) (m.int hm z) := by
      rw [hz] <;> exact Subtype.ext rfl
    have prod : N • y = E.total.incQ (base H) (E.liftZ (base H) (m.int hm z)) := by
      unfold y
      rw [← map_nsmul, eq, VecExt.liftQ_incQ]
    exact congrArg (fun w : E.total.latticeQ (base H) => w.val) prod
  refine ⟨y.val, y.property, E.d_liftQ x, ?_, z, congrArg Subtype.val hz, lift,
    bettiOffset_nsmul E h m hm _ _ N z lift⟩
  intro w hw
  have eq : E.p.dQ (base H) w = x := Subtype.ext hw
  exact congrArg (fun u : E.total.latticeQ (base H) => u.val)
    ((E.liftQ_dQ w).symm.trans (congrArg (E.liftQ (base H)) eq))

end SectionConjecture.LogBound.AbelianPanel
