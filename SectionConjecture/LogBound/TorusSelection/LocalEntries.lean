import SectionConjecture.LogBound.TorusSelection.GateTasks
import SectionConjecture.LogBound.TorusCharts.CommonPointUnits

/-!
# Nonvanishing on the same local site as the sampled path

The local choices can be combined without imposing any new condition
on the stage or the register. Intersect the two tests on the disk, then
the two tails of coding sets, and only then the conditions on the multiple.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV Filter Topology AV SmallDivision Division TorusCharts
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open scoped Classical

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {e : Setup l} {a : StageAt e} {u : RegisterAt a}

/-- Both conclusions hold for the very same disk, multiple, data and levels. -/
theorem Local.and {P Q : LocalAt u → Prop} (hP : Local u P) (hQ : Local u Q) :
    Local u (fun z => P z ∧ Q z) := by
  intro t ht δ hδ small
  obtain ⟨X, r, hr, left⟩ := hP t ht δ hδ small
  obtain ⟨Y, s, hs, right⟩ := hQ t ht δ hδ small
  refine ⟨X ∪ Y, min r s, lt_min hr hs, ?_⟩
  intro B mem radius hv W hw
  obtain ⟨hx, hy⟩ := Finset.union_subset_iff.mp mem
  obtain ⟨hr', hs'⟩ := lt_min_iff.mp radius
  filter_upwards [left B hx hr' hv W hw, right B hy hs' hv W hw] with J h₁ h₂ hj
  obtain ⟨N, hN, H, hH, p₁⟩ := h₁ hj
  obtain ⟨M, hM, K, hK, p₂⟩ := h₂ hj
  refine ⟨N * M, Nat.mul_pos hN hM, H ∩ K, inter_mem hH hK, ?_⟩
  intro w div hw data level
  exact ⟨p₁ w (dvd_trans (dvd_mul_right N M) div) hw.1 data level,
    p₂ w (dvd_trans (dvd_mul_left M N) div) hw.2 data level⟩

/-- Reserve the ordinary coordinates at all division levels before any
working opens or marked representatives have been selected. -/
theorem Local.nonzero_entries (u : RegisterAt a) :
    Local u (fun z => NonzeroEntries e.T (fun y : e.Y => y.val) z.hv z.s) := by
  intro t ht δ hδ small
  have norm : ∀ y : e.Y, l.T.origin y.val = 1 := fun y => e.normalized y.val y.property
  obtain ⟨X, r, hr, disk⟩ := nonzero_entries_disks e.T (fun y : e.Y => y.val) u.V norm
  refine ⟨X, r, hr, ?_⟩
  intro B mem radius hv W hw
  obtain ⟨H, hH, test⟩ := disk B mem radius hv
  exact Eventually.of_forall fun _ _ =>
    ⟨1, one_pos, H, hH, fun s _ hs _ _ => test s hs⟩

end SectionConjecture.LogBound.TorusSelection.Coverage
