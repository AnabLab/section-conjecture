import SectionConjecture.LogBound.PlaneAnchor.CutSize
import SectionConjecture.LogBound.PlaneAnchor.ClosedCut

/-!
# Boundary sections common to the exterior and every placed cylinder

The two cuts at each node are chosen before shrinking the base. The
resulting labels depend on neither a logarithm nor a choice of cylinder.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart

open Set Topology
open scoped unitInterval

variable {S G E X : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X]

/-- The common charts and the smaller nonzero cuts on a compact neighbourhood. -/
structure Cuts (F : Pencil S G) (A : E → Chart S G) (U K : Set (S × G × ℂ))
    (r : ℝ) (u v : E → ℂ) : Prop where
  windows : LargeWindows A F U r
  compact : IsCompact K
  nonempty : K.Nonempty
  sub : K ⊆ U
  left : ∀ e, u e ≠ 0
  right : ∀ e, v e ≠ 0
  below : ∀ e, ‖u e‖ < r
  above : ∀ e, ‖v e‖ < r
  small : ∀ e y, y ∈ K → ‖y.2.2 * (A e).h y‖ < ‖u e‖ * ‖v e‖

namespace Cuts

variable {F : Pencil S G} {A : E → Chart S G} {U K : Set (S × G × ℂ)} {r : ℝ}
    {u v : E → ℂ} {y : S × G × ℂ} (H : Cuts F A U K r u v) (j : C(F.locus U, X))

/-- Any sufficiently short pair of cuts works after shrinking the base. -/
theorem choose [Finite E] [FiniteDimensional ℂ S] [FiniteDimensional ℂ G]
    {p : S} {g : G} (W : LargeWindows A F U r) (hU : U ∈ 𝓝 (p, g, (0 : ℂ)))
    (hu : ∀ e, u e ≠ 0) (hv : ∀ e, v e ≠ 0)
    (bu : ∀ e, ‖u e‖ < r) (bv : ∀ e, ‖v e‖ < r) :
    ∃ K ∈ 𝓝 (p, g, (0 : ℂ)), Cuts F A U K r u v := by
  obtain ⟨K, hK, hc, hk, hs⟩ := W.cut_size hU hu hv
  exact ⟨K, hK, W, hc, ⟨_, mem_of_mem_nhds hK⟩, hk, hu, hv, bu, bv, hs⟩

/-- Lower and upper branches have opposite angular orientations. -/
def phase (d : Bool) (z : Circle) : ℂ := bif d then ↑(z⁻¹) else ↑z

theorem phase_norm (d : Bool) (z : Circle) : ‖phase d z‖ = 1 := by
  cases d <;> simp [phase]

/-- A point of the affine family, before placing the whole cylinder. -/
def point (e : E) (d : Bool) (hy : y ∈ K) (z : Circle) : F.locus U :=
  let W := H.windows.window e y (H.sub hy)
  let a := (H.below e).le
  let b := (H.above e).le
  let c := (H.small e y hy).le
  match d with
  | false => ⟨(y, (A e).lower y (u e) z), H.sub hy, (W.lower_label (H.left e) a b c z).1.1⟩
  | true => ⟨(y, (A e).upper y (v e) z), H.sub hy, (W.upper_label (H.right e) a b c z).1.1⟩

/-- Extend the boundary off the compact base by a fixed fibre. -/
def rim (i : E × Bool) (y : S × G × ℂ) (z : Circle) : X := by
  classical
  exact if hy : y ∈ K then j (H.point i.1 i.2 hy z)
    else j (H.point i.1 i.2 H.nonempty.choose_spec z)

theorem rim_eq (i : E × Bool) (hy : y ∈ K) (z : Circle) :
    H.rim j i y z = j (H.point i.1 i.2 hy z) := by
  classical
  exact dite_eq_left hy

/-- Each rim lies in the corresponding closed cut and has the specified phase. -/
theorem rim_spec (hj : Function.Injective j) {π : X → S × G × ℂ}
    (base : ∀ t, π (j t) = t.val.1) (i : E × Bool) (hy : y ∈ K) (z : Circle) :
    let x := H.rim j i y z
    let w := (A i.1).coordinates j (u i.1) (v i.1) x
    π x = y ∧ x ∈ (A i.1).region j r ∧ ‖w‖ ≤ 1 ∧
      (bif i.2 then w.2 else w.1) = phase i.2 z := by
  rcases i with ⟨e,d⟩
  have W := H.windows.window e y (H.sub hy)
  have a := (H.below e).le
  have b := (H.above e).le
  have c := (H.small e y hy).le
  have mem : (H.point e d hy z).val.2 ∈ (A e).patch F y (u e) (v e) := by
    cases d
    · exact (W.lower_label (H.left e) a b c z).1
    · exact (W.upper_label (H.right e) a b c z).1
  have pr : (H.point e d hy z).val.1 = y := by cases d <;> rfl
  dsimp only
  rw [rim_eq H j _ hy, base, coordinates_apply hj, pr, scaled_le (H.left e) (H.right e)]
  refine ⟨rfl, patch_in_region _ _ (H.below e) (H.above e) ?_, ?_, ?_⟩
  · rw [pr]; exact mem
  · cases d <;> exact mem.2.2
  · cases d
    · exact (W.lower_label (H.left e) a b c z).2
    · exact (W.upper_label (H.right e) a b c z).2

/-- Both cylinder ends follow exactly these sections, including at time zero. -/
theorem rim_lift (hy : y ∈ K) {e : E} {f : C(I × Circle, ℂ × ℂ)}
    (m : (A e).Cylinder F y (u e) (v e) f) (z : Circle) :
    H.rim j (e, false) y z = j (Pencil.insert (H.sub hy) (m.lift (0, z))) ∧
    H.rim j (e, true) y z = j (Pencil.insert (H.sub hy) (m.lift (1, z))) := by
  rw [rim_eq H j _ hy, rim_eq H j _ hy]
  have W := H.windows.window e y (H.sub hy)
  have a := (H.below e).le
  have b := (H.above e).le
  exact ⟨congrArg j (Subtype.ext (Prod.ext rfl (m.map_lower W a b (H.left e) z).symm)),
    congrArg j (Subtype.ext (Prod.ext rfl (m.map_upper W a b (H.right e) z).symm))⟩

end Cuts
end SectionConjecture.LogBound.PlaneAnchor.Node.Chart
