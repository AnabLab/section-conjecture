import SectionConjecture.LogBound.PlaneAnchor.MarkedStrip

/-!
# Constant correction of marked plane periods on a ray

The two choices of mark may be discontinuous. On a connected final
interval the periods of each choice vary continuously.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.MarkedStrip

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open Filter Matrix Set
open scoped Topology unitInterval Matrix.Norms.Elementwise

/-- The shift criterion for continuous periods on a connected overlap. -/
def ConstantChanges {H : Hall} {n : Type} [Fintype n] [DecidableEq n] (V : Panel 2 H n) : Prop :=
  ∀ {T : Type} [TopologicalSpace T] [ConnectedSpace T]
    (s t : T → H.Mark) (e : ∀ i, H.loc (s i) = H.loc (t i)),
    Continuous (fun i => (V.P (s i)).val) → Continuous (fun i => (V.P (t i)).val) →
    ∃ B : GL n ℚ, ∀ i, V.shift (s i) (t i) (e i) = B

/-- Apply the connected overlap criterion to the actual ray and its
prescribed sheet. The same rational shift works in both period formulas. -/
theorem ray_change {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {X : Type*} [TopologicalSpace X] {V : Panel 2 H n} {x : X} {w : X → ℂ}
    (S : MarkedStrip V x w)
    (overlap : ConstantChanges V)
    (a : I → H.Mark) (y : I → X) (z : I → ℂ)
    (hy : Tendsto y (𝓝[>] 0) (𝓝 x))
    (cy : ∀ᶠ i in 𝓝[>] (0 : I), ContinuousAt y i)
    (cz : ∀ᶠ i in 𝓝[>] (0 : I), ContinuousAt z i)
    (hq : ∀ᶠ i in 𝓝[>] (0 : I), Puiseux.q (z i) = w (y i))
    (hl : ∀ᶠ i in 𝓝[>] (0 : I), H.loc (a i) = H.loc (S.mark (y i) (z i)))
    (ha : ∀ᶠ i in 𝓝[>] (0 : I), ContinuousAt (fun r => (V.P (a r)).val) i) :
    ∃ B : GL n ℚ,
      (∀ᶠ i in 𝓝[>] (0 : I), ∃ e, V.shift (a i) (S.mark (y i) (z i)) e = B) ∧
      let C := GeneralLinearGroup.map (algebraMap ℚ ℂ) B
      ∀ᶠ i in 𝓝[>] (0 : I), C.val * (V.P (a i)).val =
        (1 + z i • S.N.map (algebraMap ℚ ℂ)) * S.U (y i) ∧
        (V.P (a i))⁻¹.val = (S.U (y i))⁻¹ * (1 - z i • S.N.map (algebraMap ℚ ℂ)) * C.val := by
  obtain ⟨r, hr, h⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (zero_lt_one : (0 : I) < 1)).mp
    ((hy.eventually S.domain_mem).and (cy.and (cz.and (hq.and (hl.and ha)))))
  let D := Ioo (0 : I) r
  have hc : IsConnected D := ⟨nonempty_Ioo.mpr hr, isPreconnected_Ioo⟩
  have : ConnectedSpace D := isConnected_iff_connectedSpace.mp hc
  have dy : ContinuousOn y D := fun _ hi => (h hi).2.1.continuousWithinAt
  have dz : ContinuousOn z D := fun _ hi => (h hi).2.2.1.continuousWithinAt
  have da : ContinuousOn (fun i => (V.P (a i)).val) D :=
    fun _ hi => (h hi).2.2.2.2.2.continuousWithinAt
  have dm := S.continuous_period dy.domRestrict dz.domRestrict
    (fun i => (h i.property).1) (fun i => (h i.property).2.2.2.1)
  obtain ⟨B, eq⟩ := overlap (fun i : D => a i) (fun i => S.mark (y i) (z i))
    (fun i => (h i.property).2.2.2.2.1) da.domRestrict dm
  have hb : ∀ᶠ i in 𝓝[>] (0 : I), ∃ e, V.shift (a i) (S.mark (y i) (z i)) e = B := by
    filter_upwards [Ioo_mem_nhdsGT (show 0 < r from hr)] with i hi
    exact ⟨_, eq ⟨i, hi⟩⟩
  exact ⟨B, hb, S.corrected hy hq a B hb⟩

end SectionConjecture.LogBound.PlaneAnchor.MarkedStrip
