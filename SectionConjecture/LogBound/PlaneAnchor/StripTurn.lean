import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps
import Mathlib.Analysis.Convex.Contractible

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open Matrix Set
open scoped unitInterval

/-- The two ends of a lifted turn define one rational change of marking
on the whole punctured strip, independent of both path position and radius. -/
theorem strip_turn {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    (V : Panel 2 H n) {δ : I} (hδ : 0 < δ)
    (m : (I × I) × I → H.Mark)
    (hm : ContinuousOn m ((univ ×ˢ Ioo 0 δ) ×ˢ univ))
    (hl : ∀ v : I × I, v.2 ∈ Ioo 0 δ → H.loc (m (v, 0)) = H.loc (m (v, 1))) :
    ∃ D : GL n ℚ, ∀ v : I × I, v.2 ∈ Ioo 0 δ → ∃ e, V.shift (m (v, 0)) (m (v, 1)) e = D := by
  let A := (univ : Set I) ×ˢ Ioo 0 δ
  have hc : IsConnected A := isConnected_univ.prod (isConnected_Ioo hδ)
  have : LocallyPathConnectedSpace I := (convex_Icc (𝕜 := ℝ) 0 1).locallyPathConnectedSpace
  have : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.mp
    ((isOpen_univ.prod isOpen_Ioo).isConnected_iff_isPathConnected.mp hc)
  let f (t : I) : C(A, H.Mark) := ⟨fun a => m (a.val, t),
    hm.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      (fun a => ⟨a.prop, mem_univ _⟩)⟩
  have e (a : A) : H.loc (f 0 a) = H.loc (f 1 a) := hl a.val a.prop.2
  obtain ⟨a, ha⟩ := hc.nonempty
  refine ⟨V.shift _ _ (e ⟨a, ha⟩), fun v hv => ?_⟩
  let b : A := ⟨v, mem_univ _, hv⟩
  exact ⟨e b, V.shift_eq (f 0) (f 1) e b ⟨a, ha⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.Transport
