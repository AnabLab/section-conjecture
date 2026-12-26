import SectionConjecture.LogBound.KummerPanel.IntegralSeries
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Root
import OAI.NumberTheory.Transcendence.Curves.Taylor.Lift

/-!
# Maps between the normalized covers in the formal disc

Trmark 190–211. Lift the chosen frame through the first healed
normalization, restrict to the punctured disc, and use the common
map to the original line. Integrality extends the resulting frame
across zero in the second normalization.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open PowerSeries LaurentSeries

variable {A B F S : Type} [CommRing A] [CommRing B] [CommRing F] [Algebra B F]
  [CommRing S] (D : Tab A) (f : B →+* D.L)

private theorem extends_integral [IsReduced S] (p : D.R →+* S⟦X⟧)
    (v : D.Pull f F →+* S⸨X⸩)
    (h : (algebraMap S⟦X⟧ S⸨X⸩).comp p = v.comp (algebraMap D.R (D.Pull f F))) :
    ∃ y : D.Cap f F →+* S⟦X⟧, (∀ a, y (algebraMap D.R _ a) = p a) ∧
      ∀ t : D.Cap f F, algebraMap S⟦X⟧ S⸨X⸩ (y t) = v t.val := by
  let j := algebraMap S⟦X⟧ S⸨X⸩
  have hj : Function.Injective j := HahnSeries.ofPowerSeries_injective
  have lift (a : D.Cap f F) : ∃ b : S⟦X⟧, j b = v a.val :=
    integral_series (a.property.map_of_comp_eq p v h)
  choose y hy using lift
  let u : D.Cap f F →+* S⟦X⟧ :=
    { toFun := y
      map_zero' := hj (by rw [hy, map_zero]; exact map_zero v)
      map_one' := hj (by rw [hy, map_one]; exact map_one v)
      map_add' := fun a b => hj (by rw [hy, map_add, hy, hy]; exact map_add v _ _)
      map_mul' := fun a b => hj (by rw [hy, map_mul, hy, hy]; exact map_mul v _ _) }
  refine ⟨u, fun a => hj ?_, hy⟩
  exact (hy _).trans (RingHom.congr_fun h a).symm

variable [Module.Finite B F]

/-- Lift a point on the first zero fibre to the punctured disc with
the indicated root parameter. The algebra F is the original cover. -/
theorem punctured_frame (hh : D.Healed f F) (p : D.R →+* S⟦X⟧)
    (hu : IsUnit (algebraMap S⟦X⟧ S⸨X⸩ (p D.w))) (u : D.Cap f F →+* S)
    (h : ∀ a, constantCoeff (p a) = u (algebraMap D.R _ a)) :
    ∃ (v : D.Pull f F →+* S⸨X⸩) (a : D.Cap f F →+* S⟦X⟧),
      (∀ t, a (algebraMap D.R _ t) = p t) ∧ (∀ t, constantCoeff (a t) = u t) ∧
      (∀ t : D.Cap f F, v t.val = algebraMap S⟦X⟧ S⸨X⸩ (a t)) ∧
      ∀ t, v (algebraMap D.L _ t) =
        D.extend ((algebraMap S⟦X⟧ S⸨X⸩).comp p) hu t := by
  have : Algebra.Etale D.R (D.Cap f F) := hh.etale
  obtain ⟨a, ha, hc⟩ := Curves.Taylor.exists_lift p u h
  let j := algebraMap S⟦X⟧ S⸨X⸩
  let x := algebraMap D.R (D.Cap f F) D.w
  have hx : IsUnit ((j.comp a) x) := by
    rw [RingHom.comp_apply, show a x = p D.w from ha _]
    exact hu
  let v : D.Pull f F →+* S⸨X⸩ := IsLocalization.Away.lift x hx
  have hv (t : D.Cap f F) : v t.val = j (a t) := IsLocalization.Away.lift_eq x hx t
  refine ⟨v, a, ha, hc, hv, ?_⟩
  have hR (t : D.R) : v (algebraMap D.L _ (algebraMap D.R D.L t)) = j (p t) :=
    (hv (algebraMap D.R _ t)).trans (congrArg j (ha t))
  have e : v.comp (algebraMap D.L _) = D.extend (j.comp p) hu := by
    apply D.extL
    · intro r
      rw [IsScalarTower.algebraMap_apply A D.R D.L, RingHom.comp_apply, hR, D.extend_apply]
      rfl
    · rw [Tab.z, RingHom.comp_apply, hR, D.extend_apply]
      rfl
  exact RingHom.congr_fun e

omit [Module.Finite B F] in
/-- Extend a point of the original punctured cover across zero by
using the second normalization. -/
theorem close_frame [IsReduced S] (p : D.R →+* S⟦X⟧)
    (hu : IsUnit (algebraMap S⟦X⟧ S⸨X⸩ (p D.w))) (l : F →+* S⸨X⸩)
    (h : ∀ b, l (algebraMap B F b) =
      D.extend ((algebraMap S⟦X⟧ S⸨X⸩).comp p) hu (f b)) :
    ∃ (v : D.Pull f F →+* S⸨X⸩) (a : D.Cap f F →+* S⟦X⟧),
      (∀ t, a (algebraMap D.R _ t) = p t) ∧
      (∀ t : D.Cap f F, v t.val = algebraMap S⟦X⟧ S⸨X⸩ (a t)) ∧
      ∀ t, v (D.inc f F t) = l t := by
  let j := algebraMap S⟦X⟧ S⸨X⸩
  let ξ := D.extend (j.comp p) hu
  let v := (D.pullSol f F ξ).symm (⟨l, h⟩ : Sol (ξ.comp f) F)
  have e : j.comp p = v.toRingHom.comp (algebraMap D.R _) := by
    apply RingHom.ext
    intro t
    rw [RingHom.comp_apply, RingHom.comp_apply, IsScalarTower.algebraMap_apply D.R D.L,
      Sol.coe_toRingHom, v.commutes]
    exact (D.extend_apply (j.comp p) hu t).symm
  obtain ⟨a, ha, hval⟩ := extends_integral D f p v.toRingHom e
  exact ⟨v.toRingHom, a, ha, fun t => (hval t).symm, fun t =>
    DFunLike.congr_fun ((D.pullSol f F ξ).apply_symm_apply ⟨l, h⟩) t⟩

end SectionConjecture.LogBound.KummerPanel
