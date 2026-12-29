import SectionConjecture.LogBound.KummerPanel.FrameTorsor
import SectionConjecture.LogBound.KummerPanel.RootMap

/-!
# Transfer of healing to the second pullback

A single Laurent point with denominator one suffices to kill inertia
on a torsor. The formal change of parameter furnishes this point on
the second chart from any point on the first normalized fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open LaurentSeries

variable {A B G : Type} [CommRing A] [CommRing B] [Group G]
  {D : Tab A} {f : B →+* D.L} {E : Tab A} {g : B →+* E.L} {x : A →+* ℂ}

theorem Specializes.mer {F : Type} [CommRing F] [Algebra B F]
    {s : Fibre D f F →+* ℂ} {l : F →+* ℂ⸨X⸩}
    (h : Specializes D f (D.jet x 1) s l) (b : B) :
    l (algebraMap B F b) = D.mer x 1 (f b) := by
  obtain ⟨v, a, ha, _, hv, hl⟩ := h
  have eq : v.comp (algebraMap D.L _) = D.mer x 1 := by
    apply IsLocalization.ringHom_ext (Submonoid.powers D.w)
    apply RingHom.ext
    intro r
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, D.mer_R]
    exact (hv (algebraMap D.R _ r)).trans (congrArg _ (ha r))
  rw [← hl, D.inc_base]
  exact RingHom.congr_fun eq _

variable [Algebra ℚ A] [Algebra.Smooth ℚ A] {F : Torsor B G}

/-- Simple transitivity transports the fixed-point test from one
denominator-one point to the entire formal fibre. -/
theorem bound_of_laurent (l : F →+* ℂ⸨X⸩)
    (hl : ∀ b, l (algebraMap B F b) = D.mer x 1 (f b)) :
    D.HasInertiaBoundAt f F x 1 := by
  let u : formalFiber ((D.mer x 1).comp f) F :=
    ⟨(Series.send 1).comp l, fun b => congrArg (Series.send 1) (hl b)⟩
  have he : wheelRoot 1 = 1 := by
    apply Units.ext
    rw [coe_wheelRoot, PNat.one_coe, Nat.cast_one, div_one, q_one]
    rfl
  rw [Tab.mildAt_iff, PNat.one_coe, pow_one]
  apply Equiv.ext
  intro v
  obtain ⟨k, rfl⟩ := MarkedCharts.exists_pushSol D f F x u v
  apply Sol.ext
  intro b
  change wheel (Series.send 1 (l (F.act k⁻¹ b))) = Series.send 1 (l (F.act k⁻¹ b))
  rw [wheel_send, he, rescale_one]

theorem Pulls.heal [Finite G] {Q : EtRoot A} {c : A} (h : Pulls D f E g c Q.t Q.n)
    (hh : D.Healed f F) : E.Healed g F := by
  have := MarkedCharts.rootLaw
  apply RootLaw.heal
  intro p hp
  obtain ⟨x, hx⟩ := Tab.generic p hp
  refine ⟨x, hx, ?_⟩
  obtain ⟨s⟩ := (fibreTorsor D f F hh).nonempty x
  obtain ⟨β, hb⟩ := IsAlgClosed.exists_pow_nat_eq (x Q.t) (Nat.pos_of_ne_zero Q.ne)
  obtain ⟨φ, hφ⟩ := Pulls.rootMap (Q := Q) h hh
  obtain ⟨w, _, _⟩ := Sol.exists_tensor_pair (Q.lift _ β hb)
    (show Sol x (Fibre D f F) from s)
  obtain ⟨l, _, _, _, _, _, _, _, hl⟩ := hφ.map w.toRingHom
  rw [show w.toRingHom.comp (algebraMap A _) = x from RingHom.ext w.commutes] at hl
  exact bound_of_laurent l hl.mer

end SectionConjecture.LogBound.KummerPanel
