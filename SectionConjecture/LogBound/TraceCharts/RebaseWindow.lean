import SectionConjecture.LogBound.TraceCharts.RebasePoints

/-!
# Reindexing an entire window over the changed period reading

The comparison runs on the joint algebra before any window or
position is chosen. It keeps the same frequency multiplier.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence

variable {R N D Ω : Type} [CommRing R] [CommRing N] [CommRing D] [CommRing Ω]
  [Algebra R N] [Algebra N D] [Algebra R D] [IsScalarTower R N D]
  {f : R ≃+* R} {j : N ≃+* N} {J : D ≃+* D}
  (hj : ∀ x, j (algebraMap R N x) = algebraMap R N (f x))
  (hJ : ∀ x, J (algebraMap N D x) = algebraMap N D (j x))

include hj hJ in
/-- Rebase all markings at once and leave the window factor fixed. -/
theorem change_window {x y : R →+* Ω} (he : x.comp f.toRingHom = y)
    {ι α : Type} (u : ι ↪ Sol x D × α) :
    ∃ v : ι ↪ Sol y D × α, ∀ i, (v i).1.toRingHom = (u i).1.toRingHom.comp J.toRingHom ∧
      (v i).2 = (u i).2 := by
  have hd (a) : J (algebraMap R D a) = algebraMap R D (f a) := by
    rw [IsScalarTower.algebraMap_apply R N D, hJ, hj, ← IsScalarTower.algebraMap_apply]
  let e := RebasePoints.changeFibre (x := x) (y := y) (RingEquiv.refl Ω) J f hd
    (fun a => (RingHom.congr_fun he a).symm)
  refine ⟨u.trans (e.prodCongr (Equiv.refl α)).toEmbedding, fun i => ⟨?_, rfl⟩⟩
  rfl

/-- Use the same ordering at every parameter, including repetitions
of the same marking with different windows. -/
def WindowOrder {m : ℕ} (x : R →+* Ω) (Q : Fin m → D →+* Ω) : Prop :=
  ∀ {h w : ℕ} (order : Fin h ≃ Fin m × Fin w),
    ∃ e : Fin h ↪ Sol x D × Fin w, ∀ i,
      (e i).1.toRingHom = Q (order i).1 ∧ (e i).2 = (order i).2

theorem WindowOrder.over {m : ℕ} {x : R →+* Ω} {Q : Fin m → D →+* Ω}
    (h : WindowOrder x Q) (t : Fin m) (a : R) : Q t (algebraMap R D a) = x a := by
  let r : Fin m ≃ Fin m × Fin 1 := (Equiv.prodUnique _ _).symm
  obtain ⟨e, he⟩ := h r
  exact (RingHom.congr_fun (he t).1.symm _).trans ((e t).1.commutes a)

include hj hJ in
theorem WindowOrder.change {m : ℕ} {x y : R →+* Ω} {Q : Fin m → D →+* Ω}
    (h : WindowOrder x Q) (he : x.comp f.toRingHom = y) :
    WindowOrder y (fun t => (Q t).comp J.toRingHom) := by
  intro n w o
  obtain ⟨e, h₁⟩ := h o
  obtain ⟨e', h₂⟩ := change_window hj hJ he e
  exact ⟨e', fun i => ⟨(h₂ i).1.trans
    (congrArg (fun t : D →+* Ω => t.comp J.toRingHom) (h₁ i).1), (h₂ i).2.trans (h₁ i).2⟩⟩

end SectionConjecture.LogBound.TraceCharts
