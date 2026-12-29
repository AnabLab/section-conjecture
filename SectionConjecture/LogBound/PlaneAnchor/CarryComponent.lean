import SectionConjecture.LogBound.PlaneAnchor.ComponentBasis
import OAI.NumberTheory.Transcendence.Geo.Betti.PullH

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

/-- Transport the loops of the normalized complex fibre and their
integral dual basis to the fibre in the incidence diagram, with the
component indices determined by the smooth marking. C2.5 of #2721,
trperiod, Lemma `lem:gen`. -/
theorem carry_component {X Y B B' : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [DecidableEq B] [DecidableEq B'] {S : Set X} {T : Set Y}
    (h : X ≃ₜ Y) (e : B' ≃ B) (avoid : ∀ x, h x ∈ T → x ∈ S)
    (A : ComponentBasis B S) :
    ∃ F : ComponentBasis B' T, F.x = h A.x ∧
      (∀ i t, F.q i t = h (A.q (e i) t)) ∧
      ∀ i, (pull ℤ (⟨h, h.continuous⟩ : C(X, Y))).H 1 (F.α i) = A.α (e i) := by
  let f : C(X, Y) := ⟨h, h.continuous⟩
  let L : cohom ℤ Y 1 ≃ₗ[ℤ] cohom ℤ X 1 :=
    LinearEquiv.ofBijective (pullH ℤ f 1) (pullH_bijective ℤ f h.isHomeomorph 1)
  have hL (a : cohom ℤ X 1) : (pull ℤ f).H 1 (L.symm a) = a := by
    rw [← pullH_apply]
    exact L.apply_symm_apply a
  have hα (j : B') : ((A.α.reindex e.symm).map L.symm) j = L.symm (A.α (e j)) := by
    rw [Module.Basis.map_apply, Module.Basis.reindex_apply, Equiv.symm_symm]
  refine ⟨⟨(A.α.reindex e.symm).map L.symm, h A.x, fun hx => A.hx (avoid _ hx),
    fun i => (A.q (e i)).map h.continuous, fun i t ht => A.avoids (e i) t (avoid _ ht),
    fun i j => ?_⟩, rfl, fun i t => rfl, fun i => ?_⟩
  · have key : loopValue ((A.q (e i)).map h.continuous) (L.symm (A.α (e j))) =
        loopValue (A.q (e i)) (A.α (e j)) := by
      rw [← loopValue_pull f (A.q (e i)) (L.symm (A.α (e j))), hL]
    rw [hα, key, ← A.read]
    simp only [Matrix.one_apply, e.injective.eq_iff]
  · change (pull ℤ f).H 1 (((A.α.reindex e.symm).map L.symm) i) = _
    rw [hα, hL]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
