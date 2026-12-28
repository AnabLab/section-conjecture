import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Paths with a fixed second projection in an open chart

An open patch contains the entire fibre over the origin. Closedness of
the first projection lets us shrink the base once for every choice of the
other coordinate. Lift a path at the actual second coordinate of the
specified endpoint.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback

open Filter Topology

/-- Both endpoints are prescribed. In particular the path stays inside
the specified open chart even when the second factor is disconnected. -/
theorem common_connector {X Y Z A : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace A] [LocallyPathConnectedSpace X]
    (e : Z ≃ₜ X × Y) (closed : IsClosedMap (fun z => (e z).1))
    {j : A → Z} (embed : IsOpenEmbedding j) {W : Set A} (hw : IsOpen W)
    (o : X) (cover : ∀ z : Z, (e z).1 = o → ∃ a ∈ W, j a = z) :
    ∀ᶠ x in 𝓝 o, ∀ a b : A, (e (j a)).1 = o → (e (j b)).1 = x →
      (e (j a)).2 = (e (j b)).2 →
      ∃ p : C(unitInterval, A), p 0 = a ∧ p 1 = b ∧
        ∀ t, p t ∈ W ∧ (e (j (p t))).2 = (e (j b)).2 := by
  have near : ∀ᶠ x in 𝓝 o, ∀ z : Z, (e z).1 = x → z ∈ j '' W :=
    closed.eventually_nhds_fiber o fun z hz =>
      (embed.isOpenMap W hw).mem_nhds (cover z hz)
  obtain ⟨U, ⟨ho, conn⟩, sub⟩ := (path_connected_basis o).mem_iff.mp near
  filter_upwards [ho] with x hx a b ha hb same
  obtain ⟨p, inside⟩ := conn.joinedIn o (mem_of_mem_nhds ho) x hx
  let f (t : unitInterval) := e.symm (p t, (e (j b)).2)
  have hf : Continuous f := e.symm.continuous.comp (p.continuous.prodMk continuous_const)
  have lift (t : unitInterval) : ∃ q ∈ W, j q = f t :=
    sub (inside t) (f t) (congrArg Prod.fst (e.apply_symm_apply _))
  choose q hq eq using lift
  have cont : Continuous q := embed.isEmbedding.continuous_iff.mpr
    (show Continuous (j ∘ q) by rw [show j ∘ q = f from funext eq]; exact hf)
  have proj (t : unitInterval) : e (j (q t)) = (p t, (e (j b)).2) :=
    (congrArg e (eq t)).trans (e.apply_symm_apply _)
  refine ⟨⟨q, cont⟩, embed.injective (e.injective ?_), embed.injective (e.injective ?_),
    fun t => ⟨hq t, by have h := congrArg Prod.snd (proj t); exact h⟩⟩
  · exact (proj 0).trans (Prod.ext (p.source.trans ha.symm) same.symm)
  · exact (proj 1).trans (Prod.ext (p.target.trans hb.symm) rfl)

end SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback
