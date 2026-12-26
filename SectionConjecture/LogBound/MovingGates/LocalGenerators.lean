import OAI.NumberTheory.Transcendence.Arith.Local.Place
import Mathlib.Analysis.Normed.Field.Krasner

/-!
# Accommodating a finite local field before the multiple

Proof-ArcField §1. Approximate each of the finitely many generators
by a global algebraic number closer than any distinct conjugate.
Krasner's lemma puts the local field inside the closure of the
resulting finite extension of the original coefficient field.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Ground

noncomputable section

open OAI.NumberTheory.Transcendence Arith IntermediateField Filter
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]

private theorem approximate (x : PadicAlgCl p) :
    ∃ a : k, x ∈ ℚ_[p]⟮algebraMap k (PadicAlgCl p) a⟯ := by
  let : IsAlgClosure ℚ k := ⟨inferInstance, inferInstance⟩
  let e := IsAlgClosure.equiv ℚ qbar k
  let ξ := (algebraMap k (PadicAlgCl p)).comp e.toRingEquiv.toRingHom
  have hd : DenseRange ξ := Local.denseRange_qbar ξ
  have hx : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  let f := minpoly ℚ_[p] x
  have hn : ∀ᶠ y in 𝓝 x, ∀ z ∈ f.rootSet (PadicAlgCl p) \ {x}, ‖x - y‖ < ‖x - z‖ := by
    refine (f.rootSet_finite _).sdiff.eventually_all.mpr fun z hz => ?_
    have ht : Continuous (fun y : PadicAlgCl p => ‖x - y‖) := by fun_prop
    exact ht.continuousAt.eventually (gt_mem_nhds
      (by simpa using norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz.2))))
  obtain ⟨U, hu, ho, hxU⟩ := mem_nhds_iff.mp hn
  obtain ⟨a, ha⟩ := hd.exists_mem_open ho ⟨x, hxU⟩
  refine ⟨e a, IsKrasner.krasner (minpoly.irreducible hx).separable (IsAlgClosed.splits _)
    (Algebra.IsIntegral.isIntegral _) fun z hz hne => ?_⟩
  exact hu ha z ⟨(isConjRoot_iff_mem_minpoly_rootSet hx).mp hz, hne.symm⟩

/-- Choose the global field using only the fixed algebraic data and
the given local generators. -/
theorem exists_field (K : IntermediateField ℚ k) [FiniteDimensional ℚ K]
    (J : Finset (PadicAlgCl p)) :
    ∃ F : IntermediateField ℚ k, K ≤ F ∧ FiniteDimensional ℚ F ∧
      ∀ x ∈ adjoin ℚ_[p] (J : Set (PadicAlgCl p)),
        x ∈ closure (Set.range ((algebraMap k (PadicAlgCl p)).comp F.val.toRingHom)) := by
  classical
  choose a ha using fun x : PadicAlgCl p => approximate (k := k) x
  let L := adjoin ℚ (↑(J.image a) : Set k)
  let F := K ⊔ L
  have : FiniteDimensional ℚ L := finiteDimensional_adjoin fun t _ => Algebra.IsIntegral.isIntegral t
  refine ⟨F, le_sup_left, finiteDimensional_sup K L, ?_⟩
  let g := (algebraMap k (PadicAlgCl p)).comp F.val.toRingHom
  let S := g.fieldRange.topologicalClosure
  have hp (x : ℚ_[p]) : algebraMap ℚ_[p] (PadicAlgCl p) x ∈ S := by
    refine (Padic.denseRange_ratCast p).induction_on x
      (g.fieldRange.isClosed_topologicalClosure.preimage (continuous_algebraMap ..)) fun r => ?_
    rw [map_ratCast]
    exact g.fieldRange.le_topologicalClosure ⟨r, map_ratCast g r⟩
  let E : IntermediateField ℚ_[p] (PadicAlgCl p) :=
    { S with algebraMap_mem' := hp, inv_mem' := fun _ hy => S.inv_mem hy }
  suffices he : adjoin ℚ_[p] (J : Set (PadicAlgCl p)) ≤ E from fun _ h => he h
  refine adjoin_le_iff.mpr fun x hx => ?_
  have hL : a x ∈ L := subset_adjoin ℚ _ (Finset.mem_image_of_mem a hx)
  have hF : a x ∈ F := (show L ≤ F from le_sup_right) hL
  have hE : algebraMap k (PadicAlgCl p) (a x) ∈ E :=
    g.fieldRange.le_topologicalClosure ⟨⟨a x, hF⟩, rfl⟩
  exact (adjoin_simple_le_iff.mpr hE) (ha x)

end
end SectionConjecture.LogBound.MovingGates.Radial.Ground
