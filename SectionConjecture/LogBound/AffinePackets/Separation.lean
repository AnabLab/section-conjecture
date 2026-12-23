import SectionConjecture.LogBound.AffinePackets.Graph

/-!
# Separating labelled lifts after specialization

For the complete-fibre argument in (12.3) one may extend a point to a
single auxiliary algebra containing every conjugate marking. Inverting
nonzero differences on generators keeps the resulting lifts distinct.
-/

open SAV IntermediateField

namespace SectionConjecture.LogBound.AffinePackets

noncomputable section

variable {E K H : Type} [Field E] [Field K] [Algebra E K]
  {U V : Subalgebra E K} {σ : H → K →ₐ[E] K}

/-- A common target for all labelled maps, preserving separation. -/
structure Separated (U : Subalgebra E K) (σ : H → K →ₐ[E] K) (V : Subalgebra E K) : Prop where
  maps : ∀ i, Set.MapsTo (σ i) U V
  apart : ∀ i j, i ≠ j → ∃ u : U, σ i u ≠ σ j u ∧ (σ i u - σ j u)⁻¹ ∈ V

namespace Separated

variable (D : Separated U σ V)

/-- The ith map of affine rings. -/
def branch (i : H) : U →ₐ[E] V :=
  ((σ i).comp U.val).codRestrict V fun u => D.maps i u.property

theorem branch_apply (i : H) (u : U) : (D.branch i u : K) = σ i u := rfl

/-- Pairwise separation over every point of the auxiliary algebra. -/
theorem injective {F : Type} [Field F] (g : V →+* F) :
    Function.Injective fun i => g.comp (D.branch i).toRingHom := by
  intro i j he
  by_contra hij
  obtain ⟨u, hn, hv⟩ := D.apart i j hij
  let v : V := ⟨_, hv⟩
  have hun : (D.branch i u - D.branch j u) * v = 1 :=
    Subtype.ext (mul_inv_cancel₀ (sub_ne_zero.mpr hn))
  have heq : g (D.branch i u) = g (D.branch j u) := DFunLike.congr_fun he u
  have h := congrArg g hun
  rw [map_mul, map_sub, heq, sub_self, zero_mul, map_one] at h
  exact zero_ne_one h

/-- A finite list of auxiliary coordinates may be included in advance. -/
theorem exists_over [Finite H] (σ : H → K →ₐ[E] K)
    {S W : Set K} (hs : S.Finite) (hw : W.Finite)
    (he : ∀ i j, Set.EqOn (σ i) (σ j) S → i = j) :
    ∃ V : Subalgebra E K, Algebra.FiniteType E V ∧ W ⊆ V ∧
      Separated (Algebra.adjoin E S) σ V := by
  let A := ⋃ i, σ i '' S
  let B := ⋃ i, ⋃ j, (fun z => (σ i z - σ j z)⁻¹) '' S
  let V := Algebra.adjoin E (W ∪ A ∪ B)
  have ha : A.Finite := Set.finite_iUnion fun i => hs.image _
  have hb : B.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun j => hs.image _
  have hm {x : K} (h : x ∈ W ∪ A ∪ B) : x ∈ V := Algebra.subset_adjoin h
  refine ⟨V, Algebra.FiniteType.adjoin_of_finite ((hw.union ha).union hb),
    fun _ h => hm (.inl (.inl h)), ?_, ?_⟩
  · intro i
    have hi : Algebra.adjoin E S ≤ V.comap (σ i) := by
      refine Algebra.adjoin_le fun x hx => hm (.inl (.inr ?_))
      exact Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩
    exact fun _ hx => hi hx
  · intro i j hij
    have hn := mt (he i j) hij
    unfold Set.EqOn at hn
    push Not at hn
    obtain ⟨z, hz, hne⟩ := hn
    exact ⟨⟨z, Algebra.subset_adjoin hz⟩, hne, hm (.inr (Set.mem_iUnion.mpr
      ⟨i, Set.mem_iUnion.mpr ⟨j, z, hz, rfl⟩⟩))⟩

end Separated

namespace Graph

open Marking

variable {F ι : Type} [Field F] [Algebra F K]
  {A : AbVar F} {L : IntermediateField F K} {h N : ℕ} [NeZero N]
  {E₀ : IntermediateField F K} {x : ι → K} (G : Graph E₀ x L)
  {D : Generic A L h N} (B : D.Charts)

/-- A representative of the embedding with the sign convention of (12.4). -/
def conjugate (D : Generic A L h N) (g : D.H) : K →ₐ[E₀] K := by
  let u := (D.onto g).choose⁻¹
  exact (E₀.fixingSubgroupEquiv ⟨u.val,
    (E₀.mem_fixingSubgroup_iff u.val).mpr fun _ hz =>
      (L.mem_fixingSubgroup_iff u.val).mp u.property _ ((le_sup_left.trans G.parameters_le) hz)⟩).toAlgHom

theorem conjugate_apply (g : D.H) (z : K) :
    G.conjugate D g z = (D.onto g).choose.val.symm z := rfl

theorem conjugate_fixed (g : D.H) {z : K} (hz : z ∈ L) :
    G.conjugate D g z = z :=
  (L.mem_fixingSubgroup_iff _).mp ((D.onto g).choose⁻¹).property z hz

theorem ring_le : (G.ring : Set K) ⊆ L := by
  intro z h
  have hz := algebra_adjoin_le_adjoin E₀ G.generators h
  have he : (adjoin E₀ G.generators).restrictScalars F = L :=
    (restrictScalars_adjoin_eq_sup F E₀ _).trans G.generates
  exact (show z ∈ L by rw [← he]; exact hz)

theorem separates [IsAlgClosed K] (i j : D.H)
    (he : Set.EqOn (G.conjugate D i) (G.conjugate D j) (G.generators ∪ B.entries)) :
    i = j := by
  apply B.bijective.1
  exact adjoin_algHom_ext L fun _ hz => he (Or.inr hz)

/-- Include all unmarked generators alongside the additional data. -/
theorem auxiliary [IsAlgClosed K] {W : Set K} (hw : W.Finite) :
    ∃ V : Subalgebra E₀ K, Algebra.FiniteType E₀ V ∧ W ⊆ V ∧ G.ring ≤ V ∧
      Separated (G.model B) (G.conjugate D) V := by
  obtain ⟨V, hv, hm, hd⟩ := Separated.exists_over (G.conjugate D)
    (G.finite.union B.finite) (hw.union G.finite) (G.separates B)
  exact ⟨V, hv, Set.subset_union_left.trans hm, Algebra.adjoin_le
    (Set.subset_union_right.trans hm), hd⟩

end Graph

end
end SectionConjecture.LogBound.AffinePackets
