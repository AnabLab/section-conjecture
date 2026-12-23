import SectionConjecture.LogBound.AffinePackets.Separation
import SectionConjecture.LogBound.AffinePackets.Open
import SectionConjecture.LogBound.Fibres.Dense

/-!
# All labelled lifts above the same unmarked point

Proposition 12.1 (`prop:two`). For the affine packet construction
a lift of the unmarked graph over each retained parameter value is
enough. The auxiliary algebra and exceptional polynomial do not depend
on those choices or on the closed point.
-/

open SAV IntermediateField
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.AffinePackets.Graph

open Marking Fibres

noncomputable section

variable {F K ι : Type} [Field F] [Field K] [Algebra F K]
  {A : AbVar F} {L E : IntermediateField F K} {h N : ℕ} [NeZero N]
  {x : ι → K} {G : Graph E x L}
  {D : Generic A L h N} {B : D.Charts}
  {s : Sample E (G.model B)} {disk : Set (ι → K)}

/-- A simultaneous target algebra for all conjugate markings. -/
structure Auxiliary (G : Graph E x L) (B : D.Charts) where
  V : Subalgebra E K
  [finite : Algebra.FiniteType E V]
  incl : G.ring ≤ V
  reference : G.model B ≤ V
  labels : Separated (G.model B) (G.conjugate D) V

attribute [instance] Auxiliary.finite

theorem Auxiliary.exists_for [IsAlgClosed K] (G : Graph E x L) (B : D.Charts)
    {W : Set K} (hw : W.Finite) :
    ∃ Y : Auxiliary G B, W ⊆ Y.V := by
  obtain ⟨V, hv, hw', hi, h⟩ := G.auxiliary B (hw.union B.finite)
  have hm : G.model B ≤ V :=
    Algebra.adjoin_le (Set.union_subset
      (Set.Subset.trans (show G.generators ⊆ G.ring from Algebra.subset_adjoin) hi)
      (Set.subset_union_right.trans hw'))
  exact ⟨⟨V, hi, hm, h⟩, Set.subset_union_left.trans hw'⟩

/-- Parameters inside the unmarked algebra. -/
def parameters (G : Graph E x L) : ι → G.ring := coords E x G.base

theorem unmarked_degree (G : Graph E x L) (hx : AlgebraicIndependent E x) :
    sheetDegree E G.parameters = (E ⊔ adjoin F (Set.range x)).relfinrank L := by
  rw [parameters, degree hx, ← restrictScalars_adjoin_eq_sup]
  change ((adjoin E (Set.range x)).restrictScalars F).relfinrank
    ((adjoin E G.generators).restrictScalars F) = _
  rw [restrictScalars_adjoin_eq_sup F E G.generators, G.generates]

namespace Auxiliary

variable (Y : Auxiliary G B)

/-- The point extending u still acts identically on the ground field. -/
private theorem enhance (u : G.ring →ₐ[E] K) (g : Y.V →+* K)
    (hg : ∀ y : G.ring, g (Subalgebra.inclusion Y.incl y) = u y) :
    ∃ v : Y.V →ₐ[E] K, ∀ y : G.ring, v (Subalgebra.inclusion Y.incl y) = u y := by
  have he (z : E) : g (algebraMap E Y.V z) = algebraMap E K z := by
    rw [← (Subalgebra.inclusion Y.incl).commutes z, hg, u.commutes]
  exact ⟨⟨g, he⟩, hg⟩

omit [NeZero N] in
private theorem same_parameters (u : G.ring →ₐ[E] K) (t : G.model B →+* K)
    (he : t.comp (algebraMap E (G.model B)) = E.val.toRingHom)
    (hb : u ∘ G.parameters = t ∘ G.coord B) (P : MvPolynomial ι E) :
    u (MvPolynomial.aeval G.parameters P) = t (MvPolynomial.aeval (G.coord B) P) := by
  have h : u.toRingHom.comp (MvPolynomial.aeval G.parameters).toRingHom =
      t.comp (MvPolynomial.aeval (R := E) (G.coord B)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.aeval_C, AlgHom.commutes]
      exact (DFunLike.congr_fun he z).symm
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        MvPolynomial.aeval_X]
      exact congrFun hb i
  exact DFunLike.congr_fun h P

/-- One nonzero element of the marked algebra suffices to lift an
arbitrarily chosen unmarked point over the same parameters as t. -/
theorem extension [CharZero F] [IsAlgClosed K] (hx : AlgebraicIndependent E x)
    (hd : 0 < (E ⊔ adjoin F (Set.range x)).relfinrank L) :
    ∃ a : G.model B, a ≠ 0 ∧
      ∀ (u : G.ring →ₐ[E] K) (t : G.model B →+* K),
        t.comp (algebraMap E (G.model B)) = E.val.toRingHom →
        u ∘ G.parameters = t ∘ G.coord B → t a ≠ 0 →
        ∃ v : Y.V →ₐ[E] K, ∀ y : G.ring, v (Subalgebra.inclusion Y.incl y) = u y := by
  have hu : 0 < sheetDegree E G.parameters := by rw [G.unmarked_degree hx]; exact hd
  obtain ⟨P, hp, hP⟩ := extension_open Y.incl _ hu
  refine ⟨MvPolynomial.aeval (G.coord B) P, ?_, ?_⟩
  · intro he
    exact hp (injective_sheetDegree (G.positive B hx hd) (he.trans (map_zero _).symm))
  intro u t he hb ht
  obtain ⟨g, hg⟩ := hP K u.toRingHom (by
    change u _ ≠ 0
    rw [same_parameters u t he hb]
    exact ht)
  exact Y.enhance u g hg

end Auxiliary

end
end SectionConjecture.LogBound.AffinePackets.Graph
