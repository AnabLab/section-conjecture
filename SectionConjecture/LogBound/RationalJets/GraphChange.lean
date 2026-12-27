import SectionConjecture.LogBound.RationalJets.Equivalence

/-!
# Extend the smooth change of jet coordinates by a rational graph

Lemma 12.2 and trperiod 628–643. Add the independent torus variables
to the ambient jet algebra and their defining equations to the list.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.RationalJets

open MvPolynomial Equations Equations.Jet

/-- The target of the original change stays fixed. No nonvanishing
hypothesis on the numerator or dependence on the order is required. -/
def GraphChangeGoal : Prop :=
  ∀ {σ τ κ ι : Type} {h n : ℕ}
    (P : Data ℂ σ τ) (x : σ → ℂ) (y : τ → ℂ) (f : κ → MvPolynomial σ ℂ)
    (E : Relations.System ℂ ι h) (a : ι → ℂ),
    (∀ j, aeval x (f j) = 0) → P.Defined x → P.Solves x y →
    Ambient.Change (n + 1) x f E a →
    Nonempty (Ambient.Change (n + 1) (Sum.elim x y) (P.graph f) E a)

namespace GraphChange

open Division.Evaluation

/-- The constant coefficient vanishes on the displacement ideal. -/
theorem constant_origin {σ : Type} {n : ℕ} {z : Ambient.Space ℂ σ (n + 1)}
    (hz : z ∈ Ambient.origin ℂ σ (n + 1)) : Ambient.constant σ n z = 0 := by
  have h : Ambient.origin ℂ σ (n + 1) ≤ RingHom.ker (Ambient.constant σ n) := by
    refine Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    exact constant_delta n j
  exact h hz

/-- An isomorphism of truncated local rings that keeps the old
coordinates also keeps the constant coefficient. -/
theorem residue_equiv {σ τ κ ρ : Type} {n : ℕ} {x : σ → ℂ} {y : τ → ℂ}
    {f : κ → MvPolynomial σ ℂ} {g : ρ → MvPolynomial (σ ⊕ τ) ℂ}
    (hf : ∀ j, aeval x (f j) = 0) (hg : ∀ j, aeval (Sum.elim x y) (g j) = 0)
    (e : Ring n x f →ₐ[ℂ] Ring n (Sum.elim x y) g)
    (he : ∀ j, e (input n x f j) = input n (Sum.elim x y) g (Sum.inl j)) (z : Ring n x f) :
    residue n hg (e z) = residue n hf z := by
  have h : (residue n hg).comp e = residue n hf := by
    apply RationalJets.ext
    intro j
    rw [AlgHom.comp_apply, he]
    exact (congrFun (residue_input n hg) (Sum.inl j)).trans
      (congrFun (residue_input n hf) j).symm
  exact DFunLike.congr_fun h z

/-- A generating tuple still generates after a surjective map of algebras. -/
theorem adjoin_comp {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (e : A →ₐ[ℂ] B) (he : Function.Surjective e) {z : ι → A}
    (hz : Algebra.adjoin ℂ (Set.range z) = ⊤) : Algebra.adjoin ℂ (Set.range (e ∘ z)) = ⊤ := by
  rw [Set.range_comp, ← AlgHom.map_adjoin, hz, Algebra.map_top]
  exact (AlgHom.range_eq_top _).mpr he

end GraphChange

open Division.Evaluation in
/-- Extend a smooth change of coordinates by a regular rational graph.
The old target tuple is transported along `Data.graph_iso` and lifted to
the ambient jets. It still generates the quotient, so every displacement
is a polynomial in it modulo the equations. -/
theorem graphChange : GraphChangeGoal := by
  intro σ τ κ ι h n P x y f E a hf hx hy F
  obtain ⟨e, he⟩ := P.graph_iso n hf hx hy
  have hg := hy.extend hf
  let c := Sum.elim x y
  let w : ι → Ring n c (P.graph f) := e ∘ project n x f ∘ F.value
  choose v hv using fun j => Ideal.Quotient.mkₐ_surjective ℂ
    (Ideal.span (Set.range (rows n c (P.graph f)))) (w j)
  have hw : project n c (P.graph f) ∘ v = w := funext hv
  have hgen : Algebra.adjoin ℂ (Set.range w) = ⊤ :=
    GraphChange.adjoin_comp e.toAlgHom e.surjective
      (F.image_generate (Ambient.nilpotent ℂ σ (n + 1)) (Ambient.generators ℂ σ (n + 1)))
  refine ⟨⟨v, fun j => ?_, fun j => ?_, fun j => ?_⟩⟩
  · have hc : Ambient.constant (σ ⊕ τ) n (v j) = a j := by
      have h₁ := GraphChange.constant_origin (F.at_centre j)
      rw [map_sub, AlgHom.commutes, sub_eq_zero] at h₁
      rw [← residue_project n hg, show project n c (P.graph f) (v j) = _ from hv j]
      exact (GraphChange.residue_equiv hf hg e.toAlgHom he _).trans h₁
    rw [← hc]
    exact (centre (σ ⊕ τ) n).reduce (v j)
  · apply Ideal.Quotient.eq_zero_iff_mem.mp
    change project n c (P.graph f) (aeval v (E.poly j)) = 0
    rw [comp_aeval_apply]
    change aeval (project n c (P.graph f) ∘ v) (E.poly j) = 0
    rw [hw]
    change aeval (fun i => e.toAlgHom ((project n x f ∘ F.value) i)) (E.poly j) = 0
    rw [← comp_aeval_apply, F.image_vanish j, map_zero]
  · have hm : project n c (P.graph f) (Ambient.delta ℂ (σ ⊕ τ) (n + 1) j) ∈
        Algebra.adjoin ℂ (Set.range w) := hgen ▸ Algebra.mem_top
    rw [Algebra.adjoin_range_eq_range_aeval] at hm
    obtain ⟨p, hp⟩ := hm
    refine ⟨p, Ideal.mem_sup_left (Ideal.Quotient.eq.mp ?_)⟩
    change project n c (P.graph f) _ = project n c (P.graph f) (aeval v p)
    rw [comp_aeval_apply]
    change _ = aeval (project n c (P.graph f) ∘ v) p
    rw [hw]
    exact hp.symm

end SectionConjecture.LogBound.RationalJets
