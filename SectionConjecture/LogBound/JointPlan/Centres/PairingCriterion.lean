import Mathlib.Combinatorics.Hall.Basic
import SectionConjecture.LogBound.JointPlan.Centres.LiftPairing

/-!
# Pairings with prescribed allowed pairs

Hall's condition on the two full complex fibres characterizes when a
geometric pairing can use only allowed pairs in the lift construction
of `trmark.tex` 119–160 and `trsync.tex` 112–131.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence
open scoped Classical

attribute [local instance] fibreFintype

/-- The full algebraic fibres can be paired so that every pair satisfies `R`
at the chosen complex place exactly when every finite subset of the common
complex fibre has at least as many allowed neighbours in the arc fibre.
This gives the finite pairing criterion for `trmark.tex` 119–160 and
`trsync.tex` 112–131. -/
theorem exists_lift_pairing_iff {S E k : Type} [CommRing S] [CommRing E] [Algebra S E]
    [Field k] [IsAlgClosed k] [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E]
    (b a : ℕ → S →+* k) (v : ℕ → k →+* ℂ)
    (R : ∀ i, Sol ((v i).comp (b i)) E → Sol ((v i).comp (a i)) E → Prop) :
    (∀ i (A : Finset (Sol ((v i).comp (b i)) E)),
      A.card ≤ (Finset.univ.filter fun y => ∃ x ∈ A, R i x y).card) ↔
    ∃ e : ∀ i, Sol (b i) E ≃ Sol (a i) E, ∀ i x, R i (x.map (v i)) ((e i x).map (v i)) := by
  let eb (i : ℕ) := liftsAt (E := E) (b i) (v i)
  let ea (i : ℕ) := liftsAt (E := E) (a i) (v i)
  constructor
  · intro h
    have matching (i : ℕ) : ∃ g : Sol ((v i).comp (b i)) E ≃ Sol ((v i).comp (a i)) E,
        ∀ x, R i x (g x) := by
      obtain ⟨f, hf, hr⟩ :=
        (Fintype.all_card_le_filter_rel_iff_exists_injective (R i)).mp (h i)
      have hbij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by rw [Sol.card, Sol.card]⟩
      exact ⟨Equiv.ofBijective f hbij, hr⟩
    choose g hg using matching
    refine ⟨fun i => (eb i).trans ((g i).trans (ea i).symm), ?_⟩
    intro i x
    change R i (eb i x) (ea i ((ea i).symm (g i (eb i x))))
    simpa only [Equiv.apply_symm_apply] using hg i (eb i x)
  · rintro ⟨e, he⟩ i
    let g := ((eb i).symm.trans (e i)).trans (ea i)
    refine (Fintype.all_card_le_filter_rel_iff_exists_injective (R i)).mpr
      ⟨g, g.injective, fun x => ?_⟩
    have hx := he i ((eb i).symm x)
    change R i (eb i ((eb i).symm x)) (g x) at hx
    simpa only [Equiv.apply_symm_apply] using hx

end
end SectionConjecture.LogBound.JointPlan.Centres
