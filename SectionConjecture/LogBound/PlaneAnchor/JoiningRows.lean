import OAI.NumberTheory.Transcendence.Groups.Affine.Descent
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Joining rows over the ground field

We impose the finite nonvanishing and separation conditions on the joining divisor and
choose both coefficient rows over an infinite ground field. This is C2.1 of the pointed
plane projection in issue #2721, as formulated in issue #3243.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Projection

open OAI.NumberTheory.Transcendence.Groups

namespace JoiningRows

/-- A finite family of opens meeting an irreducible set has a common point in that set. -/
theorem nonempty_iInter {X β : Type} [Preaffine X] [Finite β] {s : Set X}
    (hs : ZIrreducible s) (V : β → Set X) (hv : ∀ b, ZOpen (V b))
    (hn : ∀ b, (s ∩ V b).Nonempty) : (s ∩ ⋂ b, V b).Nonempty := by
  classical
  by_contra h
  have hsub : s ⊆ ⋃ b, (V b)ᶜ := by
    intro x hx
    by_contra hx'
    simp only [Set.mem_iUnion, Set.mem_compl_iff, not_exists, not_not] at hx'
    exact h ⟨x, hx, Set.mem_iInter.mpr hx'⟩
  obtain ⟨b, hb⟩ := hs.subset_iUnion (fun b ↦ (hv b).compl) hsub
  obtain ⟨x, hx, hx'⟩ := hn b
  exact hb hx hx'

/-- Every nonempty open in a product of coordinate spaces meets the ground-field grid. -/
theorem meet_grid {K ι : Type} [Field K] [Infinite K] (σ : K →+* ℂ)
    {U : Set ((ι → ℂ) × (ι → ℂ))} (hu : ZOpen U) (hne : U.Nonempty) :
    ∃ c d : ι → K, (σ ∘ c, σ ∘ d) ∈ U := by
  classical
  let S : Set (ι → ℂ) := {v | ∀ i, v i ∈ Set.range σ}
  have hS : zClosure S = Set.univ :=
    zClosure_pi_grid (fun _ ↦ Set.infinite_range_of_injective σ.injective)
  have hSS : zClosure (S ×ˢ S) = Set.univ := by
    rw [zClosure_prod, hS, Set.univ_prod_univ]
  have hp : (U ∩ zClosure (S ×ˢ S)).Nonempty := by
    simpa only [hSS, Set.inter_univ] using hne
  obtain ⟨p, hp⟩ := zClosure_nonempty.mp (hp.mono hu.inter_zClosure)
  choose c hc using hp.2.1
  choose d hd using hp.2.2
  have hc' : σ ∘ c = p.1 := funext hc
  have hd' : σ ∘ d = p.2 := funext hd
  exact ⟨c, d, by simpa only [hc', hd'] using hp.1⟩

end JoiningRows

/-- Impose the finite conditions at the joining divisor and choose both
coefficient rows over the given ground field, even if U is only given over ℂ. -/
theorem joining_rows {K ι α : Type} [Field K] [Infinite K] [Fintype ι] [Finite α]
    (σ : K →+* ℂ) (e : α → ι → ℂ)
    (one : ∀ a, ∃ c, c ⬝ᵥ e a ≠ 0)
    (two : ∀ a b, a ≠ b → Function.Surjective fun c => (c ⬝ᵥ e a, c ⬝ᵥ e b))
    {U : Set ((ι → ℂ) × (ι → ℂ))} (hu : ZOpen U) (hne : U.Nonempty) :
    ∃ c d : ι → K, (σ ∘ c, σ ∘ d) ∈ U ∧
      (∀ a, (σ ∘ c) ⬝ᵥ e a ≠ 0) ∧
      (∀ a b, a ≠ b →
        ((σ ∘ c) ⬝ᵥ e a) * ((σ ∘ d) ⬝ᵥ e b) ≠
          ((σ ∘ c) ⬝ᵥ e b) * ((σ ∘ d) ⬝ᵥ e a)) := by
  classical
  let P := (ι → ℂ) × (ι → ℂ)
  have hirr : ZIrreducible (Set.univ : Set P) := by
    simpa only [Set.univ_prod_univ] using
      zIrreducible_univ_pi_complex.prod (zIrreducible_univ_pi_complex (ι := ι))
  have hr (a : α) : Regular (fun p : P ↦ p.1 ⬝ᵥ e a) :=
    regular_fst.dotProduct regular_const
  have hs (a : α) : Regular (fun p : P ↦ p.2 ⬝ᵥ e a) :=
    regular_snd.dotProduct regular_const
  let V (a : α) : Set P := {p | p.1 ⬝ᵥ e a ≠ 0}
  have hv (a : α) : ZOpen (V a) := (hr a).zOpen_ne_zero
  have hvn (a : α) : (V a).Nonempty := by
    obtain ⟨c, hc⟩ := one a
    exact ⟨(c, 0), hc⟩
  let β := {ab : α × α // ab.1 ≠ ab.2}
  let W (ab : β) : Set P :=
    {p | (p.1 ⬝ᵥ e ab.val.1) * (p.2 ⬝ᵥ e ab.val.2) ≠
      (p.1 ⬝ᵥ e ab.val.2) * (p.2 ⬝ᵥ e ab.val.1)}
  have hw (ab : β) : ZOpen (W ab) := by
    simpa only [W, sub_ne_zero] using (((hr ab.val.1).mul (hs ab.val.2)).sub
      ((hr ab.val.2).mul (hs ab.val.1))).zOpen_ne_zero
  have hwn (ab : β) : (W ab).Nonempty := by
    obtain ⟨c, hc⟩ := two ab.val.1 ab.val.2 ab.prop (1, 0)
    obtain ⟨d, hd⟩ := two ab.val.1 ab.val.2 ab.prop (0, 1)
    refine ⟨(c, d), ?_⟩
    have hc1 : c ⬝ᵥ e ab.val.1 = 1 := congrArg Prod.fst hc
    have hc2 : c ⬝ᵥ e ab.val.2 = 0 := congrArg Prod.snd hc
    have hd1 : d ⬝ᵥ e ab.val.1 = 0 := congrArg Prod.fst hd
    have hd2 : d ⬝ᵥ e ab.val.2 = 1 := congrArg Prod.snd hd
    simp [W, hc1, hc2, hd1, hd2]
  have hvall : ZOpen (⋂ a, V a) := zOpen_iInter hv
  have hwnall : ZOpen (⋂ ab, W ab) := zOpen_iInter hw
  have hvalln : (⋂ a, V a).Nonempty := by
    simpa only [Set.univ_inter] using
      JoiningRows.nonempty_iInter hirr V hv (fun a ↦ by simpa using hvn a)
  have hwalln : (⋂ ab, W ab).Nonempty := by
    simpa only [Set.univ_inter] using
      JoiningRows.nonempty_iInter hirr W hw (fun ab ↦ by simpa using hwn ab)
  have hboth : ((⋂ a, V a) ∩ ⋂ ab, W ab).Nonempty := by
    simpa only [Set.univ_inter] using hirr.nonempty_inter hvall hwnall
      (by simpa using hvalln) (by simpa using hwalln)
  have hall : (U ∩ ((⋂ a, V a) ∩ ⋂ ab, W ab)).Nonempty := by
    simpa only [Set.univ_inter] using hirr.nonempty_inter hu (hvall.inter hwnall)
      (by simpa using hne) (by simpa using hboth)
  obtain ⟨c, d, hU, hV, hW⟩ :=
    JoiningRows.meet_grid σ (hu.inter (hvall.inter hwnall)) hall
  refine ⟨c, d, hU, ?_, ?_⟩
  · exact Set.mem_iInter.mp hV
  · intro a b hab
    exact Set.mem_iInter.mp hW ⟨(a, b), hab⟩

end SectionConjecture.LogBound.PlaneAnchor.Projection
