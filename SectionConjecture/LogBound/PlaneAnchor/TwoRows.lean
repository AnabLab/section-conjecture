import SectionConjecture.LogBound.PlaneAnchor.Denominator

/-!
# Choosing two rows in order

First impose a Zariski open condition on the pair. The denominator has
to satisfy a further generic condition. Only after fixing this row do we
need a nonempty open of numerators inside its fibre. Both rows descend.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.RowSelection

open AlgebraicGeometry Filter OAI.NumberTheory.Transcendence.Groups

variable {K ι : Type} [Field K] [Infinite K] [Fintype ι]

omit [Fintype ι] in
theorem inter_nonempty {U V : Set (ι → ℂ)}
    (hu : ZOpen U) (hv : ZOpen V) (u : U.Nonempty) (v : V.Nonempty) :
    (U ∩ V).Nonempty := by
  simpa only [Set.univ_inter] using zIrreducible_univ_pi_complex.nonempty_inter hu hv
    (by simpa only [Set.univ_inter] using u) (by simpa only [Set.univ_inter] using v)

theorem choose_one (H : Inputs) (σ : K →+* ℂ)
    {U : Set (ι → ℂ)} (hu : ZOpen U) (hU : U.Nonempty)
    {P : (ι → ℂ) → Prop} (hp : ∀ᶠ c in generalCoefficients ι ℂ, P c) :
    ∃ c : ι → K, σ ∘ c ∈ U ∧ P (σ ∘ c) := by
  obtain ⟨p, hne, h⟩ := eventually_generalCoefficients.mp hp
  have ho := (regular_id.mv_eval p).zOpen_ne_zero
  have hn : {x | MvPolynomial.eval x p ≠ 0}.Nonempty :=
    (eventually_eval_ne_zero hne).exists
  have hs := inter_nonempty hu ho hU hn
  have hπ := (hu.inter ho).preimage
    (regular_fst : Regular (Prod.fst : (ι → ℂ) × (ι → ℂ) → (ι → ℂ)))
  obtain ⟨x, hx⟩ := hs
  obtain ⟨c, _, h₀, _⟩ := H.joining σ (Empty.elim : Empty → ι → ℂ)
    (fun a => a.elim) (fun a => a.elim) hπ ⟨(x, x), hx⟩
  exact ⟨c, h₀.1, h _ h₀.2⟩

/-- No uniform polynomial defining the numerator condition is required.
The numerator open may depend on the denominator. -/
theorem sequential (H : Inputs) (σ : K →+* ℂ)
    {W : Set ((ι → ℂ) × (ι → ℂ))} (hw : ZOpen W) (hne : W.Nonempty)
    {P : (ι → ℂ) → Prop} (hp : ∀ᶠ c in generalCoefficients ι ℂ, P c)
    {Q : (ι → ℂ) → (ι → ℂ) → Prop}
    (hq : ∀ c, P c → ∃ V : Set (ι → ℂ), ZOpen V ∧ V.Nonempty ∧
      ∀ᶠ d in generalCoefficients ι ℂ, d ∈ V → Q c d) :
    ∃ c d : ι → K, (σ ∘ c, σ ∘ d) ∈ W ∧ P (σ ∘ c) ∧ Q (σ ∘ c) (σ ∘ d) := by
  obtain ⟨⟨c₀, d₀⟩, h₀⟩ := hne
  have he := hw.preimage (regular_id'.prodMk (regular_const (y := d₀)))
  obtain ⟨c, hc, hpc⟩ := choose_one H σ he ⟨c₀, h₀⟩ hp
  obtain ⟨V, hv, hvn, hq'⟩ := hq _ hpc
  have hu := hw.preimage ((regular_const (y := σ ∘ c)).prodMk regular_id')
  obtain ⟨d, ⟨hd, hd'⟩, hqd⟩ := choose_one H σ (hu.inter hv)
    (inter_nonempty hu hv ⟨d₀, hc⟩ hvn) hq'
  exact ⟨c, d, hd, hpc, hqd hd'⟩

end SectionConjecture.LogBound.PlaneAnchor.RowSelection
