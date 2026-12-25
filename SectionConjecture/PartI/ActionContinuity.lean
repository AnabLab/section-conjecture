import SectionConjecture.PartI.LocalPairing

/-!
# Continuity of the actions on twists, restrictions and `ℚ_p[Γ/P]`

A `TopRep` only asks each `ρ g` to be continuous. Results on continuous cohomology with
non-discrete coefficients often need more: that the action map `G × V → V` is jointly continuous.
`Standard.rat_cup_inflation_eq_zero_of_restriction_eq_zero` assumes it (#1703), and
`cup_inflH2_eq_zero` (`GlobalImageLocal.lean`) supplies it for its coefficients: `ℚ_p[Γ/P](1)` and
`ℚ_p(2)` on `Π_v`, and `ℚ_p[Γ/PT](1)` on `G_k`. These are permutation or trivial modules,
restricted and twisted, and each step keeps the action continuous:

* `continuous_res_action`: restriction along a continuous homomorphism;
* `continuous_twistRep_action`: the twist `M(ψ)` by a continuous character `ψ`, and
  `continuous_res_twistRep_action`: the restriction of a twist `M(ψ)` along `f`, for which only
  `ψ ∘ f` needs to be continuous;
* `continuous_ratPermAction`: the action of `Γ` on `ℚ_p[Γ/H]` for an open subgroup `H`.
-/

namespace SectionConjecture

open TauCeti

open scoped Semidirect

/-- The action on the restriction `TopRep.res f X` along a continuous homomorphism `f` is
jointly continuous if the action on `X` is. -/
theorem continuous_res_action {R G H : Type*} [Ring R] [TopologicalSpace R] [Group G]
    [TopologicalSpace G] [Monoid H] [TopologicalSpace H] {X : TopRep R G} (f : H →* G)
    (hf : Continuous f) (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2) :
    Continuous fun x : H × (TopRep.res f X).V ↦ (TopRep.res f X).ρ x.1 x.2 :=
  hX.comp ((hf.comp continuous_fst).prodMk continuous_snd)

/-- The action on the twist `M(ψ)`, `x ↦ ψ(x) • M.ρ x`, is jointly continuous if the action on
`M` is and the character `ψ` is continuous as a function to `R`. -/
theorem continuous_twistRep_action {R E : Type} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (ψ : E →* Rˣ)
    (M : TopRep R E) (hψ : Continuous fun x ↦ ((ψ x : Rˣ) : R))
    (hM : Continuous fun x : E × M.V ↦ M.ρ x.1 x.2) :
    Continuous fun x : E × (twistRep ψ M).V ↦ (twistRep ψ M).ρ x.1 x.2 := by
  change Continuous fun x : E × M.V ↦ ((ψ x.1 : Rˣ) : R) • M.ρ x.1 x.2
  exact (hψ.comp continuous_fst).smul hM

/-- The action on the restriction of a twist `M(ψ)` along `f : H →* E` is jointly continuous if
the action on the restriction of `M` is and `ψ ∘ f` is continuous as a function to `R`. The
character `ψ` itself need not be continuous on `E`. -/
theorem continuous_res_twistRep_action {R E H : Type} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] (f : H →* E) (ψ : E →* Rˣ) (M : TopRep R E)
    (hψ : Continuous fun x ↦ ((ψ (f x) : Rˣ) : R))
    (hM : Continuous fun x : H × (TopRep.res f M).V ↦ (TopRep.res f M).ρ x.1 x.2) :
    Continuous fun x : H × (TopRep.res f (twistRep ψ M)).V ↦
      (TopRep.res f (twistRep ψ M)).ρ x.1 x.2 :=
  continuous_twistRep_action (ψ.comp f) (TopRep.res f M) hψ hM

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] {ρ : G →* ContinuousOut D} (p : ℕ) [Fact p.Prime]

/-- The action of `Γ` on `ℚ_p[Γ/H]`, the functions `Γ ⧸ H → ℚ_p`, is jointly continuous for an
open subgroup `H`: the coordinate of `γ • φ` at `x` is `φ (γ⁻¹ • x)`, and `Γ ⧸ H` is discrete. -/
theorem continuous_ratPermAction [IsTopologicalGroup (Gamma ρ)] (H : Subgroup (Gamma ρ))
    (hH : IsOpen (H : Set (Gamma ρ))) :
    Continuous fun z : Gamma ρ × (Gamma ρ ⧸ H → ℚ_[p]) ↦ ratPermAction p H z.1 z.2 := by
  have : DiscreteTopology (Gamma ρ ⧸ H) := QuotientGroup.discreteTopology hH
  change Continuous fun z : Gamma ρ × (Gamma ρ ⧸ H → ℚ_[p]) ↦ fun x ↦ z.2 (z.1⁻¹ • x)
  have hev : Continuous fun y : (Gamma ρ ⧸ H) × (Gamma ρ ⧸ H → ℚ_[p]) ↦ y.2 y.1 :=
    continuous_prod_of_discrete_left.mpr continuous_apply
  exact continuous_pi fun x ↦ hev.comp ((continuous_fst.inv.smul continuous_const).prodMk
    continuous_snd)

end SectionConjecture
