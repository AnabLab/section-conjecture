import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
import SectionConjecture.Standard.CoinducedAcyclicContraction

/-!
# The coinduced module `C(G, X)` is acyclic for closed subgroups

For a profinite group `G`, a topological representation `X` of `G` on which `G` acts continuously,
and a closed subgroup, given as an injective continuous `j : N → G` from a compact group, the
coinduced module `C(G, X)` has no continuous cohomology over `N` in positive degrees
(`subsingleton_continuousCohomology_res_coind₁`). It is the acyclicity used by the dimension shift
in `Foundations/ContinuousCoinduction.lean`, for `N` and, with `j = id`, for `G`.
-/

namespace SectionConjecture.Standard

/-- **Standard result.** Let `G` be a profinite group, `j : N → G` an injective continuous
homomorphism from a compact group `N`, which identifies `N` with a closed subgroup of `G`, and `X`
a topological representation of `G` over a topological ring `k` on which `G` acts continuously:
the action map `G × X → X` is continuous (`hX`). Then the coinduced module `C(G, X)`
(`X.coind₁`, with `(g • F) x = g • F (g⁻¹ x)`) is acyclic for `N`: `Hⁱ(N, C(G, X)) = 0` for
continuous cochains, for every `i ≥ 1`. For `j = id` this is the acyclicity of `C(G, X)` for `G`.

The map `F ↦ (x ↦ x⁻¹ • F x)` identifies `C(G, X)` with `C(G, X)` under left translation, both
directions being continuous by `hX`. A continuous section of `G → j(N)\G` (L. Ribes and
P. Zalesskii, *Profinite Groups*, 2nd ed., Springer, 2010, Prop. 2.2.2;
`TauCeti.exists_continuous_rightCosetFactorization`) gives a homeomorphism `G ≅ N × j(N)\G`
compatible with left translation by `N`, so that, by the exponential law,
`C(G, X) ≅ C(N, C(j(N)\G, X))` is coinduced from the trivial subgroup of `N`, and such modules
have no cohomology in positive degrees (J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of
Number Fields*, 2nd ed., Springer, 2008, (1.3.7), and Ch. II, §7 for continuous cochains with
topological coefficients; J.-P. Serre, *Galois Cohomology*, Springer, 1997, Ch. I, §2.5).

Searched Mathlib, TauCeti and openai/math: TauCeti proves the acyclicity of coinduced modules
(`TauCeti.ContCohomology.subsingleton_continuousCohomology_discreteCoind_bot`) and Shapiro's
lemma for discrete modules only, and Mathlib's `ContinuousCohomology` has no vanishing result for
`TopRep.coind₁`.

This needs further decomposition. -/
theorem subsingleton_continuousCohomology_res_coind₁ {G N : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [CompactSpace N]
    (j : N →ₜ* G) (hj : Function.Injective j)
    {k : Type} [Ring k] [TopologicalSpace k] (X : TopRep.{0} k G)
    (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2) (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1) (TopRep.res (j : N →* G) X.coind₁)) := by
  -- `j` is a homeomorphism onto its closed range `H`
  have : T2Space N := T2Space.of_injective_continuous hj j.continuous
  let H : Subgroup G := (j : N →* G).range
  have hH : IsClosed (H : Set G) := by
    rw [MonoidHom.coe_range]
    exact (isCompact_range j.continuous).isClosed
  let e₀ : N ≃* H := MonoidHom.ofInjective hj
  let e : N ≃ₜ H := (j.continuous.subtype_mk _ : Continuous e₀).homeoOfEquivCompactToT2
    (f := e₀.toEquiv)
  -- a continuous `w : G → H` with `w (h * y) = h * w y`, read in `N`
  obtain ⟨w, -, hw, -, -, hwh, -, -⟩ := TauCeti.exists_continuous_rightCosetFactorization H hH
  refine CoindContraction.subsingleton_continuousCohomology (j := (j : N →* G)) (X := X)
    (w := fun y ↦ e.symm (w y)) (e.symm.continuous.comp hw) (fun g y ↦ e.injective ?_) n
  change e₀ (e₀.symm (w (j g * y))) = e₀ (g * e₀.symm (w y))
  rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  exact hwh (e₀ g) y

end SectionConjecture.Standard
