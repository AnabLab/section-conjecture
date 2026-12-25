import SectionConjecture.Foundations.ContinuousCoinduction
import SectionConjecture.Standard.CocycleRepresentatives

/-!
# Inflation–restriction in degree one for topological coefficients

For a continuous surjection `f : G → Q` from a compact group onto a Hausdorff group, with kernel
`N`, and a topological representation `X` of `G` on which `G` acts continuously, a class of
`H¹(G, X)` that restricts to zero on `N` is inflated from `H¹(Q, X^N)`
(`exists_inflation_eq_of_restriction_eq_zero`). Here `X^N` is the representation
`Foundations.ContinuousCoinduction.invQ f hf X` of `Q` on the invariants of `N`.

The proof works with continuous one-cocycles (`Standard.contZ1`): a continuous one-cocycle of `G`
that vanishes on `N` descends to a continuous one-cocycle of `Q` with values in `X^N`
(`exists_contZ1_invQ_of_eq_zero_of_mem_ker`).
-/

namespace SectionConjecture.Standard

open CategoryTheory SectionConjecture.Foundations.ContinuousCoinduction

section Descent

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  {Q : Type} [Group Q] [TopologicalSpace Q] [T2Space Q]
  (f : G →ₜ* Q) (hf : Function.Surjective f)

/-- A continuous one-cocycle `c` of `G` that vanishes on `N = ker f` descends along `f`: it is
`g ↦ d (f g)` for a continuous one-cocycle `d` of `Q` with values in the invariants
`X^N = invQ f hf X`. Indeed `c (g * s) = c g` and `c (s * g) = s • c g` for `s ∈ N`, so `c` is
constant on the fibres of `f` and takes values in `X^N` (`N` is normal); and `f` is a quotient
map, as `G` is compact and `Q` Hausdorff. -/
theorem exists_contZ1_invQ_of_eq_zero_of_mem_ker (X : TopRep.{0} k G) (c : contZ1 X)
    (hc : ∀ s ∈ (f : G →* Q).ker, (c : G → X) s = 0) :
    ∃ d : contZ1 (invQ f hf X), ∀ g, ((d : Q → invQ f hf X) (f g) : X) = (c : G → X) g := by
  obtain ⟨hcont, hcoc⟩ := mem_contZ1_iff.mp c.2
  have hmul (g s : G) (hs : s ∈ (f : G →* Q).ker) : (c : G → X) (g * s) = (c : G → X) g := by
    rw [hcoc, hc s hs, map_zero, add_zero]
  have hfib (g g' : G) (h : f g = f g') : (c : G → X) g' = (c : G → X) g := by
    have hs : g⁻¹ * g' ∈ (f : G →* Q).ker := by
      simp [MonoidHom.mem_ker, h]
    rw [← hmul g _ hs, mul_inv_cancel_left]
  have hinv (g : G) : (c : G → X) g ∈ (X.ρ.restrict (f : G →* Q).ker.subtype).invariants := by
    rw [ContRepresentation.mem_invariants_restrict]
    intro s hs
    have hs' : f s = 1 := hs
    have hsg : (c : G → X) (s * g) = X.ρ s ((c : G → X) g) := by
      rw [hcoc, hc s hs, zero_add]
    rw [← hsg]
    exact hfib g (s * g) (by rw [map_mul, hs', one_mul])
  let e : G → invQ f hf X := fun g ↦ ⟨(c : G → X) g, hinv g⟩
  let d : Q → invQ f hf X := fun q ↦ e (Function.surjInv hf q)
  have hde (g : G) : d (f g) = e g :=
    Subtype.ext (hfib g _ (Function.surjInv_eq hf (f g)).symm)
  have hq : Topology.IsQuotientMap f := f.continuous.isClosedMap.isQuotientMap f.continuous hf
  have hd : Continuous d := by
    rw [hq.continuous_iff, show d ∘ f = e from funext hde]
    exact continuous_induced_rng.2 hcont
  have hdcoc (q q' : Q) : d (q * q') = d q + (invQ f hf X).ρ q (d q') := by
    obtain ⟨g, rfl⟩ := hf q
    obtain ⟨g', rfl⟩ := hf q'
    apply Subtype.ext
    rw [← map_mul, hde, hde, hde, Submodule.coe_add]
    change (c : G → X) (g * g') = (c : G → X) g + ((invRep f hf X (f g) (e g') : _) : X)
    rw [invRep_apply, hcoc]
  exact ⟨⟨d, hd, hdcoc⟩, fun g ↦ congrArg Subtype.val (hde g)⟩

end Descent

/-- **Standard result.** Inflation–restriction in degree one. Let `f : G → Q` be a continuous
surjection from a compact group onto a Hausdorff group, whose kernel `N` is the image of
`j : N → G` (`hjf`), and let `X` be a topological representation of `G` on which `G` acts
continuously: the action map `G × X → X` is continuous (`hX`). Then every class of `H¹(G, X)`
whose restriction to `N` vanishes is inflated from `H¹(Q, X^N)`, that is, the sequence
`H¹(Q, X^N) → H¹(G, X) → H¹(N, X)` is exact. Here `X^N = invQ f hf X` is the representation of
`Q = G ⧸ N` on the invariants of `N`, and inflation is the map induced by `f` and the inclusion
`invQι f hf X : X^N → X`.

A continuous cocycle `c` whose restriction to `N` is the coboundary of `x ∈ X` becomes zero on `N`
after subtracting the coboundary of `x` (a continuous cochain, by `hX`). It is then constant on
the cosets of `N`, takes values in `X^N`, and descends to a continuous cocycle of `Q`, as `f` is a
quotient map (`G` is compact and `Q` Hausdorff). J. Neukirch, A. Schmidt and K. Wingberg,
*Cohomology of Number Fields*, 2nd ed., Springer, 2008, (1.6.7), for discrete modules; the argument
is the same for continuous cochains with values in a topological module.

The proof uses this project's degree-one comparison of continuous one-cocycles with
`continuousCohomology 1`: `Standard.cocycleClass_surjective`,
`Standard.coboundary_of_cocycleClass_eq_zero` and `Standard.map_cocycleClass`.

Proof: from `Standard.exists_contZ1_invQ_of_eq_zero_of_mem_ker` and
`Foundations.ContinuousCoinduction.continuous_invQ_action`. -/
theorem exists_inflation_eq_of_restriction_eq_zero {G Q N : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [T2Space Q] [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    (f : G →ₜ* Q) (hf : Function.Surjective f) (j : N →ₜ* G)
    (hjf : (j : N →* G).range = (f : G →* Q).ker)
    {k : Type} [CommRing k] [TopologicalSpace k] (X : TopRep.{0} k G)
    (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2) (x : continuousCohomology 1 X)
    (hx : (ContinuousCohomology.map j (𝟙 (TopRep.res (j : N →* G) X)) 1).hom x = 0) :
    ∃ y : continuousCohomology 1 (invQ f hf X),
      (ContinuousCohomology.map f (invQι f hf X) 1).hom y = x := by
  obtain ⟨c, rfl⟩ := cocycleClass_surjective hX x
  have hXj : Continuous fun p : N × (TopRep.res (j : N →* G) X).V ↦
      (TopRep.res (j : N →* G) X).ρ p.1 p.2 :=
    hX.comp ((j.continuous.comp continuous_fst).prodMk continuous_snd)
  rw [map_cocycleClass j _ hX hXj] at hx
  obtain ⟨t, ht⟩ := coboundary_of_cocycleClass_eq_zero hXj _ hx
  have hvan : ∀ s ∈ (f : G →* Q).ker,
      ((c - ⟨_, coboundary_mem_contZ1 hX t⟩ : contZ1 X) : G → X) s = 0 := by
    intro s hs
    rw [← hjf] at hs
    obtain ⟨n, rfl⟩ := MonoidHom.mem_range.mp hs
    have htn : (c : G → X) (j n) = X.ρ (j n) t - t := ht n
    exact sub_eq_zero.mpr htn
  obtain ⟨d, hd⟩ := exists_contZ1_invQ_of_eq_zero_of_mem_ker f hf X _ hvan
  refine ⟨cocycleClass (continuous_invQ_action f hf X hX) d, ?_⟩
  rw [map_cocycleClass f (invQι f hf X) (continuous_invQ_action f hf X hX) hX d]
  have hd' : (⟨_, comp_mem_contZ1 f (invQι f hf X) d⟩ : contZ1 X) =
      c - ⟨_, coboundary_mem_contZ1 hX t⟩ := Subtype.ext (funext hd)
  rw [hd', map_sub, cocycleClass_coboundary, sub_zero]

end SectionConjecture.Standard
