import SectionConjecture.Foundations.ContinuousCoinduction

/-!
# Inflation is injective in degree two when `H¹(N, X)` vanishes

For a continuous surjection `f : G → Q` from a compact group onto a Hausdorff group, with kernel
`N`, and a topological representation `X` of `G` on which `G` acts continuously, inflation
`H²(Q, X^N) → H²(G, X)` is injective when `H¹(N, X)` vanishes
(`Standard.injective_inflation_two_of_subsingleton`). Here `X^N` is the representation
`Foundations.ContinuousCoinduction.invQ f hf X` of `Q` on the invariants of `N`.
-/

namespace SectionConjecture.Standard

open CategoryTheory ContinuousCohomology SectionConjecture.Foundations.ContinuousCoinduction

section Cochains

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The differential of a homogeneous zero-cochain, evaluated: `(d a) g₀ g₁ = a g₁ - a g₀`. -/
theorem homogeneousCochains_d_zero_apply {X : TopRep.{0} k G}
    (a : (TopRep.homogeneousCochains X).X 0) (g₀ g₁ : G) :
    ((((TopRep.homogeneousCochains X).d 0 1).hom a).val : C(G, C(G, X.V))) g₀ g₁ =
      a.val g₁ - a.val g₀ :=
  rfl

/-- A homogeneous one-cochain is equivariant: `a (g x₀) (g x₁) = g • a x₀ x₁`. -/
theorem homogeneousCochains_one_apply_mul {X : TopRep.{0} k G}
    (a : (TopRep.homogeneousCochains X).X 1) (g x₀ x₁ : G) :
    a.val (g * x₀) (g * x₁) = X.ρ g (a.val x₀ x₁) := by
  have e := congr($(a.property g) (g * x₀) (g * x₁))
  change X.ρ g (a.val (g⁻¹ * (g * x₀)) (g⁻¹ * (g * x₁))) = a.val (g * x₀) (g * x₁) at e
  rw [inv_mul_cancel_left, inv_mul_cancel_left] at e
  exact e.symm

variable {Q N : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [Group N] [TopologicalSpace N] [IsTopologicalGroup N]

/-- The cochain form of `Standard.injective_inflation_two_of_subsingleton`: if the inflation of a
two-cochain `F` of `X^N` is the coboundary of a one-cochain `b` of `X`, then `F` is the coboundary
of a one-cochain of `X^N`. On `N`, `b` differs from the constant cochain `F(1, 1, 1)` by a cocycle,
hence by the coboundary of some `m₀`; after subtracting the coboundary of `g ↦ g • m₀`, `b` is
invariant under right translation by `N` in each variable and takes values in `X^N`, so it descends
along the quotient map `f × f`. -/
theorem exists_d_eq_of_d_eq_cochainsMap [CompactSpace G] [T2Space Q]
    (f : G →ₜ* Q) (hf : Function.Surjective f) (j : N →ₜ* G)
    (hjf : (j : N →* G).range = (f : G →* Q).ker) (X : TopRep.{0} k G)
    (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2)
    (hN : Subsingleton (continuousCohomology 1 (TopRep.res (j : N →* G) X)))
    (F : (TopRep.homogeneousCochains (invQ f hf X)).X 2) (b : (TopRep.homogeneousCochains X).X 1)
    (hb : ((TopRep.homogeneousCochains X).d 1 2).hom b = (cochainsMap f (invQι f hf X)).f 2 F) :
    ∃ c : (TopRep.homogeneousCochains (invQ f hf X)).X 1,
      ((TopRep.homogeneousCochains (invQ f hf X)).d 1 2).hom c = F := by
  have hjK (n : N) : f (j n) = 1 := by
    have h : j n ∈ (f : G →* Q).ker := hjf ▸ MonoidHom.mem_range.2 ⟨n, rfl⟩
    exact h
  -- the values of the inflation of `F`
  have hdv (a : (TopRep.homogeneousCochains X).X 1)
      (ha : ((TopRep.homogeneousCochains X).d 1 2).hom a = (cochainsMap f (invQι f hf X)).f 2 F)
      (x₀ x₁ x₂ : G) : a.val x₁ x₂ - (a.val x₀ x₂ - a.val x₀ x₁) =
        ((F.val (f x₀) (f x₁) (f x₂) : (invQ f hf X).V) : X.V) := by
    have ha' : ((TopRep.homogeneousCochains X).d 1 (1 + 1)).hom a =
        (cochainsMap f (invQι f hf X)).f 2 F := ha
    have h := congr((($(ha')).val : C(G, C(G, C(G, X.V)))) x₀ x₁ x₂)
    rw [TopRep.homogeneousCochains.d_one_apply] at h
    exact h
  -- on `N`, `b` differs from the constant cochain `e = F(1, 1, 1)` by a cocycle
  set e : X.V := ((F.val 1 1 1 : (invQ f hf X).V) : X.V) with he_def
  have he (n : N) : X.ρ (j n) e = e := (F.val 1 1 1).2 ⟨j n, hjK n⟩
  let cE : (TopRep.homogeneousCochains (TopRep.res (j : N →* G) X)).X 1 :=
    (⟨ContinuousMap.const _ (ContinuousMap.const _ e), fun n ↦
      ContinuousMap.ext fun _ ↦ ContinuousMap.ext fun _ ↦ he n⟩ :
        (TopRep.res (j : N →* G) X).ρ.coind₁.coind₁.invariants)
  let bN := (cochainsMap j (𝟙 (TopRep.res (j : N →* G) X))).f 1 b
  have hcoc : ((TopRep.homogeneousCochains (TopRep.res (j : N →* G) X)).d 1 (1 + 1)).hom
      (bN - cE) = 0 := by
    refine Subtype.ext (ContinuousMap.ext fun n₀ ↦ ContinuousMap.ext fun n₁ ↦
      ContinuousMap.ext fun n₂ ↦ ?_)
    rw [TopRep.homogeneousCochains.d_one_apply]
    have h := hdv b hb (j n₀) (j n₁) (j n₂)
    rw [hjK, hjK, hjK] at h
    change (b.val (j n₁) (j n₂) - e) - ((b.val (j n₀) (j n₂) - e) - (b.val (j n₀) (j n₁) - e)) =
      0
    rw [← sub_eq_zero] at h
    rw [← h]
    abel
  obtain ⟨v, hv⟩ := exists_d_eq_of_subsingleton (m := 0) rfl hN _ hcoc
  set m₀ : X.V := v.val 1 with hm₀
  have hv1 (n : N) : v.val n = X.ρ (j n) m₀ := by
    have h := congr($(v.property n) n)
    change X.ρ (j n) (v.val (n⁻¹ * n)) = v.val n at h
    rw [inv_mul_cancel] at h
    exact h.symm
  have hvd (n₀ n₁ : N) : X.ρ (j n₁) m₀ - X.ρ (j n₀) m₀ = b.val (j n₀) (j n₁) - e := by
    have h := congr((($(hv)).val : C(N, C(N, X.V))) n₀ n₁)
    rw [homogeneousCochains_d_zero_apply, hv1, hv1] at h
    exact h
  -- subtract the coboundary of `g ↦ g • m₀`
  let cM : (TopRep.homogeneousCochains X).X 0 :=
    (⟨⟨fun g ↦ X.ρ g m₀, hX.comp (continuous_id.prodMk continuous_const)⟩, fun g ↦
      ContinuousMap.ext fun h ↦ by
        change X.ρ g (X.ρ (g⁻¹ * h) m₀) = X.ρ h m₀
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]⟩ : X.ρ.coind₁.invariants)
  set b' := b - ((TopRep.homogeneousCochains X).d 0 1).hom cM with hb'_def
  have hb'v (x₀ x₁ : G) : b'.val x₀ x₁ = b.val x₀ x₁ - (X.ρ x₁ m₀ - X.ρ x₀ m₀) := by
    change b.val x₀ x₁ - (((TopRep.homogeneousCochains X).d 0 1).hom cM).val x₀ x₁ = _
    rw [homogeneousCochains_d_zero_apply]
    rfl
  have hdb' : ((TopRep.homogeneousCochains X).d 1 2).hom b' =
      (cochainsMap f (invQι f hf X)).f 2 F := by
    rw [hb'_def, map_sub, d_d_apply, sub_zero, hb]
  have hb'N (n₀ n₁ : N) : b'.val (j n₀) (j n₁) = e := by
    rw [hb'v, hvd, sub_sub_cancel]
  -- `b'` is invariant under right translation by `ker f` in each variable
  have hdiag (x s : G) (hs : s ∈ (f : G →* Q).ker) : b'.val x (x * s) = b'.val x x := by
    obtain ⟨n, rfl⟩ : s ∈ (j : N →* G).range := hjf ▸ hs
    change b'.val x (x * j n) = b'.val x x
    have h1 := homogeneousCochains_one_apply_mul b' x 1 (j n)
    have h2 := homogeneousCochains_one_apply_mul b' x 1 1
    rw [mul_one] at h1 h2
    have h3 : b'.val 1 (j n) = b'.val 1 1 := by
      rw [← map_one j, hb'N, hb'N]
    rw [h1, h2, h3]
  have hfs (x s : G) (hs : s ∈ (f : G →* Q).ker) : f (x * s) = f x := by
    have hs' : f s = 1 := hs
    rw [map_mul, hs', mul_one]
  have hfs' (s x : G) (hs : s ∈ (f : G →* Q).ker) : f (s * x) = f x := by
    have hs' : f s = 1 := hs
    rw [map_mul, hs', one_mul]
  have hR1 (x₀ x₁ s : G) (hs : s ∈ (f : G →* Q).ker) : b'.val (x₀ * s) x₁ = b'.val x₀ x₁ := by
    have h1 := hdv b' hdb' x₀ (x₀ * s) x₁
    have h2 := hdv b' hdb' x₀ x₀ x₁
    rw [hfs x₀ s hs, hdiag x₀ s hs, ← h2] at h1
    exact sub_left_injective h1
  have hR2 (x₀ x₁ s : G) (hs : s ∈ (f : G →* Q).ker) : b'.val x₀ (x₁ * s) = b'.val x₀ x₁ := by
    have h1 := hdv b' hdb' x₀ x₁ (x₁ * s)
    have h2 := hdv b' hdb' x₀ x₁ x₁
    rw [hfs x₁ s hs, hdiag x₁ s hs, ← h2] at h1
    exact sub_left_injective (sub_right_injective h1)
  have hfib (x₀ x₁ y₀ y₁ : G) (h₀ : f x₀ = f y₀) (h₁ : f x₁ = f y₁) :
      b'.val y₀ y₁ = b'.val x₀ x₁ := by
    have hs₀ : x₀⁻¹ * y₀ ∈ (f : G →* Q).ker := by simp [MonoidHom.mem_ker, h₀]
    have hs₁ : x₁⁻¹ * y₁ ∈ (f : G →* Q).ker := by simp [MonoidHom.mem_ker, h₁]
    calc b'.val y₀ y₁ = b'.val (x₀ * (x₀⁻¹ * y₀)) (x₁ * (x₁⁻¹ * y₁)) := by
          rw [mul_inv_cancel_left, mul_inv_cancel_left]
      _ = b'.val x₀ (x₁ * (x₁⁻¹ * y₁)) := hR1 _ _ _ hs₀
      _ = b'.val x₀ x₁ := hR2 _ _ _ hs₁
  -- and takes values in `X^N`
  have hinv (x₀ x₁ : G) : b'.val x₀ x₁ ∈ (X.ρ.restrict (f : G →* Q).ker.subtype).invariants := by
    rw [ContRepresentation.mem_invariants_restrict]
    intro s hs
    rw [← homogeneousCochains_one_apply_mul]
    exact hfib x₀ x₁ _ _ (hfs' s x₀ hs).symm (hfs' s x₁ hs).symm
  -- so it descends along the quotient map `f × f`
  have hfq : IsOpenQuotientMap f := MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (f.continuous.isClosedMap.isQuotientMap f.continuous hf)
  let β₀ : G × G → (invQ f hf X).V := fun p ↦ ⟨b'.val p.1 p.2, hinv p.1 p.2⟩
  have hβ₀ : Continuous β₀ :=
    continuous_induced_rng.2 (ContinuousMap.uncurry (b'.val : C(G, C(G, X.V)))).continuous
  let β : Q × Q → (invQ f hf X).V := fun p ↦ β₀ (Function.surjInv hf p.1, Function.surjInv hf p.2)
  have hβ (x₀ x₁ : G) : β (f x₀, f x₁) = β₀ (x₀, x₁) :=
    Subtype.ext (hfib _ _ _ _ (Function.surjInv_eq hf (f x₀)).symm
      (Function.surjInv_eq hf (f x₁)).symm)
  have hβc : Continuous β := by
    rw [(hfq.prodMap hfq).isQuotientMap.continuous_iff]
    have h : β ∘ Prod.map f f = β₀ := funext fun p ↦ hβ p.1 p.2
    rw [h]
    exact hβ₀
  have hβeq (q q₀ q₁ : Q) : β (q * q₀, q * q₁) = (invQ f hf X).ρ q (β (q₀, q₁)) := by
    obtain ⟨g, rfl⟩ := hf q
    obtain ⟨x₀, rfl⟩ := hf q₀
    obtain ⟨x₁, rfl⟩ := hf q₁
    rw [← map_mul, ← map_mul, hβ, hβ]
    apply Subtype.ext
    change b'.val (g * x₀) (g * x₁) = ((invRep f hf X (f g) (β₀ (x₀, x₁)) : _) : X.V)
    rw [invRep_apply, homogeneousCochains_one_apply_mul]
  let c : (TopRep.homogeneousCochains (invQ f hf X)).X 1 :=
    (⟨ContinuousMap.curry ⟨β, hβc⟩, fun q ↦ ContinuousMap.ext fun q₀ ↦
      ContinuousMap.ext fun q₁ ↦ by
        change (invQ f hf X).ρ q (β (q⁻¹ * q₀, q⁻¹ * q₁)) = β (q₀, q₁)
        rw [← hβeq, mul_inv_cancel_left, mul_inv_cancel_left]⟩ :
      (invRep f hf X).coind₁.coind₁.invariants)
  have hc : (cochainsMap f (invQι f hf X)).f 1 c = b' := by
    refine Subtype.ext (ContinuousMap.ext fun x₀ ↦ ContinuousMap.ext fun x₁ ↦ ?_)
    change ((β (f x₀, f x₁) : (invQ f hf X).V) : X.V) = b'.val x₀ x₁
    rw [hβ]
  refine ⟨c, TauCeti.ContinuousCohomology.cochainsMap_f_injective f (invQι f hf X) hf
    (fun _ _ h ↦ Subtype.ext h) 2 ?_⟩
  rw [← d_cochainsMap_apply, hc, hdb']

end Cochains

/-- **Standard result.** Inflation is injective in degree two when the first cohomology of the
kernel vanishes. Let `f : G → Q` be a continuous surjection from a compact group onto a Hausdorff
group, whose kernel `N` is the image of `j : N → G` (`hjf`), and let `X` be a topological
representation of `G` on which `G` acts continuously: the action map `G × X → X` is continuous
(`hX`). If `H¹(N, X) = 0`, then inflation `H²(Q, X^N) → H²(G, X)` is injective. Here
`X^N = invQ f hf X` is the representation of `Q = G ⧸ N` on the invariants of `N`, and inflation
is the map induced by `f` and the inclusion `invQι f hf X : X^N → X`.

This is exactness of the five-term sequence
`0 → H¹(Q, X^N) → H¹(G, X) → H¹(N, X)^Q → H²(Q, X^N) → H²(G, X)` at `H²(Q, X^N)` when its third
term vanishes: J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
Springer, 2008, (1.6.7), for discrete modules. For continuous cochains with values in a
topological module the argument is the same: if `infl F = d b`, the restriction of `b` to `N`
differs from a constant by a cocycle, hence by the coboundary of some `m ∈ X`; after subtracting
the coboundary of `g ↦ g • m` (continuous by `hX`), `b` is constant on the cosets of `N` in each
variable and takes values in `X^N`, so it descends along the quotient map `f × f` to a cochain
of `Q` with coboundary `F`.

Searched Mathlib, TauCeti and openai/math: TauCeti proves the five-term sequence for discrete
modules in the explicit inhomogeneous model
(`TauCeti.ContCohomology.explicitInfl2_injective_of_subsingleton`, `Transgression.lean`), which
does not apply to non-discrete coefficients; this project proves the degree-one part for
topological coefficients (`Standard.exists_inflation_eq_of_restriction_eq_zero`).

Proof: from `Standard.exists_d_eq_of_d_eq_cochainsMap`. -/
theorem injective_inflation_two_of_subsingleton {G Q N : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [T2Space Q] [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    (f : G →ₜ* Q) (hf : Function.Surjective f) (j : N →ₜ* G)
    (hjf : (j : N →* G).range = (f : G →* Q).ker)
    {k : Type} [CommRing k] [TopologicalSpace k] (X : TopRep.{0} k G)
    (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2)
    (hN : Subsingleton (continuousCohomology 1 (TopRep.res (j : N →* G) X))) :
    Function.Injective (ContinuousCohomology.map f (invQι f hf X) 2).hom := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨F, rfl⟩ := (TopRep.homogeneousCochains (invQ f hf X)).homologyπ_surjective 2 x
  rw [TauCeti.ContinuousCohomology.map_π_apply] at hx
  obtain ⟨b, hb⟩ := exists_d_eq_of_π_eq_zero (m := 1) rfl _ hx
  rw [TauCeti.ContinuousCohomology.iCycles_cocyclesMap_apply] at hb
  obtain ⟨c, hc⟩ := exists_d_eq_of_d_eq_cochainsMap f hf j hjf X hX hN _ b hb
  exact π_eq_zero_of_d_eq (m := 1) rfl F c hc

end SectionConjecture.Standard
