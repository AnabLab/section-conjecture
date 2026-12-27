import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CxFiber
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBase
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FiberBC
import OAI.NumberTheory.Transcendence.Geo.QC.Free
import OAI.NumberTheory.Transcendence.Geo.QC.HFinite
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Finiteness

/-!
# The Euler characteristic is constant in a proper flat family of curves (#1031)

Let `A` be a Noetherian domain and `g : Y → Spec A` proper and smooth of relative dimension one.
Then `h⁰(𝒪) - h¹(𝒪)` is the same for all base changes of `Y` to fields
(`exists_euler_fibre_eq`). This is the invariance of the Euler characteristic: D. Mumford,
*Abelian varieties*, §5, Corollary (b); R. Hartshorne, *Algebraic geometry*, III.9.9 and III.9.10.

openai/math proves that `RΓ(Y, 𝒪)` has finite cohomology (`finite_proper`) and commutes with base
change to a field (`Map.IsBC.rbc`). `exists_euler_eq` is the remaining algebra. For a complex `X`
with finite cohomology, concentrated in degrees `0` and `1` after base change to fields, choose a
finite free `P` in degree `1` that surjects onto `H¹(X)`. Then the cone of `P[-1] → X` has
cohomology in degree `0` only, also after base change, so its `H⁰` is projective and commutes with
base change. The exact sequence `0 → H⁰(X) → H⁰(cone) → H¹(P[-1]) → H¹(X) → 0` over each field
gives the claim.
-/

noncomputable section

namespace SectionConjecture.EulerConstancy

open Module OAI.NumberTheory.Transcendence

section Complex

open Cx

variable {R : Type} [CommRing R]

/-- A finite projective module over a domain has the same rank after every base change to a
field: its rank is constant on the spectrum. -/
theorem finrank_eq_of_isBC [IsDomain R] {M : Type} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Projective R M] {k N : Type} [Field k] [AddCommGroup N] [Module k N]
    {σ : R →+* k} {f : M → N} (h : IsBC σ f) :
    finrank k N = rankAtStalk (R := R) M ⟨⊥, Ideal.isPrime_bot⟩ := by
  let := σ.toAlgebra
  have h' : IsBC (algebraMap R k) f := h
  have e := congrFun (rankAtStalk_eq_finrank_of_free (R := k) (M := TensorProduct R k M))
    ⟨⊥, Ideal.isPrime_bot⟩
  rw [rankAtStalk_baseChange] at e
  refine h'.equiv.finrank_eq.symm.trans (e.symm.trans ?_)
  exact (rankAtStalk_eq_of_le_of_finite_of_flat M (OrderBot.bot_le (α := Ideal R) _)).symm

/-- **The Euler characteristic of a complex in degrees `0` and `1` is constant.** Let `X` be a
complex over a Noetherian domain `R` with finite cohomology, without cohomology in degrees `> 1`,
and without cohomology in degree `-1` after base change to a field. Then
`dim H⁰(X') - dim H¹(X')` is the same for all derived base changes `X'` of `X` to fields. -/
theorem exists_euler_eq [IsNoetherianRing R] [IsDomain R] {X : Cx.{0}} [X.Scalar R]
    (fin : X.IsHFinite R) (high : ∀ j : ℤ, 1 < j → Subsingleton (X.H j))
    (low : FiberDim R X (-1) 0) :
    ∃ c : ℤ, ∀ (k : Type) [Field k] (σ : R →+* k) (X' : Cx.{0}) [X'.Scalar k] (β : X ⟶ₖ X'),
      β.RBC σ → (finrank k (X'.H 0) : ℤ) - finrank k (X'.H 1) = c := by
  obtain ⟨P, _, u, _, p⟩ := peel (fin.finite 1)
  have hcone (j : ℤ) (hj : 0 < j) : Subsingleton ((cone u).H j) := by
    by_cases e : j = 1
    · exact e ▸ p.killed
    have := high j (by omega)
    exact (p.iso e (by omega)).surjective.subsingleton
  have dimLow : FiberDim R (cone u) (-1) 0 := by
    intro k _ σ hk
    obtain ⟨X', _, β, b, e⟩ := low k σ hk
    obtain ⟨P', _, u', _, _, _, _, v, c, -⟩ := p.bc b
    have hb : Function.Bijective ((cone.ι u').H (-1)) :=
      cone.bijective_ι (v (-1) (by omega)) (v (-1 + 1) (by omega))
    exact ⟨_, _, _, c, (LinearEquiv.ofBijective
      ((cone.ι u').HLinear cone.linear_ι (-1)) hb).finrank_eq.symm.trans e⟩
  have dimHigh : FiberDim R (cone u) 1 0 := by
    intro k _ σ hk
    obtain ⟨X', _, β, b, -⟩ := low k σ hk
    obtain ⟨P', _, u', _, _, _, _, _, c, -⟩ := p.bc b
    refine ⟨_, _, _, c, ?_⟩
    have := hcone 1 (by omega)
    have := (c.isBC 1 (.inr fun j hj ↦
      have := hcone j (by omega); inferInstance)).subsingleton_target
    exact finrank_zero_of_subsingleton
  obtain ⟨-, -, comm, proj⟩ := dimHigh.baseChange (p.cone_finite fin) (.inr rfl)
  have e : (1 : ℤ) - 1 = 0 := by norm_num
  rw [e] at comm proj
  have := proj (by rwa [show (1 : ℤ) - 2 = -1 by norm_num])
  have := (p.cone_finite fin).finite 0
  have := p.free
  have := p.finite
  refine ⟨(rankAtStalk (R := R) ((cone u).H 0) ⟨⊥, Ideal.isPrime_bot⟩ : ℤ) -
    rankAtStalk (R := R) (P.H 1) ⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
  intro k _ σ X' _ β b
  obtain ⟨P', _, u', _, _, _, α, v, γ, -⟩ := p.bc b
  have e₀ := finrank_eq_of_isBC (comm γ)
  have e₁ := finrank_eq_of_isBC (α 1)
  have hbc := γ.isBC 1 (.inr fun j hj ↦ have := hcone j (by omega); inferInstance)
  have := hcone 1 (by omega)
  have hc₁ := hbc.subsingleton_target
  -- The four-term exact sequence `0 → H⁰(X') → H⁰(cone) → H¹(P') → H¹(X') → 0`.
  have := (comm γ).finite
  have := (α 1).finite
  let a : X'.H 0 →ₗ[k] (cone u').H 0 := (cone.ι u').HLinear cone.linear_ι 0
  let d : (cone u').H 0 →ₗ[k] P'.H 1 := { cone.δ u' rfl with map_smul' := cone.δ_smul _ }
  let q : P'.H 1 →ₗ[k] X'.H 1 := u'.HLinear Fact.out 1
  have inj : Function.Injective a :=
    inj_of_exact_zero ((cone.les u').mid 0) (v 0 (by omega))
  have ex : Function.Exact a d := (cone.les u').right rfl
  have ex' : Function.Exact d q := (cone.les u').left rfl
  have sur : Function.Surjective q := surj_of_exact_zero ((cone.les u').mid 1) hc₁
  have rd := d.finrank_range_add_finrank_ker
  have rq := q.finrank_range_add_finrank_ker
  rw [ex.linearMap_ker_eq, LinearMap.finrank_range_of_inj inj] at rd
  rw [ex'.linearMap_ker_eq, LinearMap.range_eq_top.mpr sur, finrank_top] at rq
  omega

end Complex

section Scheme

open AlgebraicGeometry CategoryTheory Limits ModSh

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

/-- The cohomology of a module on a scheme that is smooth of relative dimension one and
quasi-compact over a field vanishes above degree one. -/
theorem h_eq_zero_of_one_lt {k : Type} [Field k] {Z : Scheme.{0}} (r : Z ⟶ Sp k)
    [SmoothOfRelativeDimension 1 r] [QuasiCompact r] (M : Z.Mod) {i : ℤ} (hi : 1 < i) :
    M.h r i = 0 := by
  obtain ⟨_, hd⟩ := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp
    (inferInstance : SmoothOfRelativeDimension 1 r)
  have := r.noetherian_dom
  refine M.h_vanish r (d := 1) ?_ (by exact_mod_cast hi)
  rw [← Scheme.topologicalKrullDim_eq, r.dim_eq_iSup_rdim]
  exact iSup_le fun x ↦ by rw [hd x]

/-- **The Euler characteristic of the fibres is constant.** For `g : Y → Spec A` proper and smooth
of relative dimension one over a Noetherian domain, `h⁰(Z, 𝒪) - h¹(Z, 𝒪)` is the same for all
base changes `Z` of `Y` to fields (Mumford, *Abelian varieties*, §5, Corollary (b)). -/
theorem exists_euler_fibre_eq {A : Type} [CommRing A] [IsNoetherianRing A] [IsDomain A]
    {Y : Scheme.{0}} (g : Y ⟶ Sp A) [IsProper g] [SmoothOfRelativeDimension 1 g] :
    ∃ c : ℤ, ∀ (k : Type) [Field k] (σ : A →+* k) (Z : Scheme.{0}) (q : Z ⟶ Y) (r : Z ⟶ Sp k),
      IsPullback q r g (Sp.map σ) →
        (Z.𝒪.self.h r 0 : ℤ) - Z.𝒪.self.h r 1 = c := by
  have : Smooth g := SmoothOfRelativeDimension.smooth 1 g
  have := g.noetherian_dom
  let M := Y.𝒪.self
  have hfp : M.FP := Y.𝒪.vb_self.fp
  have flat : M.FlatOver g := Y.𝒪.vb_self.flatOver g
  let := M.scalar g.spSections
  have fin := OAI.NumberTheory.Transcendence.PeriodRelations.Proper.finite_proper g hfp
  have high (j : ℤ) (hj : 1 < j) : Subsingleton (M.H j) := by
    refine FiberDim.vanish (f := g) (fun k _ σ ↦ ?_) hfp flat
    have : SmoothOfRelativeDimension 1 (pullback.snd g (Sp.map σ)) :=
      MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
        (IsPullback.of_hasPullback g (Sp.map σ)) inferInstance
    exact h_eq_zero_of_one_lt _ _ hj
  have low : Cx.FiberDim A (M.ab.single 0).Rsections (-1) 0 := by
    intro k _ σ _
    let := (M.pb (pullback.fst g (Sp.map σ))).scalar (Scheme.Hom.spSections (pullback.snd _ _))
    exact ⟨_, _, _, (M.isBC_unit _).rbc (IsPullback.of_hasPullback g (Sp.map σ)) hfp.qc flat,
      ModSh.h_neg (pullback.snd g (Sp.map σ)) (M.pb (pullback.fst g (Sp.map σ))) (by omega)⟩
  obtain ⟨c, hc⟩ := exists_euler_eq fin high low
  refine ⟨c, fun k _ σ Z q r sq ↦ ?_⟩
  let := Z.𝒪.self.scalar r.spSections
  exact hc k σ _ _ (q.map𝒪.isBC_toMod.rbc sq hfp.qc flat)

end Scheme

end SectionConjecture.EulerConstancy
