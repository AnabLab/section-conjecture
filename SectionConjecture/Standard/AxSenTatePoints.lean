import OAI.NumberTheory.ShaAV.Statement.AbVar
import Mathlib.NumberTheory.Padics.Complex
import OAI.NumberTheory.Transcendence.Arith.Local.Ax

/-!
# Ax–Sen–Tate for points

Draft §4, `splitlocal.tex` l.354–356: "The resulting point is `k`-rational". A point over `ℂ_p`
fixed by the continuous automorphisms of `ℂ_p/k` is defined over `k`.

* `Standard.mem_range_of_forall_isometric_fixed`: an element of `ℂ_p` fixed by the isometric
  automorphisms of `ℂ_p/k` lies in `k`. This is openai/math's Ax–Sen–Tate theorem
  (`OAI.NumberTheory.Transcendence.Arith.Local.mem_of_fixed`), for the image of `k` in `ℚ̄_p`.
* `Standard.exists_comp_eq_of_isometric_fixed`: the same for points of a `k`-scheme.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]

open OAI.NumberTheory.Transcendence.Arith.Local in
/-- **Ax–Sen–Tate for `ℂ_p`.** Let `k/ℚ_p` be finite and `k ⊆ ℂ_p`. An element `z` of `ℂ_p`
fixed by every isometric automorphism of `ℂ_p/k` lies in `k` (O. Brinon, B. Conrad, *CMI Summer
School notes on p-adic Hodge theory*, 2009, Proposition 2.1.2).

`k` is algebraic over `ℚ_p`, so its embedding into `ℂ_p` factors through `ℚ̄_p`, with image `K₁`.
Every `g ∈ Gal(ℚ̄_p/K₁)` acts on `ℂ_p`, by continuity, as an isometric automorphism over `k`, so
it fixes `z`. Hence `z ∈ K₁` by openai/math's Ax–Sen–Tate theorem
(`OAI.NumberTheory.Transcendence.Arith.Local.mem_of_fixed`), which it deduces from Ax's
approximation theorem (`OAI.NumberTheory.Transcendence.Arith.Local.ax`; J. Ax, *Zeros of
polynomials over local fields — the Galois action*, J. Algebra 15 (1970), 417–428,
Proposition 1). -/
theorem Standard.mem_range_of_forall_isometric_fixed [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]] {z : ℂ_[p]}
    (hz : ∀ σ : ℂ_[p] ≃ₐ[k] ℂ_[p], (∀ y, ‖σ y‖ = ‖y‖) → σ z = z) :
    z ∈ Set.range (algebraMap k ℂ_[p]) := by
  -- the embedding `k → ℂ_p` factors as `k → ℚ̄_p → ℂ_p`
  obtain ⟨j, hj⟩ := (Algebra.IsAlgebraic.algHomEquivAlgHomOfSplits ℂ_[p] (PadicAlgCl p)
    fun _ => IsAlgClosed.splits _).surjective (IsScalarTower.toAlgHom ℚ_[p] k ℂ_[p])
  replace hj (a : k) : algebraMap (PadicAlgCl p) ℂ_[p] (j a) = algebraMap k ℂ_[p] a :=
    DFunLike.congr_fun hj a
  have : FiniteDimensional ℚ_[p] j.fieldRange :=
    j.equivFieldRange.toLinearEquiv.finiteDimensional
  obtain ⟨⟨_, a, rfl⟩, hz'⟩ := mem_of_fixed j.fieldRange z fun g hg => by
    -- `g` acts on `ℂ_p` as an isometric automorphism over `k`
    let τ : ℂ_[p] ≃ₐ[k] ℂ_[p] :=
      AlgEquiv.ofRingEquiv (f := MulSemiringAction.toRingEquiv _ ℂ_[p] g) fun a => by
        change g • algebraMap k ℂ_[p] a = algebraMap k ℂ_[p] a
        rw [← hj, ← algebraMap_gqp_apply,
          (j.fieldRange.mem_fixingSubgroup_iff g).mp hg (j a) ⟨a, rfl⟩]
    exact hz τ (norm_smul_cp g)
  exact ⟨a, (hj a).symm.trans hz'⟩

/-- **Standard result.** (Ax–Sen–Tate, for points). Let `k/ℚ_p` be finite, `k ⊆ ℂ_p`, and `X` a
`k`-scheme. A point `P ∈ X(ℂ_p)` fixed by every isometric (equivalently continuous) automorphism
of `ℂ_p/k` comes from a point of `X(k)`.

The isometric automorphisms of `ℂ_p/k` are the continuous extensions of `Gal(k̄/k)`, whose fixed
field is `k`: J. Tate, *p-divisible groups*, Proc. Conf. Local Fields (Driebergen 1966), §3.3,
Theorem 1; S. Sen, *On automorphisms of local fields*, Ann. of Math. 90 (1969); J. Ax, *Zeros of
polynomials over local fields — the Galois action*, J. Algebra 15 (1970). For points: `P`
corresponds to a point `x ∈ X` and an embedding `κ(x) → ℂ_p` over `k` (Mathlib's
`Scheme.SpecToEquivOfField`); it is fixed
by `σ` exactly when its image is, so the image lies in `k`, and `P` factors through `Spec k`.

openai/math has the Ax–Sen–Tate theorem for elements of `ℂ_p`
(`OAI.NumberTheory.Transcendence.Arith.Local.mem_of_fixed`); this is its form for points.
Proof: from `Standard.mem_range_of_forall_isometric_fixed`. -/
theorem Standard.exists_comp_eq_of_isometric_fixed [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [IsScalarTower ℚ_[p] k ℂ_[p]] (X : Over (Spec (.of k))) (P : SAV.spec k ℂ_[p] ⟶ X)
    (hP : ∀ σ : ℂ_[p] ≃ₐ[k] ℂ_[p], (∀ z, ‖σ z‖ = ‖z‖) →
      SAV.specMap (σ : ℂ_[p] →ₐ[k] ℂ_[p]) ≫ P = P) :
    ∃ Q : SAV.spec k k ⟶ X, SAV.specMap (Algebra.ofId k ℂ_[p]) ≫ Q = P := by
  -- `P` is a point `x` of `X` with an embedding `φ : κ(x) → ℂ_p`
  set x := P.left (IsLocalRing.closedPoint ℂ_[p])
  set φ := X.left.descResidueField (Scheme.stalkClosedPointTo P.left)
  have hφ : Spec.map φ ≫ X.left.fromSpecResidueField x = P.left :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField ℂ_[p] X.left P.left
  -- the image of `φ` is fixed by every isometric `σ`, so it lies in `k`
  have hfix (y : X.left.residueField x) : φ y ∈ Set.range (algebraMap k ℂ_[p]) := by
    refine Standard.mem_range_of_forall_isometric_fixed p fun σ hσ => ?_
    have h : Spec.map (CommRingCat.ofHom (σ : ℂ_[p] →+* ℂ_[p])) ≫ P.left = P.left :=
      congrArg CommaMorphism.left (hP σ hσ)
    rw [← hφ, ← Category.assoc, ← Spec.map_comp, cancel_mono, Spec.map_inj] at h
    exact congrArg (fun f => f.hom y) h
  -- so `φ` factors through `k`
  let e := (Algebra.ofId k ℂ_[p]).equivFieldRange
  let ψ : X.left.residueField x →+* k := e.symm.toRingHom.comp (φ.hom.codRestrict _ hfix)
  have hψ : CommRingCat.ofHom ψ ≫ CommRingCat.ofHom (algebraMap k ℂ_[p]) = φ := by
    ext y
    exact congrArg Subtype.val (e.apply_symm_apply _)
  refine ⟨Over.homMk (Spec.map (CommRingCat.ofHom ψ) ≫ X.left.fromSpecResidueField x) ?_, ?_⟩
  · have hw : P.left ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k ℂ_[p])) := Over.w P
    set g := (Spec.map (CommRingCat.ofHom ψ) ≫ X.left.fromSpecResidueField x) ≫ X.hom
    have h1 : Spec.map (CommRingCat.ofHom (algebraMap k ℂ_[p])) ≫ g =
        Spec.map (CommRingCat.ofHom (algebraMap k ℂ_[p])) := by
      refine Eq.trans ?_ hw
      rw [← hφ, ← hψ, Spec.map_comp]
      simp only [g, Category.assoc]
    rw [← Spec.map_preimage g, ← Spec.map_comp, Spec.map_inj] at h1
    have h2 : Spec.preimage g = CommRingCat.ofHom (algebraMap k k) := by
      ext a
      exact (algebraMap k ℂ_[p]).injective (congrArg (fun f => f.hom a) h1)
    rw [← Spec.map_preimage g, h2]
    rfl
  · ext1
    change Spec.map (CommRingCat.ofHom (algebraMap k ℂ_[p])) ≫
      Spec.map (CommRingCat.ofHom ψ) ≫ X.left.fromSpecResidueField x = P.left
    rw [← Spec.map_comp_assoc, hψ, hφ]

end SectionConjecture
