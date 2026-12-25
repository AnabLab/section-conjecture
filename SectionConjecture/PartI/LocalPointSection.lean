import SectionConjecture.Inputs.Classical
import SectionConjecture.PartI.MarkedTests
import SectionConjecture.Standard.ResiduePlaceConjugate
import SectionConjecture.PartI.LocalOpenSubgroup
import SectionConjecture.PartI.LocalPointConstants
import SectionConjecture.PartI.MarkedSupport

/-!
# A local point is determined by its geometrically abelian section

For the descent of the marks in draft Lemma 8.2 (`lem:graph`, cutjoint.tex l.163–167: "This gives
a point over that completion of `F`, with the indicated section after restriction"). Let `FE` be
the function field of a curve of positive genus over a number field `E`, and `w` a finite place
of `E`. A residue map `r` on a valuation subring `W` of `Ω_{FE}` containing `Ē`, with maximal
domain, restricts on `FE` to a point of the curve over the algebraic closure `Ē_w`. If `r` is
equivariant over an open subgroup `V` of `G_{E_w}` through decomposition elements, its point is
defined over the fixed field `L` of `V`, and these elements give its section over `L`.

`eq_of_mod_commutator_of_openSubgroup`: two such points with the same section over `L`, modulo
the closed commutator subgroup of the geometric kernel, are equal.
-/

noncomputable section

namespace SectionConjecture.PartI

open IsDedekindDomain _root_.ValuationSubring
open scoped _root_.NumberField

attribute [local instance] MarkedConstantExtension.field MarkedConstantExtension.algebra

variable {E FE : Type} [Field E] [NumberField E] [Field FE] [Algebra E FE]

/-- **Two local points with the same geometrically abelian section are equal** (draft Lemma 8.2,
`lem:graph`, cutjoint.tex l.163–167: the marks give "a point over that completion of `F`, with
the indicated section after restriction"; the route of
`exists_decomposition_lift_of_openSubgroup`). Let `FE/E` be a curve
function field of positive genus and `w` a finite place of `E`. Let `r` on `W` and `s` on `Z` be
residue maps, with maximal domains, from valuation subrings of `Ω_{FE}` containing `Ē` to
`Ē_w`, agreeing on `Ē`. Let `V` be an open subgroup of `G_{E_w}`, and suppose that for every
`g ∈ V` some elements `σ`, `τ` of the decomposition groups of `W` and `Z` act through `r` and `s`
as `g` does and agree in `π₁` modulo `closure ⁅Δ, Δ⁆`. Then `r` and `s` agree on `FE`: every
`y ∈ FE ∩ W` lies in `Z`, with `r y = s y`.

Proof sketch. Let `L ⊆ Ē_w` be the fixed field of `V`, finite over `E_w`. On `FE` the maps `r`
and `s` are points `x` and `x'` of the curve over `L`, and `σ`, `τ` give their sections over `L`.
Since these agree modulo `closure ⁅Δ, Δ⁆`, the Kummer class of `[x] - [x']` in
`H¹(L, T̂ J) = H¹(L, Δ / closure ⁅Δ, Δ⁆)` vanishes, as in
`PointKummer.eq_reduce_of_mod_commutator`. The Kummer map of `J(L)` is injective, since `J(L)`
has no nonzero element divisible by every integer (`AV.Local.eq_zero_of_forall_nsmul_local`;
A. Mattuck, *Abelian varieties over p-adic ground fields*, Ann. of Math. 62 (1955), 92–119). So
`[x] = [x']` in `J(L)`, and `x = x'` because the Abel–Jacobi map is injective in positive genus.
Two residue maps with maximal domain giving the same point agree on `FE`, also when the point is
generic (`W ∩ FE = FE`).

This needs further decomposition. -/
theorem eq_of_mod_commutator_of_openSubgroup (ci : ClassicalInputs)
    (hFE : IsCurveFunctionField E FE) (hg : 1 ≤ genus E FE) (w : HeightOneSpectrum (𝓞 E))
    {W Z : ValuationSubring (Ω FE)} [Algebra E W] [IsScalarTower E W (Ω FE)]
    [Algebra E Z] [IsScalarTower E Z (Ω FE)]
    (r : W →ₐ[E] AlgebraicClosure (SAV.Place.finite w).Completion)
    (s : Z →ₐ[E] AlgebraicClosure (SAV.Place.finite w).Completion)
    (cW : Kbar E FE →ₐ[E] W) (cZ : Kbar E FE →ₐ[E] Z)
    (hcW : ∀ x, (cW x : Ω FE) = x) (hcZ : ∀ x, (cZ x : Ω FE) = x)
    (hconst : ∀ x, r (cW x) = s (cZ x))
    (hmaxW : ∀ z : W, r z ≠ 0 → (z : Ω FE)⁻¹ ∈ W)
    (hmaxZ : ∀ z : Z, s z ≠ 0 → (z : Ω FE)⁻¹ ∈ Z)
    (V : OpenSubgroup (SAV.GK (SAV.Place.finite w).Completion))
    (hV : ∀ g ∈ V, ∃ (σ : decompositionSubgroup FE W) (τ : decompositionSubgroup FE Z),
      ((σ.val * τ.val⁻¹ : Gal(Ω FE / FE)) : Pi1 E FE) ∈
        (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure ∧
      (∀ z : W, r (σ • z) = g (r z)) ∧ ∀ z : Z, s (τ • z) = g (s z))
    (y : FE) (hyW : algebraMap FE (Ω FE) y ∈ W) :
    ∃ hyZ : algebraMap FE (Ω FE) y ∈ Z, r ⟨_, hyW⟩ = s ⟨_, hyZ⟩ := by
  have _ := ci
  -- a constant extension `L` over which the curve has a rational place
  obtain ⟨L, _, _, -, i, -, B, -, P, hP⟩ :=
    exists_markedConstantExtension_of_mem_geomField hFE (one_mem (geomField E FE))
  -- a local field `C` over `L` whose absolute Galois group acts through `V`
  obtain ⟨C, _, _, _, _, D, hDι, hDV⟩ := exists_localField_of_openSubgroup w
    ((r.toRingHom.comp cW.toRingHom).comp i) V
  have hW (x : Kbar E FE) : (x : Ω FE) ∈ W := hcW x ▸ (cW x).property
  have hZ (x : Kbar E FE) : (x : Ω FE) ∈ Z := hcZ x ▸ (cZ x).property
  have hcW' (x : Kbar E FE) : cW x = ⟨_, hW x⟩ := Subtype.ext (hcW x)
  have hcZ' (x : Kbar E FE) : cZ x = ⟨_, hZ x⟩ := Subtype.ext (hcZ x)
  -- the residue maps, followed by `D`, pulled back to the constant extension
  obtain ⟨_, _, r', cW', hmaxW', hcW'', hr', hσ'⟩ := B.exists_pullback_of_residue
    (D.toRingHom.comp r.toRingHom) hW (fun a ↦ by
      change D (r ⟨_, hW (i a)⟩) = _
      rw [← hcW', ← hDι]
      rfl)
    (fun z hz ↦ hmaxW z fun h ↦ hz (by simp [h]))
  obtain ⟨_, _, s', cZ', hmaxZ', hcZ'', hs', hτ'⟩ := B.exists_pullback_of_residue
    (D.toRingHom.comp s.toRingHom) hZ (fun a ↦ by
      change D (s ⟨_, hZ (i a)⟩) = _
      rw [← hcZ', ← hconst, ← hDι]
      rfl)
    (fun z hz ↦ hmaxZ z fun h ↦ hz (by simp [h]))
  have hsymm (x : Kbar L B.fieldType) :
      B.e.symm (x : Ω B.fieldType) = ((B.w.symm x : Kbar E FE) : Ω FE) := by
    apply B.e.injective
    rw [B.e.apply_symm_apply, B.e_constants, B.w.apply_symm_apply]
  have hconst' (x : Kbar L B.fieldType) : r' (cW' x) = s' (cZ' x) := by
    have h1 : (⟨B.e.symm (cW' x : Ω B.fieldType), (cW' x).property⟩ : W) = cW (B.w.symm x) :=
      Subtype.ext (show B.e.symm (cW' x : Ω B.fieldType) = _ by rw [hcW'', hsymm, hcW])
    have h2 : (⟨B.e.symm (cZ' x : Ω B.fieldType), (cZ' x).property⟩ : Z) = cZ (B.w.symm x) :=
      Subtype.ext (show B.e.symm (cZ' x : Ω B.fieldType) = _ by rw [hcZ'', hsymm, hcZ])
    rw [hr', hs']
    exact congrArg D ((congrArg r h1).trans ((hconst _).trans (congrArg s h2).symm))
  -- decomposition elements acting through an element of `V` that comes from `G_C` fix `L`
  have hfix (g : SAV.GK C) (g₀ : SAV.GK (SAV.Place.finite w).Completion)
      (hg₀ : ∀ x, D (g₀ x) = g (D x)) {U : ValuationSubring (Ω FE)} [Algebra E U]
      [IsScalarTower E U (Ω FE)] (t : U →ₐ[E] AlgebraicClosure (SAV.Place.finite w).Completion)
      (cU : Kbar E FE →ₐ[E] U) (hcU : ∀ x, (cU x : Ω FE) = x) (ht : ∀ x, t (cU x) = r (cW x))
      (σ : decompositionSubgroup FE U) (hσ : ∀ z : U, t (σ • z) = g₀ (t z)) :
      σ.val ∈ B.j.range := by
    rw [B.j_range, Subgroup.mem_comap, B.γ_mem_range]
    intro a
    apply (t.toRingHom.comp cU.toRingHom).injective
    have h1 : cU (res E FE σ.val (i a)) = σ • cU (i a) := Subtype.ext (by
      rw [hcU, res_apply_coe]
      change _ = σ.val ((cU (i a) : U) : Ω FE)
      rw [hcU])
    have h2 : g₀ (t (cU (i a))) = t (cU (i a)) := by
      rw [ht]
      apply D.injective
      rw [hg₀]
      change g (D (((r.toRingHom.comp cW.toRingHom).comp i) a)) =
        D (((r.toRingHom.comp cW.toRingHom).comp i) a)
      rw [hDι, IsScalarTower.algebraMap_apply L C (AlgebraicClosure C), AlgEquiv.commutes]
    change t (cU (res E FE σ.val (i a))) = t (cU (i a))
    rw [h1, hσ, h2]
  have heq' : ∀ g : SAV.GK C,
      ∃ (σ : decompositionSubgroup B.fieldType (W.comap B.e.symm.toRingHom))
        (τ : decompositionSubgroup B.fieldType (Z.comap B.e.symm.toRingHom)),
      ((σ.val * τ.val⁻¹ : Gal(Ω B.fieldType / B.fieldType)) : Pi1 L B.fieldType) ∈
        (⁅(pi1Res L B.fieldType).ker, (pi1Res L B.fieldType).ker⁆ :
          Subgroup (Pi1 L B.fieldType)).topologicalClosure ∧
      (∀ z, r' (σ • z) = g (r' z)) ∧ ∀ z, s' (τ • z) = g (s' z) := by
    intro g
    obtain ⟨g₀, hg₀V, hg₀⟩ := hDV g
    obtain ⟨σ, τ, hστ, hσ, hτ⟩ := hV g₀ hg₀V
    obtain ⟨σ', hσ'j⟩ := hfix g g₀ hg₀ r cW hcW (fun _ ↦ rfl) σ hσ
    obtain ⟨τ', hτ'j⟩ := hfix g g₀ hg₀ s cZ hcZ (fun x ↦ (hconst x).symm) τ hτ
    obtain ⟨hσW, hσr⟩ := hσ' σ σ' hσ'j
    obtain ⟨hτZ, hτs⟩ := hτ' τ τ' hτ'j
    refine ⟨⟨σ', hσW⟩, ⟨τ', hτZ⟩, B.mem_closure_commutator_of_ι_mem ?_, fun z ↦ ?_, fun z ↦ ?_⟩
    · change B.ι ((σ' * τ'⁻¹ : Gal(Ω B.fieldType / B.fieldType)) : Pi1 L B.fieldType) ∈ _
      rw [← B.ι_apply, map_mul, map_inv, hσ'j, hτ'j]
      exact hστ
    · rw [hσr, hr']
      change D (r (σ • _)) = g (D (r _))
      rw [hσ, hg₀]
    · rw [hτs, hs']
      change D (s (τ • _)) = g (D (s _))
      rw [hτ, hg₀]
  -- `y` in the constant extension
  obtain ⟨y', hy'⟩ : ∃ y' : B.fieldType,
      algebraMap B.fieldType (Ω B.fieldType) y' = B.e (algebraMap FE (Ω FE) y) := by
    have h : B.e (algebraMap FE (Ω FE) y) ∈
        (algebraMap B.fieldType (Ω B.fieldType)).fieldRange := by
      rw [B.compositum]
      exact le_sup_right (α := Subfield (Ω B.fieldType)) ⟨_, ⟨y, rfl⟩, rfl⟩
    exact h
  have hyy : B.e.symm (algebraMap B.fieldType (Ω B.fieldType) y') = algebraMap FE (Ω FE) y := by
    rw [hy', B.e.symm_apply_apply]
  have hyW' : algebraMap B.fieldType (Ω B.fieldType) y' ∈ W.comap B.e.symm.toRingHom := by
    change B.e.symm _ ∈ W
    rw [hyy]
    exact hyW
  obtain ⟨hyZ', h⟩ := eq_of_mod_commutator_of_isRational B.curve (by rw [B.genus_eq]; omega) hP
    r' s' cW' cZ' hcW'' hcZ'' hconst' hmaxW' hmaxZ' heq' y' hyW'
  have hyZ : algebraMap FE (Ω FE) y ∈ Z := by
    have h' : B.e.symm (algebraMap B.fieldType (Ω B.fieldType) y') ∈ Z := hyZ'
    rwa [hyy] at h'
  refine ⟨hyZ, D.injective ?_⟩
  calc D (r ⟨_, hyW⟩) = r' ⟨_, hyW'⟩ := by
        rw [hr']
        exact congrArg (fun z ↦ D (r z)) (Subtype.ext hyy).symm
    _ = s' ⟨_, hyZ'⟩ := h
    _ = D (s ⟨_, hyZ⟩) := by
        rw [hs']
        exact congrArg (fun z ↦ D (s z)) (Subtype.ext hyy)

end SectionConjecture.PartI
