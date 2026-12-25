import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.Valuation.RamificationGroup
import OAI.NumberTheory.Transcendence.Deep.Integral.Roots

/-!
# Simple roots over the inertia field

For the specialization argument in §5 (`splitglobal.tex`, lines 103–108), we descend
simple roots from a valuation ring of an algebraic closure. Inertia preserves the
residue of each lift, so uniqueness forces the lift to lie in the inertia field.
-/

noncomputable section

open Polynomial IsLocalRing
open OAI.NumberTheory.Transcendence.Deep (aic_val)

namespace SectionConjecture.Standard.Inertia

/-- A simple root in the larger residue field lifts to a root in the subring. -/
def LiftsSimpleRoots {W : Type} [CommRing W] [IsLocalRing W] (R : Subring W) : Prop :=
  ∀ (f : R[X]), f.Monic → ∀ a : ResidueField W,
    (f.map ((residue W).comp R.subtype)).IsRoot a →
    (f.map ((residue W).comp R.subtype)).derivative.eval a ≠ 0 →
    ∃ b : R, f.IsRoot b ∧ residue W (R.subtype b) = a

/-- The intersection of a valuation ring with a subfield reflects units. -/
theorem unit_of_intersection {K C : Type} [Field K] [Field C] [Algebra K C]
    (W : ValuationSubring C) (T : IntermediateField K C) (x : W)
    (hx : x ∈ T.toSubalgebra.toSubring.comap W.subtype) (hu : IsUnit x) :
    IsUnit (⟨x, hx⟩ : T.toSubalgebra.toSubring.comap W.subtype) := by
  obtain ⟨u, rfl⟩ := hu
  have hi : ((u⁻¹ : Wˣ) : W) ∈ T.toSubalgebra.toSubring.comap W.subtype := by
    change W.subtype (↑(u⁻¹) : W) ∈ T
    have e := congrArg W.subtype (Units.inv_mul u)
    rw [map_mul, map_one] at e
    rw [eq_inv_of_mul_eq_one_left e]
    exact inv_mem hx
  refine ⟨⟨_, ⟨_, hi⟩, ?_, ?_⟩, rfl⟩
  · exact Subtype.ext (Units.mul_inv u)
  · exact Subtype.ext (Units.inv_mul u)

/-- A ring automorphism preserving the polynomial and acting trivially on residues
fixes a lift of a simple root. -/
theorem eq_of_inertia {W : Type} [CommRing W] [IsLocalRing W] (σ : W ≃+* W)
    (hσ : ∀ b : W, residue W (σ b) = residue W b)
    {g : W[X]} (hg : g.map σ.toRingHom = g) {x : W} (hx : g.eval x = 0)
    (hd : IsUnit (g.derivative.eval x)) : σ x = x := by
  have hroot : g.eval (σ x) = 0 := by
    have he := eval_map_apply (p := g) σ.toRingHom x
    rw [hg, hx, map_zero] at he
    exact he
  have hsub : x - σ x ∈ maximalIdeal W := by
    rw [← residue_eq_zero_iff, map_sub, hσ, sub_self]
  exact (eq_of_eval_eq_zero_of_not_isUnit_sub hx hroot hsub hd).symm

/-- Descent of simple roots gives a strictly henselian subring when the larger
residue field is algebraically closed. -/
theorem strict_of_lifts {W : Type} [CommRing W] [IsLocalRing W] (R : Subring W)
    [IsLocalRing R] [IsLocalHom R.subtype] [IsAlgClosed (ResidueField W)]
    (h : LiftsSimpleRoots R) : HenselianLocalRing R ∧ IsSepClosed (ResidueField R) := by
  -- Restate `h` through the residue field extension `ψ : κ(R) → κ(W)`.
  obtain ⟨ψ, key⟩ : ∃ ψ : ResidueField R →+* ResidueField W,
      ∀ f : R[X], f.Monic → ∀ a : ResidueField W,
        (f.map (residue R)).eval₂ ψ a = 0 →
        (f.map (residue R)).derivative.eval₂ ψ a ≠ 0 →
        ∃ b : R, f.IsRoot b ∧ ψ (residue R b) = a := by
    refine ⟨ResidueField.map R.subtype, fun f hf a h0 h1 => ?_⟩
    have e : (f.map (residue R)).map (ResidueField.map R.subtype) =
        f.map ((residue W).comp R.subtype) := by
      rw [Polynomial.map_map, ResidueField.map_comp_residue]
    have k0 : (f.map ((residue W).comp R.subtype)).eval a = 0 := by
      rw [← e, eval_map]
      exact h0
    have k1 : (f.map ((residue W).comp R.subtype)).derivative.eval a ≠ 0 := by
      rw [← e, derivative_map, eval_map]
      exact h1
    obtain ⟨b, hb, hba⟩ := h f hf a k0 k1
    exact ⟨b, hb, (ResidueField.map_residue R.subtype b).trans hba⟩
  refine ⟨{ is_henselian := fun f hf a₀ h0 h1 => ?_ }, ?_⟩
  · -- Lift the image of the given root in the larger residue field.
    have e0 : (f.map (residue R)).eval₂ ψ (ψ (residue R a₀)) = 0 := by
      rw [eval₂_at_apply, eval_map_apply,
        (residue_eq_zero_iff _).2 h0, _root_.map_zero]
    have e1 : (f.map (residue R)).derivative.eval₂ ψ (ψ (residue R a₀)) ≠ 0 := by
      rw [eval₂_at_apply, derivative_map, eval_map_apply]
      intro hz
      exact (residue_ne_zero_iff_isUnit _).2 h1
        (ψ.injective (hz.trans (_root_.map_zero ψ).symm))
    obtain ⟨b, hb, hba⟩ := key f hf _ e0 e1
    have hres : residue R b = residue R a₀ := ψ.injective hba
    refine ⟨b, hb, ?_⟩
    rw [← residue_eq_zero_iff, _root_.map_sub, hres, sub_self]
  · -- Lift the polynomial, then lift a root in the larger residue field.
    refine IsSepClosed.of_exists_root _ fun p hp hirr hsep => ?_
    have hl := mem_lifts_of_surjective (f := residue R) residue_surjective p
    obtain ⟨f, hfp, -, hf⟩ := lifts_and_natDegree_eq_and_monic hl hp
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_eval₂_eq_zero ψ p
      (degree_pos_of_irreducible hirr).ne'
    have ha' : p.derivative.eval₂ ψ a ≠ 0 := hsep.eval₂_derivative_ne_zero ψ ha
    obtain ⟨b, hb, -⟩ := key f hf a (by rwa [hfp]) (by rwa [hfp])
    have hb' : f.eval b = 0 := hb
    refine ⟨residue R b, ?_⟩
    rw [← hfp, eval_map_apply, hb', _root_.map_zero]

section InertiaField

variable (K : Type) {C : Type} [Field K] [Field C] [Algebra K C] (W : ValuationSubring C)

local notation "I" => Subgroup.map
  (Subgroup.subtype (_root_.ValuationSubring.decompositionSubgroup K W))
  (_root_.ValuationSubring.inertiaSubgroup K W)

/-- Inertia fixes the simple lifts in the valuation ring of the algebraic closure. -/
theorem lifts_inertia [IsAlgClosed C] : LiftsSimpleRoots
    ((IntermediateField.fixedField I).toSubalgebra.toSubring.comap W.subtype) := by
  let R := (IntermediateField.fixedField I).toSubalgebra.toSubring.comap W.subtype
  intro f hf a ha hd
  let g := f.map R.subtype
  have ha' : (g.map (residue W)).eval a = 0 := by
    unfold g
    rw [map_map]
    exact ha
  have hd' : ((g.derivative).map (residue W)).eval a ≠ 0 := by
    unfold g
    rw [← derivative_map, map_map]
    exact hd
  obtain ⟨x, rfl⟩ := residue_surjective a
  rw [eval_map_apply, residue_eq_zero_iff] at ha'
  obtain ⟨y, hy, hyx⟩ := (aic_val W).lift_root (inferInstance : (maximalIdeal W).IsPrime)
    (hf.map R.subtype) x ha'
  have hey : residue W y = residue W x := by
    rwa [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  have hdy : IsUnit (g.derivative.eval y) := by
    rw [← residue_ne_zero_iff_isUnit, ← eval_map_apply, hey]
    exact hd'
  have hyR : y ∈ R := by
    change W.subtype y ∈ IntermediateField.fixedField I
    rw [IntermediateField.mem_fixedField_iff]
    rintro _ ⟨σ, hσ, rfl⟩
    let τ := MulSemiringAction.toRingAut (W.decompositionSubgroup K) W σ
    have hτ (b : W) : residue W (τ b) = residue W b := by
      change (MulSemiringAction.toRingAut (W.decompositionSubgroup K) (ResidueField W) σ)
        (residue W b) = _
      rw [show MulSemiringAction.toRingAut (W.decompositionSubgroup K) (ResidueField W) σ =
        1 from hσ]
      rfl
    have hfix : τ.toRingHom.comp R.subtype = R.subtype := by
      apply RingHom.ext
      intro z
      apply Subtype.ext
      exact (IntermediateField.mem_fixedField_iff I _).mp z.property _ ⟨σ, hσ, rfl⟩
    have hg : g.map τ.toRingHom = g := by
      unfold g
      rw [map_map, hfix]
    exact congrArg W.subtype (eq_of_inertia τ hτ hg hy hdy)
  exact ⟨⟨y, hyR⟩, (isRoot_map_iff R.subtype_injective).mp hy, hey⟩

end InertiaField

end SectionConjecture.Standard.Inertia
