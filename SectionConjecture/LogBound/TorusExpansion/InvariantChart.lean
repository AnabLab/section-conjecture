import SectionConjecture.LogBound.PeriodFlags.ChartFlag
import SectionConjecture.LogBound.RegularForms.GermDerivatives
import SectionConjecture.LogBound.TorusExpansion.TranslatedLog

/-!
# Coefficients of invariant differentials in scalar coordinates

The same coefficient, in the chart ring itself, gives the value of
the invariant differential in the generic field and in the formal
inverse chart. Translation by a point of the ground field disappears.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open AlgebraicGeometry OAI.NumberTheory.Transcendence Vertical MvPowerSeries

variable {k A B : Type} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {G : AGp (Sp k)} {h : ℕ}

theorem invariant_coord {z : Fin h → A} (hz : (algebraMap k A).FormalChart z)
    (f : A →ₐ[k] B) (δ : Derivation k B B) (j : Fin h)
    (hd : ∀ i, δ (f (z i)) = if j = i then 1 else 0)
    (ℓ : Module.Dual k G.ratLie) (Y : G.pt (base k A)) :
    δ.liftKaehlerDifferential (AGp.invariant ℓ (G.map f.toRingHom (base_map f) Y)) =
      f (hz.basis.repr (AGp.invariant ℓ Y) j) := by
  let := f.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq' f.comp_algebraMap.symm
  have hi : AGp.invariant ℓ (G.map f.toRingHom (base_map f) Y) =
      KaehlerDifferential.map k k A B (AGp.invariant ℓ Y) :=
    (AGp.map_invariant _ _).symm
  let L := (δ.liftKaehlerDifferential.restrictScalars A).comp
    (KaehlerDifferential.map k k A B)
  have hb (i : Fin h) : L (hz.basis i) = if j = i then 1 else 0 := by
    change δ.liftKaehlerDifferential (KaehlerDifferential.map k k A B (hz.basis i)) = _
    rw [hz.basis_apply, KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D]
    exact hd i
  rw [hi]
  change L (AGp.invariant ℓ Y) = _
  have hs := congrArg L (hz.basis.sum_repr (AGp.invariant ℓ Y))
  rw [← hs, map_sum, Finset.sum_eq_single j]
  · rw [map_smul, hb, if_pos rfl, Algebra.smul_def, mul_one] <;> rfl
  · intro i _ hi
    rw [map_smul, hb, if_neg (Ne.symm hi), smul_zero]
  · simp

/-- The constant translation used before applying the formal logarithm
does not contribute a differential. -/
theorem invariant_sub_const (ℓ : Module.Dual k G.ratLie) (Y : G.pt (base k A))
    (T : G.pt (base k k)) :
    AGp.invariant ℓ (Y - G.map (Algebra.ofId k A).toRingHom
      (base_map (Algebra.ofId k A)) T) = AGp.invariant ℓ Y := by
  let Z := G.map (Algebra.ofId k A).toRingHom (base_map (Algebra.ofId k A)) T
  have hi : AGp.invariant ℓ Z = KaehlerDifferential.map k k k A (AGp.invariant ℓ T) :=
    (AGp.map_invariant _ _).symm
  have : Subsingleton Ω[k⁄k] := KaehlerDifferential.subsingleton_of_surjective k k
    (fun x => ⟨x, rfl⟩)
  have h0 : AGp.invariant ℓ Z = 0 := by
    rw [hi, show AGp.invariant ℓ T = 0 from Subsingleton.elim _ _, map_zero]
  have e := AGp.invariant_add ℓ (Y - Z) Z
  rw [sub_add_cancel, h0, add_zero] at e
  exact e.symm

theorem invariant_inverse {z : Fin h → A} (hz : (algebraMap k A).FormalChart z)
    (χ : A →ₐ[k] k) (F : A →ₐ[k] MvPowerSeries (Fin h) k)
    (hF : ∀ i, F (z i) = C (χ (z i)) + X i)
    (ℓ : Module.Dual k G.ratLie) (Y : G.pt (base k A)) (T : G.pt (base k k))
    (j : Fin h) :
    (pderiv j).liftKaehlerDifferential (AGp.invariant ℓ
      (G.map F.toRingHom (base_map F) (Y - G.map (Algebra.ofId k A).toRingHom
        (base_map (Algebra.ofId k A)) T))) =
      F (hz.basis.repr (AGp.invariant ℓ Y) j) := by
  have hd (i : Fin h) : pderiv j (F (z i)) = if j = i then 1 else 0 := by
    rw [hF, map_add, pderiv_C, zero_add]
    by_cases e : j = i
    · rw [e, pderiv_X_self, if_pos rfl]
    · rw [pderiv_X_of_ne (Ne.symm e), if_neg e]
  rw [invariant_coord hz F _ j hd, invariant_sub_const]

end SectionConjecture.LogBound.TorusExpansion
