import SectionConjecture.LogBound.TorusExpansion.InvariantChart

/-!
# Invariant forms on formal points

The chain rule for a pulled-back form only needs the chain rule for
series. It does not require the algebraic Kähler module of a formal
power series ring to have a finite basis.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open SAV AV Vertical AlgebraicGeometry OAI.NumberTheory.Transcendence
open InverseChart FormalExtension MvPowerSeries

variable {k σ T : Type} [Field k] {G : AbVar k} {O : OriginChart G} {n r : ℕ}
    {W : Vertical.Universal G n} {s : W.family.Normalized O} {u : σ → O.R}
    {b : Parameters O.origin u} {e : b.J ⊕ Fin n ≃ Fin r}

local notation "A" => MvPowerSeries (Fin r) k
local notation "B" => MvPowerSeries T k

/-- The scalar coefficient in one formal coordinate. -/
def velocity (ℓ : Module.Dual k W.E.total.ratLie) (Y : W.family.B B) (j : T) : B :=
  (pderiv j).liftKaehlerDifferential (AGp.invariant ℓ Y)

set_option maxHeartbeats 400000 in
theorem velocity_add (ℓ : Module.Dual k W.E.total.ratLie) (Y Z : W.family.B B) (j : T) :
    velocity ℓ (Y + Z) j = velocity ℓ Y j + velocity ℓ Z j := by
  let L := (pderiv j : Derivation k B B).liftKaehlerDifferential
  have h := AGp.invariant_add (G := W.E.total) («A» := B) ℓ Y Z
  exact (congrArg L h).trans (L.map_add (AGp.invariant ℓ Y) (AGp.invariant ℓ Z))

private theorem chain (p : Fin r → B) (hp : HasSubst p) (j : T)
    (ω : Ω[A⁄k]) :
    let f := substAlgHom (R := k) hp
    letI : Algebra A B := f.toAlgebra
    letI : IsScalarTower k A B := .of_algebraMap_eq' f.comp_algebraMap.symm
    (pderiv j).liftKaehlerDifferential (KaehlerDifferential.map k k A B ω) =
      ∑ i, f ((pderiv i).liftKaehlerDifferential ω) * pderiv j (p i) := by
  intro f
  letI : Algebra A B := f.toAlgebra
  letI : IsScalarTower k A B := .of_algebraMap_eq' f.comp_algebraMap.symm
  have hω : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D k A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hω using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    simp only [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D]
    change pderiv j (f a) = ∑ i, f (pderiv i a) * pderiv j (p i)
    simpa only [f, substAlgHom_apply] using pderiv_subst_eq_sum hp j a
  | zero =>
    rw [(KaehlerDifferential.map k k A B).map_zero]
    simp
  | add y z _ _ hy hz =>
    simp only [map_add, hy, hz, add_mul, Finset.sum_add_distrib]
  | smul a y _ hy =>
    rw [map_smul, LinearMap.map_smul_of_tower, hy, Algebra.smul_def, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, map_mul, mul_assoc] <;> rfl

set_option maxHeartbeats 400000 in
/-- A presentation by `p` is substitution into the universal point. -/
theorem velocity_subst {Y : W.family.B A} (hY : Presents s e X Y)
    {p : Fin r → B} {Z : W.family.B B} (hZ : Presents s e p Z)
    (ℓ : Module.Dual k W.E.total.ratLie) (j : T) :
    velocity ℓ Z j = ∑ i, subst p (velocity ℓ Y i) * pderiv j (p i) := by
  have hp := hasSubst_of_constantCoeff_zero hZ.centered
  have H := hY.substitute hZ.centered
  simp only [subst_X hp] at H
  let f := substAlgHom (R := k) hp
  let := f.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq' f.comp_algebraMap.symm
  have hi : AGp.invariant ℓ (W.family.map f Y) =
      KaehlerDifferential.map k k A B (AGp.invariant ℓ Y) :=
    (AGp.map_invariant _ _).symm
  have he : W.family.map f Y = Z := H.unique hZ
  rw [← he, velocity, hi]
  simpa only [substAlgHom_apply, velocity] using chain p hp j (AGp.invariant ℓ Y)

/-- Two axes of the universal sum, read in the same Lie coordinates. -/
theorem velocity_axes {Y : W.family.B A} (hY : Presents s e X Y)
    {a : Fin r ↪ T} {Z : W.family.B B} (hZ : Presents s e (fun i => X (a i)) Z)
    (ℓ : Module.Dual k W.E.total.ratLie) (j : Fin r) :
    velocity ℓ Z (a j) = subst (fun i => X (a i)) (velocity ℓ Y j) := by
  rw [velocity_subst hY hZ, Finset.sum_eq_single j]
  · rw [pderiv_X_self, mul_one]
  · intro i _ h
    rw [pderiv_X_of_ne (a.injective.ne h), mul_zero]
  · simp

theorem velocity_off_axis {Y : W.family.B A} (hY : Presents s e X Y)
    {a : Fin r ↪ T} {Z : W.family.B B} (hZ : Presents s e (fun i => X (a i)) Z)
    (ℓ : Module.Dual k W.E.total.ratLie) {j : T} (hj : j ∉ Set.range a) :
    velocity ℓ Z j = 0 := by
  rw [velocity_subst hY hZ]
  apply Finset.sum_eq_zero
  intro i _
  rw [pderiv_X_of_ne (fun h => hj ⟨i, h⟩), mul_zero]

end SectionConjecture.LogBound.TorusExpansion
