import SectionConjecture.LogBound.AbelianPanel.DivisionPull
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ClosingPaths

/-!
# Relative multiplication in the marked Betti and arithmetic frames

For #2720, relativepaths 23–53. The map of pairs goes from D to [N]D. Its cohomological map goes
from the [N]D panel to the D panel. One calculation at the base
mark determines the pullback at every mark on the same Hall.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel

variable {ι : Type} [DecidableEq ι]

/-- Pullback for a positive division path with N L_D = L_Y − z Ω. -/
def divisionMatrix (R : Type) [CommRing R] (N : ℕ) (z : ι → ℤ) :
    Matrix (Unit ⊕ ι) (Unit ⊕ ι) R :=
  Matrix.fromBlocks 1 (Matrix.of fun _ i => -(z i : R)) 0
    ((N : R) • (1 : Matrix ι ι R))

lemma map_divisionMatrix {R S : Type} [CommRing R] [CommRing S]
    (σ : R →+* S) (N : ℕ) (z : ι → ℤ) :
    (divisionMatrix R N z).map σ = divisionMatrix S N z := by
  ext (i | i) (j | j) <;>
    simp [divisionMatrix, Matrix.one_apply, Matrix.natCast_apply, apply_ite] <;>
    split_ifs <;> simp_all

variable [Fintype ι]

/-- A shift by the projected logarithm minus the reference logarithm
changes the record from c to z when its row is c − z. -/
lemma divisionMatrix_shift (N : ℕ) (c z : ι → ℤ) :
    divisionMatrix ℚ N c *
        Matrix.fromBlocks 1 (Matrix.of fun (_ : Unit) i => (c i : ℚ) - (z i : ℚ)) 0 1 =
      divisionMatrix ℚ N z := by
  unfold divisionMatrix
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
  congr 1
  ext i j
  simp only [Matrix.add_apply, Matrix.of_apply]
  abel

private lemma expresses_divisionMatrix {V : Type} [AddCommGroup V] [Module ℚ V]
    (x y : Unit ⊕ ι → V) (N : ℕ) (z : ι → ℤ)
    (h₀ : x (.inl ()) = y (.inl ()))
    (hr : ∀ j, x (.inr j) = N • y (.inr j) - (z j : ℚ) • y (.inl ())) :
    Expresses (divisionMatrix ℚ N z) x y := by
  constructor
  rintro (u | j)
  · cases u
    simpa only [divisionMatrix, Fintype.sum_sum_type, Fintype.sum_unique,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.one_apply_eq,
      Matrix.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, one_smul] using h₀
  · rw [hr]
    simp [divisionMatrix, Fintype.sum_sum_type, Matrix.one_apply, Matrix.natCast_apply,
      ite_smul,
      Nat.cast_smul_eq_nsmul, sub_eq_add_neg, add_comm]

section Panel

variable {H : Hall} {G : AGp (Sp H.E)}
    (E : G.VecExt) (N : ℕ) (D : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    {a a' : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)}
    {d d' : Basis ι H.E ((single G.alg).HN 1)}

set_option maxHeartbeats 400000 in
/-- The positive boundary is fixed. The other columns at H.zero determine
the common Betti matrix of the geometric map, including its arithmetic action. -/
theorem Framed.division_panel_map (F : Framed (E.p.pt _ ((N • 𝟙 E.total).pt _ D)) a d)
    (K : Framed (E.p.pt _ D) a' d')
    (h : G.AbVar) (z : ι → ℤ)
    (cols : ∀ j, pullB (H.seat (H.loc H.zero)) ℚ 1 (divisionMap E N D)
        (F.m.b H.zero (.inr j)) =
      N • K.m.b H.zero (.inr j) - (z j : ℚ) • K.m.b H.zero (.inl ())) :
    ∃ u : F.P.Map K.P, u.β = divisionMatrix ℚ N z ∧
      Expresses u.dR (pullN 1 (divisionMap E N D) ∘ F.c) K.c ∧
      ∀ v, Expresses (divisionMatrix ℚ N z)
        (pullB (H.seat (H.loc v)) ℚ 1 (divisionMap E N D) ∘ F.m.b v) (K.m.b v) := by
  have := MarkedGeneratorLaws.holds
  obtain ⟨u, hd, hβ⟩ := MarkedGeneratorLaws.panel_map
    (H := H) (i := 1) (X := relative (E.p.pt _ ((N • 𝟙 E.total).pt _ D)))
    (Y := relative (E.p.pt _ D)) (m := F.m) (k := K.m) (d := F.c) (d' := K.c)
    (R := F.P) (S := K.P)
    (compatible_eCell G h (E.p.pt _ ((N • 𝟙 E.total).pt _ D)))
    (compatible_eCell G h (E.p.pt _ D)) F.frame K.frame (divisionMap E N D)
  have hu : u.β = divisionMatrix ℚ N z := by
    refine (hβ H.zero).unique (expresses_divisionMatrix _ _ N z ?_ cols)
      (K.m.b H.zero).linearIndependent
    simp only [Function.comp_apply, F.firstB, K.firstB, divisionMap, boundaryB,
      pullB_boundary]
  exact ⟨u, hu, hd, fun v => by rw [← hu]; exact hβ v⟩

end Panel

section Route

variable {H J : Hall} {P : Panel 2 H (Unit ⊕ ι)} {Q : Panel 2 J (Unit ⊕ ι)}
    (φ : Pass J H) (u : (P.pull φ).Map Q)
    (s t : J.Mark) (r : J.Route (J.loc s) (J.loc t)) (x y : H.Mark)
    (e : φ.pt (J.loc s) = H.loc x) (f : φ.pt (J.loc t) = H.loc y)

/-- If the two reference marks downstairs differ from the projected
marks, compose each Betti matrix on the right with the corresponding shift. -/
theorem ar_at_reference_marks :
    let σ := algebraMap ℚ ℚ_[2]
    (Q.tr s t r).val * (u.β * (P.shift x (φ.lift s) (e.symm.trans (φ.loc_lift s).symm)).val).map σ =
      (u.β * (P.shift y (φ.lift t) (f.symm.trans (φ.loc_lift t).symm)).val).map σ * (P.tr x y (φ.send e f r)).val := by
  have sq : (H.dock (e.symm.trans (φ.loc_lift s).symm)).trans (φ.sendLift s t r) =
      (φ.send e f r).trans (H.dock (f.symm.trans (φ.loc_lift t).symm)) :=
    Hom.send_dock_square φ.toHom φ.toHom rfl e f
      (φ.loc_lift s).symm (φ.loc_lift t).symm
      (e.symm.trans (φ.loc_lift s).symm) (f.symm.trans (φ.loc_lift t).symm) r
  have hd := congrArg (P.tr x (φ.lift t)) sq
  rw [P.tr_trans (t := φ.lift s), P.tr_trans (t := y), P.tr_dock, P.tr_dock] at hd
  let σ := algebraMap ℚ ℚ_[2]
  have hd' :
      (P.tr (φ.lift s) (φ.lift t) (φ.sendLift s t r)).val *
          (P.shift x (φ.lift s) (e.symm.trans (φ.loc_lift s).symm)).val.map σ =
        (P.shift y (φ.lift t) (f.symm.trans (φ.loc_lift t).symm)).val.map σ * (P.tr x y (φ.send e f r)).val :=
    congrArg Units.val hd
  have ha :
      (Q.tr s t r).val * u.β.map σ = u.β.map σ *
        (P.tr (φ.lift s) (φ.lift t) (φ.sendLift s t r)).val :=
    u.ar s t r
  dsimp only
  rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, ha, Matrix.mul_assoc, hd',
    Matrix.mul_assoc]

/-- The integral square for two endpoint records over a division cover.
The route downstairs is the one induced by the specified route upstairs. -/
theorem division_trZ_at_reference_marks (N : ℕ) (z w : ι → ℤ)
    (hs : u.β * (P.shift x (φ.lift s) (e.symm.trans (φ.loc_lift s).symm)).val = divisionMatrix ℚ N z)
    (ht : u.β * (P.shift y (φ.lift t) (f.symm.trans (φ.loc_lift t).symm)).val = divisionMatrix ℚ N w)
    (hP : P.toArithmeticSystem.Integral) (hQ : Q.toArithmeticSystem.Integral) :
    (hQ.trZ s t r).val * divisionMatrix ℤ_[2] N z =
      divisionMatrix ℤ_[2] N w * (hP.trZ x y (φ.send e f r)).val := by
  have sq := ar_at_reference_marks φ u s t r x y e f
  dsimp only at sq
  rw [hs, ht, map_divisionMatrix, map_divisionMatrix] at sq
  let ι₂ := algebraMap ℤ_[2] ℚ_[2]
  have hu : (hQ.trZ s t r).val.map ι₂ = (Q.tr s t r).val :=
    congrArg Units.val (hQ.up_trZ s t r)
  have hv : (hP.trZ x y (φ.send e f r)).val.map ι₂ = (P.tr x y (φ.send e f r)).val :=
    congrArg Units.val (hP.up_trZ x y (φ.send e f r))
  apply Matrix.map_injective (f := ι₂) Subtype.val_injective
  dsimp only
  rw [Matrix.map_mul, Matrix.map_mul, map_divisionMatrix, map_divisionMatrix, hu, hv]
  exact sq

end Route

end SectionConjecture.LogBound.AbelianPanel
