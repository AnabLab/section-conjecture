import SectionConjecture.LogBound.PeriodFlags.JetOrdinary
import SectionConjecture.LogBound.JointPlan.Centres.ListMarkers
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Frames
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.LatticeGerms
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# Ordinary weights of the jet sum in monomial coordinates

For #2720 and #2721, trperiod 1098–1116, 1167–1175 and 1237–1253.
The two polynomial powers use different weights per variable. Compute
their filtrations before the common shift, then read the rational cut
at the marker used in the integral restriction.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
open FlagInterpolation KummerPanel Matrix
open JointPlan.Centres.Restriction.Basis (movingWeight)

/-- A surjective matrix preserving the coordinate weights maps each standard
filtration step onto the corresponding step in the target. -/
theorem map_std_of_surjective {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) (w : I → ℤ) (u : J → ℤ)
    (surj : Function.Surjective A.mulVec) (same : ∀ i j, A i j ≠ 0 → w i = u j) (p : ℤ) :
    (FlagInterpolation.std u p).map A.mulVecLin = FlagInterpolation.std w p := by
  have preserve (x : J → ℂ) (hx : x ∈ FlagInterpolation.std u p) :
      A.mulVecLin x ∈ FlagInterpolation.std w p := by
    refine FlagInterpolation.mem_std.mpr fun i hi => ?_
    change ∑ j, A i j * x j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : A i j = 0
    · rw [h, zero_mul]
    · rw [FlagInterpolation.mem_std.mp hx j ((same i j h).symm.trans_lt hi), mul_zero]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact preserve x hx
  · intro y hy
    obtain ⟨x, hxy⟩ := surj y
    let z : J → ℂ := fun j => if u j < p then 0 else x j
    have hz : z ∈ FlagInterpolation.std u p :=
      FlagInterpolation.mem_std.mpr fun j hj => ite_eq_left hj
    refine ⟨z, hz, ?_⟩
    funext i
    by_cases hi : w i < p
    · exact (FlagInterpolation.mem_std.mp (preserve z hz) i hi).trans
        (FlagInterpolation.mem_std.mp hy i hi).symm
    · rw [← hxy]
      change ∑ j, A i j * z j = ∑ j, A i j * x j
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : A i j = 0
      · rw [h, zero_mul, zero_mul]
      · have hj : ¬ u j < p := by rwa [← same i j h]
        exact congrArg (A i j * ·) (show z j = x j from ite_eq_right hj)

/-- Multiplication by the path preserves degree, while multiplication by
a linear variable adds one to the degree and hence contributes weight `-a`. -/
theorem productMatrix_weight {h m : ℕ} (a : ℤ) (ν : Request h (m + 1))
    (r : Request h m × (Unit ⊕ Fin h))
    (nz : (productMatrix h m).map (algebraMap ℚ ℂ) ν r ≠ 0) :
    -a * (ν.degree : ℤ) = -a * (r.1.degree : ℤ) +
      Sum.elim (fun _ => (0 : ℤ)) (fun _ => -a) r.2 := by
  rcases r with ⟨μ, b | j⟩
  · have e : ν.exp = μ.exp := by
      by_contra hne
      exact nz (by simp [productMatrix, hne])
    simp [Request.degree, e]
  · have e : ν.exp = μ.exp + Pi.single j 1 := by
      by_contra hne
      exact nz (by simp [productMatrix, hne])
    have deg : ν.degree = μ.degree + 1 := by
      simp [Request.degree, e, Finset.sum_add_distrib]
    change -a * (ν.degree : ℤ) = -a * (μ.degree : ℤ) + -a
    rw [deg, Nat.cast_add, Nat.cast_one, mul_add, mul_one]

/-- Strictness for a jointly surjective family of Hodge morphisms.
Project an arbitrary lift of a Deligne component onto that component
in each summand. -/
private theorem joint_weight {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    [DecidableEq I] [DecidableEq J]
    (M : L → MHS J) (B : MHS I) (T : Matrix I (L × J) ℂ) (D : L → Matrix I J ℂ)
    (hom : ∀ j, (M j).IsHom B (D j)) (onto : Function.Surjective T.mulVec)
    (columns : ∀ x, T.mulVecLin x = ∑ j, (D j).mulVecLin (fun p => x (j, p)))
    (k : ℤ) (S : Submodule ℂ (L × J → ℂ))
    (steps : ∀ x, x ∈ S ↔ ∀ j, (fun p => x (j, p)) ∈ (M j).W k) :
    B.W k = S.map T.mulVecLin := by
  apply le_antisymm
  · rw [B.W_eq]
    refine DirectSum.part_le fun i hi b hb => ?_
    obtain ⟨x, hx⟩ := onto b
    change T.mulVecLin x = b at hx
    let t (j : L) := (M j).internal.proj i (fun p => x (j, p))
    refine ⟨fun a => t a.1 a.2, (steps _).mpr (fun j => ?_), ?_⟩
    · change (M j).internal.proj i (fun p => x (j, p)) ∈ (M j).W k
      have hp := (M j).internal.proj_mem i (fun p => x (j, p))
      exact (M j).opposed.monoW hi ((M j).piece_le_W i hp)
    · rw [columns]
      calc
        _ = B.internal.proj i (T.mulVecLin x) := by
          rw [columns, map_sum]
          exact Finset.sum_congr rfl fun j _ =>
            ((M j).internal.proj_natural B.internal (hom j).map_piece i
              (fun p => x (j, p))).symm
        _ = b := by rw [hx, B.internal.proj_same hb]
  · rintro _ ⟨x, hx, rfl⟩
    rw [columns]
    exact Submodule.sum_mem _ fun j _ => (hom j).map_W k ⟨_, (steps x).mp hx j, rfl⟩

/-- The common path has weight zero and the individual loops have weight two. -/
theorem CommonBoundary.weight {H : Hall} {h : ℕ} {y : Fin h → H.Aˣ}
    {z : Fin h → C(H.Mark, ℂ)} {hz : ∀ j v, Complex.exp (z j v) = H.eval v (y j)}
    {B : Panel 2 H (Unit ⊕ Fin h)} (e : CommonBoundary hz B) (v : H.Mark) (k : ℤ) :
    (B.fiber v).W k = FlagInterpolation.std
      (Sum.elim (fun _ : Unit => (0 : ℤ)) (fun _ : Fin h => -2)) (-k) := by
  let T := (torusTotal h).map (algebraMap ℚ ℂ)
  let D (j : Fin h) := (torusColumn j).map (algebraMap ℚ ℂ)
  let M (j : Fin h) := (kummerPanel (hz j)).fiber v
  let u (a : Fin h × Fin 2) : ℤ := if a.2 = 0 then -2 else 0
  let w : Unit ⊕ Fin h → ℤ := Sum.elim (fun _ => 0) (fun _ => -2)
  have onto : Function.Surjective T.mulVec :=
    ((torusTotal h).surjective_mulVec_map_iff (algebraMap ℚ ℂ)).mpr e.onto
  have same (i : Unit ⊕ Fin h) (a : Fin h × Fin 2) (ha : T i a ≠ 0) : w i = u a := by
    have hi : i = (if a.2 = 0 then Sum.inr a.1 else Sum.inl ()) := by
      by_contra hn
      exact ha (by simp [T, torusTotal, torusColumn, hn])
    rw [hi]
    by_cases h0 : a.2 = 0 <;> simp [w, u, h0]
  have hom (j : Fin h) : (M j).IsHom (B.fiber v) (D j) := by
    obtain ⟨f, hf, _⟩ := e.arrow j
    have hm := f.morph v
    rw [hf] at hm
    exact hm
  have columns (x : Fin h × Fin 2 → ℂ) :
      T.mulVecLin x = ∑ j, (D j).mulVecLin (fun p => x (j, p)) := by
    funext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, _root_.dotProduct, Finset.sum_apply,
      Fintype.sum_prod_type, T, D, torusTotal, Matrix.map_apply, Matrix.of_apply]
  have steps (x : Fin h × Fin 2 → ℂ) :
      x ∈ FlagInterpolation.std u (-k) ↔ ∀ j, (fun p => x (j, p)) ∈ (M j).W k := by
    rw [FlagInterpolation.mem_std, Prod.forall]
    refine forall_congr' fun j => ?_
    change (∀ p : Fin 2, u (j, p) < -k → x (j, p) = 0) ↔ (fun p => x (j, p)) ∈ kW k
    rw [Fin.forall_fin_two, show u (j, 0) < -k ↔ k < 2 from neg_lt_neg_iff,
      show u (j, 1) < -k ↔ k < 0 by change (0 : ℤ) < -k ↔ k < 0; omega]
    unfold kW
    split_ifs with h0 h2
    · simp [h0, show k < 2 by omega, funext_iff, Fin.forall_fin_two]
    · simp [h0, h2, mem_lineW]
    · simp [h0, h2]
  exact (joint_weight M (B.fiber v) T D hom onto columns k _ steps).trans
    (map_std_of_surjective T w u onto same (-k))

section Weights

variable {H : Hall} {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

private theorem unit_weight (H : Hall) (I : Type) [DecidableEq I] [Fintype I]
    (v : H.Mark) (k : ℤ) :
    ((Panel.powers 2 H I 0).fiber v).W k = std (fun _ : I => 0) (-k) := by
  change stepW (I → ℂ) (-0 + -0) k = _
  ext x
  rw [stepW, mem_std]
  split
  · exact ⟨fun _ _ h => by omega, fun _ => trivial⟩
  · rw [Submodule.mem_bot]
    exact ⟨fun e i _ => congrFun e i, fun h => funext fun i => h i (by omega)⟩

private theorem tensor_weight {P : Panel 2 H I} {Q : Panel 2 H J}
    (v : H.Mark) (p : I → ℤ) (q : J → ℤ)
    (hP : ∀ k, (P.fiber v).W k = std p (-k))
    (hQ : ∀ k, (Q.fiber v).W k = std q (-k)) (k : ℤ) :
    ((P.tensor Q).fiber v).W k = std (fun r : I × J => p r.1 + q r.2) (-k) := by
  rw [← tensor_std (k := ℂ) p q]
  change convSub vecTensor (P.fiber v).W (Q.fiber v).W k =
    convSub vecTensor (std p) (std q) (-k)
  apply le_antisymm
  · apply convSub_le
    intro l m e
    rw [hP l, hQ m]
    exact le_convSub _ _ _ (by omega)
  · apply convSub_le
    intro l m e
    have t := le_convSub vecTensor (P.fiber v).W (Q.fiber v).W (show -l + -m = k by omega)
    rwa [hP, hQ, neg_neg, neg_neg] at t

variable {h d R : ℕ} {A B : Panel 2 H (Unit ⊕ Fin h)}

/-- Compute the polynomial weights by strictness of the actual quotient
at each multiplication. The boundary has weight zero. -/
theorem PolynomialPower.weight {P : Panel 2 H (Request h d)} (pow : PolynomialPower A d P)
    (v : H.Mark) (a : ℤ)
    (base : ∀ k, (A.fiber v).W k =
      std (Sum.elim (fun _ => 0) (fun _ => -a)) (-k)) (k : ℤ) :
    (P.fiber v).W k = std (fun ν => -a * (ν.degree : ℤ)) (-k) := by
  induction pow generalizing k with
  | zero =>
    have e : (fun ν : Request h 0 => -a * (ν.degree : ℤ)) = fun _ => 0 := by
      funext ν
      rw [Nat.eq_zero_of_le_zero ν.degree_le, Nat.cast_zero, mul_zero]
    rw [e]
    exact unit_weight H _ v k
  | @succ m P Q prev f epi betti _ ih =>
    have onto : Function.Surjective (f.β.map (algebraMap ℚ ℂ)).mulVec :=
      (surjective_mulVec_map_iff ..).mpr epi
    have e := (f.morph v).triple.strictW_surj ((P.tensor A).fiber v).opposed
      (Q.fiber v).opposed onto k
    rw [← e, tensor_weight v _ _ ih base, betti]
    rw [betti] at onto
    exact map_std_of_surjective _ _ _ onto (productMatrix_weight a) _

end Weights

variable {H : Hall} {h d R : ℕ} {A B : Panel 2 H (Unit ⊕ Fin h)}
  {y : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
  {hz : ∀ j v, Complex.exp (z j v) = H.eval v (y j)}
  {P : Panel 2 H (Request h d)} {Q : Panel 2 H (Request h (R - 1))}

/-- Descending degrees before the common twist. The first request in
the second block labels a copy and contributes no weight. -/
def jetDegrees (h d R : ℕ) : Ix h d R → ℤ :=
  Sum.elim (fun ν => -1 * (ν.degree : ℤ)) (fun r => -2 * (r.2.degree : ℤ))

/-- The actual ordinary jet panel has the prescribed coordinate weights
at every mark. The abelian input is the weight formula of
`AbelianPanel.Standard.weight`. -/
theorem jetSum_weight (v : H.Mark)
    (ha : ∀ k, (A.fiber v).W k = std (-AbelianPanel.relativeWeight) (-k))
    (hb : CommonBoundary hz B) (hp : PolynomialPower A d P) (hq : PolynomialPower B (R - 1) Q)
    (k : ℤ) :
    ((jetSum (R := R) P Q).fiber v).W k = std (jetDegrees h d R) (-k) := by
  have base (l : ℤ) : (A.fiber v).W l =
      std (Sum.elim (fun _ => 0) (fun _ => -1)) (-l) := by
    rw [ha]
    have e : -(AbelianPanel.relativeWeight (ι := Fin h)) =
        Sum.elim (fun _ => 0) (fun _ => -1) := by
      funext j
      cases j <;> simp [AbelianPanel.relativeWeight]
    rw [e]
  have right := tensor_weight v _ _ (unit_weight H (Request h d) v)
    (hq.weight v 2 (hb.weight v)) k
  change sumSub ((P.fiber v).W k)
    ((((Panel.powers 2 H (Request h d) 0).tensor Q).fiber v).W k) = _
  rw [hp.weight v 1 base, right]
  ext x
  rw [mem_sumSub, mem_std, mem_std, mem_std]
  simp only [Sum.forall, jetDegrees, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, zero_add]

/-- Read the same weight flag over the rationals at the marker threshold.
The factor of two and the common offset are applied before rounding. -/
theorem jetSum_weight_cut (v : H.Mark)
    (ha : ∀ k, (A.fiber v).W k = std (-AbelianPanel.relativeWeight) (-k))
    (hb : CommonBoundary hz B) (hp : PolynomialPower A d P) (hq : PolynomialPower B (R - 1) Q)
    (T : ModuleFlag ℚ (Ix h d R))
    (ht : ∀ k, T.vecScale (Rat.castHom ℂ) k = ((jetSum (R := R) P Q).fiber v).W (-k))
    (t : ℝ) :
    T (-⌊2 * (t - R)⌋) = Submodule.pi {c | t < movingWeight (R := R) c} ⊥ := by
  let k : ℤ := -⌊2 * (t - R)⌋
  have eq : T k = std (jetDegrees h d R) k := by
    apply vecSpan_injective (Rat.castHom ℂ)
    rw [vecSpan_std]
    exact (ht k).trans (by rw [jetSum_weight v ha hb hp hq, neg_neg])
  change T k = _
  rw [eq]
  have cutoff (c : Ix h d R) : jetDegrees h d R c < k ↔ t < movingWeight (R := R) c := by
    rw [show jetDegrees h d R c < k ↔ ⌊2 * (t - R)⌋ < -(jetDegrees h d R c) by
      unfold k
      omega, Int.floor_lt]
    rcases c with c | c <;> simp [jetDegrees, movingWeight] <;> constructor <;>
      intro hlt <;> linarith
  ext x
  rw [mem_std]
  change _ ↔ ∀ c, t < movingWeight (R := R) c → x c = 0
  simp only [cutoff]

end SectionConjecture.LogBound.PeriodFlags
