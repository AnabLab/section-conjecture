import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Systems
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Admissibility

import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.Glow

import SectionConjecture.LogBound.PlaneAnchor.ProjectiveGraphBase
import OAI.NumberTheory.Transcendence.Groups.RSys.Graph
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Pullbacks
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.VariationProofs

/-!
# The algebraic graph of a polarization in a given projective frame

This file proves C2.8 of the curve construction for issue #2721, as specified in issue #3165. For
a smooth projective family over a hall, with a global de Rham frame in degree one and period
matrix `P`, there is a flat rational polarization `B` such that `Pᵀ * B * P` is `2πi` times a
matrix of regular functions, provided that continuous fractions of regular functions are regular.

The polarization is chosen at a marking `u` so that its de Rham graph is defined over the residue
field of `u` and relations between regular functions propagate from `u` to all markings
(`ProjectiveGraph.exists_generic_graph`). By purity the polarizing subspace is the graph of a
rational matrix `B` (`ProjectiveGraph.eq_matGraph`), and in de Rham coordinates it is the graph of
`(2πi)⁻¹ • Pᵀ * B * P` (`ProjectiveGraph.prism_matGraph`). Clearing denominators at `u` writes each
entry of the latter as a fraction (`ProjectiveGraph.exists_fraction`).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Regular

open AlgebraicGeometry Matrix Module
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.NumberTheory.Transcendence.MumfordTate.Spec

namespace ProjectiveGraph

open Groups IteratedPeriods PeriodRelations.Adelic.Polarization GradedPolarizationLaws

section Matrices

variable {n : Type} [DecidableEq n] [Fintype n]

/-- A polarizing subspace of a pure structure is the graph of any matrix that sections it. -/
theorem eq_matGraph {w : ℤ} {V U : Submodule ℂ (n → ℂ)} {T : HT → GL n ℂ}
    {L : Lag n} {B : Matrix n n ℂ}
    (hL : Paint w V U T L) (hU : U = ⊤) (hB : Shows L B) : L = matGraph B := by
  subst hU
  ext z
  obtain ⟨x, y, rfl⟩ := peel z
  rw [elim_mem_matGraph]
  constructor
  · intro h
    refine dotProduct_eq _ _ fun v => ?_
    rw [dotProduct_comm, dotProduct_comm y]
    exact hL.value hB Submodule.mem_top h
  · rintro rfl
    exact hL.show_mem hB Submodule.mem_top

/-- The polarization matrix in de Rham coordinates, divided by the Tate period. -/
def form (B : Matrix n n ℂ) (P : GL n ℂ) : Matrix n n ℂ :=
  tatePeriod⁻¹ • (P.valᵀ * B * P.val)

/-- The Tate period times the normalized de Rham form is the congruence transform of `B`. -/
theorem tatePeriod_smul_form (B : Matrix n n ℂ) (P : GL n ℂ) :
    tatePeriod • form B P = P.valᵀ * B * P.val := by
  rw [form, smul_smul, mul_inv_cancel₀ (show tatePeriod ≠ 0 from tatePeriodUnit.ne_zero), one_smul]

/-- Passing to de Rham coordinates sends the graph of `B` to the graph of its normalized de Rham
form. -/
theorem prism_matGraph (A : Sky n) (B : Matrix n n ℂ) :
    prism 1 A (matGraph B) = matGraph (form B A.P⁻¹) := by
  have h : (lamp 1).val = tatePeriod⁻¹ := by
    rw [lamp, _root_.zpow_neg, zpow_one, Units.val_inv_eq_inv_val]
    rfl
  rw [prism, dup, glSub_matGraph, gl_smul_val, glDual_val, h, form, Matrix.smul_mul,
    Matrix.smul_mul]

/-- Congruence by an invertible matrix can be cancelled. -/
theorem congruence_cancel {B C : Matrix n n ℂ} (P : GL n ℂ)
    (h : P.valᵀ * B * P.val = P.valᵀ * C * P.val) : B = C := by
  have h1 := P.isUnit.mul_right_cancel h
  exact ((Matrix.isUnit_transpose _).mpr P.isUnit).mul_left_cancel h1

end Matrices

variable {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]

/-- If the graph of the normalized de Rham form is defined over the residue field at `u` and
membership of vectors of regular functions propagates from `u`, then every entry of the form is a
fraction of regular functions. -/
theorem exists_fraction (F : H.Mark → Matrix n n ℂ) (u : H.Mark)
    (hF : DefinedOver (residue u) (SetLike.coe (matGraph (F u))))
    (hp : ∀ b : n ⊕ n → H.A, H.eval u ∘ b ∈ matGraph (F u) →
      ∀ v, H.eval v ∘ b ∈ matGraph (F v)) (i j : n) :
    ∃ a b : H.A, b ≠ 0 ∧ ∀ s, H.eval s a = F s i j * H.eval s b := by
  have hr : IsRationalPoint (residue u) (Sum.elim (Pi.single j 1) (F u *ᵥ Pi.single j 1)) := by
    have hq := definedOver_matGraph_iff.mp hF
    rw [isRationalPoint_pi_iff]
    rintro (k | k)
    · rw [Sum.elim_inl, isRationalPoint_iff_mem, Pi.single_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · rw [Sum.elim_inr, mulVec_single_one]
      exact isRationalPoint_matrix_iff.mp hq k j
  obtain ⟨d, hd, b, hb⟩ := exists_clear_denominators hr
  have hbl : H.eval u (b (.inl j)) = d := by
    simpa using congrFun hb (.inl j)
  have hbr (k : n) : H.eval u (b (.inr k)) = d * F u k j := by
    simpa using congrFun hb (.inr k)
  refine ⟨b (.inr i), b (.inl j), fun h0 => hd (by rw [← hbl, h0, map_zero]), fun s => ?_⟩
  have key (v : H.Mark) : H.eval v ∘ Sum.elim (Pi.single j (b (.inl j))) (b ∘ Sum.inr) ∈
      matGraph (F v) ↔ ∀ k, F v k j * H.eval v (b (.inl j)) = H.eval v (b (.inr k)) := by
    have hs : (H.eval v ∘ Sum.elim (Pi.single j (b (.inl j))) (b ∘ Sum.inr)) ∘ Sum.inl =
        Pi.single j (H.eval v (b (.inl j))) := by
      funext k
      simp only [Function.comp_apply, Sum.elim_inl, Pi.single_apply]
      split_ifs <;> simp
    rw [mem_matGraph, hs, funext_iff]
    simp [mulVec_single]
  exact ((key s).mp (hp _ ((key u).mpr fun k => by rw [hbl, hbr, mul_comm]) s) i).symm

/-- A rational matrix that polarizes every fiber and whose de Rham form is algebraic is a flat
graded polarization. -/
theorem gradedPolarization (P : Panel p H n) {w : ℤ} {B : Matrix n n ℂ} {J : Matrix n n H.A}
    (hr : IsRationalPoint ℚ B)
    (hB : ∀ s, Form w ((P.fiber s).W (w - 1)) ((P.fiber s).W w) (P.fiber s).action B)
    (hJ : ∀ s, (P.P s).valᵀ * B * (P.P s).val = tatePeriod • J.map (H.eval s)) :
    P.toHodgeSystem.GradedPolarization w B where
  rational := hr
  form := hB
  transition s t e x _ y _ := by
    have hg : (P.P t).val = (P.shift s t e).val.map (algebraMap ℚ ℂ) * (P.P s).val :=
      congrArg Units.val (P.P_eq s t e)
    have he : H.eval s = H.eval t := congrArg Sol.toRingHom e
    have h := (hJ t).trans ((congrArg (fun f : H.A →+* ℂ => tatePeriod • J.map f) he).symm.trans
      (hJ s).symm)
    have hc : ((P.shift s t e).val.map (algebraMap ℚ ℂ))ᵀ * B *
        (P.shift s t e).val.map (algebraMap ℚ ℂ) = B := by
      apply congruence_cancel (P.P s)
      rw [← h, hg, transpose_mul]
      simp only [Matrix.mul_assoc]
    dsimp only
    conv_rhs => rw [← hc, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose]

end ProjectiveGraph

/-- A weight-one polarization in the given Betti and de Rham frames,
with a single algebraic form over the original base. -/
theorem projective_graph {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    (X : SchFT H.A) [Smooth X.π] [IsProjective X.π]
    (m : Marking H n (Cell.single X) 1)
    (d : Basis n H.A ((Cell.single X).HN 1))
    (P : Panel 2 H n) (hp : m.DefinesPeriodFrame d P)
    (regular : ∀ f : H.Mark → ℂ, Continuous f →
      ∀ a b : H.A, b ≠ 0 → (∀ s, H.eval s a = f s * H.eval s b) →
      ∃ u : H.A, ∀ s, H.eval s u = f s) :
    ∃ (B : Matrix n n ℂ) (J : Matrix n n H.A),
      P.toHodgeSystem.Glow 1 B ∧
      ∀ s, (P.P s).valᵀ * B * (P.P s).val = tatePeriod • J.map (H.eval s) := by
  have := @GriffithsVariation.holds
  have hsrc : Source (Cell.single X) := .single (.compact X)
  have hs : P.Sound := GriffithsVariation.sound hsrc.compatible hp
  have hh : P.Horizontal := GriffithsVariation.horizontal hsrc.compatible hp.toDefinesRail
  have hW := ProjectiveGraph.weight_eq_bot_and_top m hp.toDefinesRail
  obtain ⟨u, L, hL, hd, hm⟩ :=
    ProjectiveGraph.exists_generic_graph P hs hh ⟨_, _, m, d, hsrc, hp⟩ 1
  obtain ⟨B₀, hB₀⟩ :=
    PeriodRelations.Adelic.Polarization.exists_shows (hL H.zero).defined
  set B := B₀.map (algebraMap ℚ ℂ) with hB
  obtain rfl := ProjectiveGraph.eq_matGraph (hL H.zero) (hW H.zero).2 hB₀
  let F (s : H.Mark) : Matrix n n ℂ := ProjectiveGraph.form B (P.P s)
  have hF (s : H.Mark) : PeriodRelations.Adelic.Polarization.prism 1
      (GradedPolarizationLaws.arch P s ⊤) (Groups.matGraph B) = Groups.matGraph (F s) := by
    rw [ProjectiveGraph.prism_matGraph]
    simp only [GradedPolarizationLaws.arch, inv_inv, F]
  simp only [hF] at hd hm
  have hc (i j : n) : Continuous fun s => F s i j := by
    have hP : Continuous fun s => (P.P s).val := Units.continuous_val.comp hs.cont
    have hQ : Continuous fun s => (P.P s).valᵀ * B * (P.P s).val :=
      (hP.matrix_transpose.matrix_mul continuous_const).matrix_mul hP
    exact (hQ.matrix_elem i j).const_smul tatePeriod⁻¹
  have hJ (i j : n) : ∃ a : H.A, ∀ s, H.eval s a = F s i j := by
    obtain ⟨a, b, hb, he⟩ := ProjectiveGraph.exists_fraction F u hd hm i j
    exact regular _ (hc i j) a b hb he
  choose J hJ using hJ
  have hcmp (s : H.Mark) :
      (P.P s).valᵀ * B * (P.P s).val = tatePeriod • (Matrix.of J).map (H.eval s) := by
    rw [← ProjectiveGraph.tatePeriod_smul_form]
    congr 1
    ext i j
    exact (hJ i j s).symm
  refine ⟨B, Matrix.of J, ?_, hcmp⟩
  exact GradedPolarizationLaws.glow (ProjectiveGraph.gradedPolarization P
    (Groups.isRationalPoint_matrix_iff_range.mpr ⟨B₀, rfl⟩) (fun s => (hL s).form hB₀) hcmp) hW

end SectionConjecture.LogBound.PlaneAnchor.Regular
