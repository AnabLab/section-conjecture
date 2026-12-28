import SectionConjecture.LogBound.AbelianPanel.Frame
import Mathlib.LinearAlgebra.Transvection.Basic
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GeneratorsProofs
import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Calibration

/-!
# A rational translation of the relative Betti basis

Add a rational multiple of the boundary to each absolute lift, keeping
the boundary vector and every de Rham class. The identity of the cone
then induces the comparison from the new panel to the original one.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel

variable {ι : Type} [DecidableEq ι]

/-- The new Betti vectors in the old basis. -/
def bettiTranslation (r : ι → ℚ) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℚ :=
  Matrix.fromBlocks 1 (Matrix.of fun _ j => r j) 0 1

variable [Fintype ι]

private lemma translated_basis {M : Type} [AddCommGroup M] [Module ℚ M]
    (b : Basis (Unit ⊕ ι) ℚ M) (r : ι → ℚ) :
    ∃ b' : Basis (Unit ⊕ ι) ℚ M, b' (.inl ()) = b (.inl ()) ∧
      (∀ j, b' (.inr j) = b (.inr j) + r j • b (.inl ())) ∧
      Expresses (bettiTranslation r) b' b := by
  let q : Dual ℚ M := b.constr ℚ (Sum.elim (fun _ => 0) r)
  have vanish : q (b (.inl ())) = 0 := by simp [q]
  let b' := b.map (LinearEquiv.transvection vanish)
  have first : b' (.inl ()) = b (.inl ()) := by
    simp only [b', Basis.map_apply, LinearEquiv.transvection.apply, vanish, zero_smul, add_zero]
  have rest (j) : b' (.inr j) = b (.inr j) + r j • b (.inl ()) := by
    simp only [b', Basis.map_apply, LinearEquiv.transvection.apply, q, Basis.constr_basis,
      Sum.elim_inr]
  refine ⟨b', first, rest, ⟨?_⟩⟩
  rintro (⟨⟩ | j)
  · simp [bettiTranslation, Fintype.sum_sum_type, first]
  · rw [rest]
    simp [bettiTranslation, Fintype.sum_sum_type, Matrix.one_apply, ite_smul, add_comm]

variable {H : Hall} {G : AGp (Sp H.E)} {Y : G.pt (Sp.pt (algebraMap H.E H.A))}
    {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)}
    {d : Basis ι H.E ((single G.alg).HN 1)}

set_option maxHeartbeats 400000 in
/-- The same identity morphism compares periods, Hodge flags and
arithmetic transports at all marks. In particular its period equation
subtracts the rational row times the absolute period matrix. -/
theorem Framed.shifted (F : Framed Y a d) (h : G.AbVar) (r : ι → ℚ) :
    ∃ (F' : Framed Y a d) (u : F'.P.Map F.P),
      F'.c = F.c ∧ u.dR = 1 ∧ u.β = bettiTranslation r := by
  have := MarkedGeneratorLaws.holds
  obtain ⟨b, first, rest, expr⟩ := translated_basis (F.m.b H.zero) r
  have hz : restrictB (sectionOf G 0) (sectionOf G Y) (H.seat (H.loc H.zero))
      (F.m.b H.zero (.inl ())) = 0 := by
    rw [F.firstB]
    exact (exact_δS_pullS _ _ _ (show (0 : ℤ) + 1 = 1 from rfl)).apply_apply_eq_zero _
  obtain ⟨m, P, hm, hf, hs⟩ :=
    exists_panel 2 (H := H) (X := relative Y) (n := Unit ⊕ ι) (compatible_eCell G h Y) 1 b F.c
  let F' : Framed Y a d :=
    ⟨m, F.c, P, hf, hs, by rw [hm, first, F.firstB],
      fun i => by rw [hm, rest, map_add, map_smul, F.restB, hz, smul_zero, add_zero],
      F.firstN, F.restN⟩
  obtain ⟨u, hd, hβ⟩ := MarkedGeneratorLaws.panel_map
    (H := H) (i := 1) (X := relative Y) (Y := relative Y)
    (m := m) (k := F.m) (d := F.c) (d' := F.c) (R := P) (S := F.P)
    (compatible_eCell G h Y) (compatible_eCell G h Y) hf F.frame (𝟙 _)
  refine ⟨F', u, rfl, hd.unique ?_ F.c.linearIndependent,
    (hβ H.zero).unique ?_ (F.m.b H.zero).linearIndependent⟩
  · refine (Expresses.one _).congr_left ?_
    intro j
    exact (PeriodRelations.Marked.pullN_id (F.c j)).symm
  · refine expr.congr_left ?_
    intro j
    rw [Function.comp_apply, hm]
    exact (LinearMap.congr_fun (Cell.pullS_id (SFT.anFunctor (H.seat (H.loc H.zero))) ℚ 1)
      (b j)).symm

end SectionConjecture.LogBound.AbelianPanel
