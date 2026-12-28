import SectionConjecture.LogBound.PeriodFlags.ConstantPanelQuotient
import SectionConjecture.LogBound.PeriodFlags.ProductRelations
import SectionConjecture.LogBound.PeriodFlags.TensorInterchange

/-!
# Signed monomial powers for an arbitrary choice of Betti origin

The interchange of the final factors generates precisely the relations
of multiplication. Its matrices are identical in the two frames, so the
quotient can be taken in the prescribed monomial coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence MatrixApprox
open PeriodBounds MarkedSystems FormalFlags Matrix
open scoped Kronecker

variable {H : Hall} {h m : ℕ} {A : Panel 2 H (Unit ⊕ Fin h)}

set_option maxHeartbeats 400000 in
private theorem PolynomialPower.next {P : Panel 2 H (Request h m)}
    (a : PolynomialPower A m P) : ∃ Q, PolynomialPower A (m+1) Q := by
  cases a with
  | zero =>
    let X := (Panel.powers 2 H (Request h 0) 0).tensor A
    obtain ⟨Q, q, hb, hd, epi⟩ := constant_panel_quotient
      (0 : X.Map X) (by simp) (productMatrix h 0) ((productMatrix_relations h).1 0) (by
        rw [(productMatrix_relations h).2.1, Panel.Map.zero_β, Matrix.mulVecLin_zero,
          LinearMap.range_zero])
    exact ⟨Q, .succ .zero q epi hb hd⟩
  | @succ n X P prev f epi hb hd =>
    obtain ⟨σ, hσ, dσ⟩ := tensor_interchange X A
    let g := (f.tensor (Panel.Map.id A)).comp (Panel.Map.id ((X.tensor A).tensor A) + -σ)
    have same : g.dR = g.β.map (algebraMap ℚ H.A) := by
      simp only [g, Panel.Map.comp_dR, Panel.Map.tensor_dR, Panel.Map.id_dR,
        Panel.Map.add_dR, Panel.Map.neg_dR, Panel.Map.comp_β, Panel.Map.tensor_β,
        Panel.Map.id_β, Panel.Map.add_β, Panel.Map.neg_β, hb, hd, hσ, dσ, Matrix.map_mul,
        map_kron, map_plus, map_minus, Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _),
        basisMap_map]
    have rel : (productMatrix h (n+1)).mulVecLin.ker = g.β.mulVecLin.range := by
      simp only [g, Panel.Map.comp_β, Panel.Map.tensor_β, Panel.Map.id_β,
        Panel.Map.add_β, Panel.Map.neg_β, hb, hσ, ← sub_eq_add_neg]
      exact (productMatrix_relations h).2.2 n
    obtain ⟨Q, q, hq, dq, eq⟩ := constant_panel_quotient g same (productMatrix h (n+1))
      ((productMatrix_relations h).1 (n+1)) rel
    exact ⟨Q, .succ (.succ prev f epi hb hd) q eq hq dq⟩

/-- The construction uses only maps of panels and their exact quotients. -/
theorem signed_powers (A : Panel 2 H (Unit ⊕ Fin h)) (d : ℕ) :
    ∃ P, PolynomialPower A d P := by
  induction d with
  | zero => exact ⟨_, .zero⟩
  | succ d ih =>
    obtain ⟨P, hP⟩ := ih
    exact hP.next

theorem symmetric_assembly (A : Panel 2 H (Unit ⊕ Fin h)) : SymmetricAssembly A :=
  fun _ => signed_powers A

end SectionConjecture.LogBound.PeriodFlags
