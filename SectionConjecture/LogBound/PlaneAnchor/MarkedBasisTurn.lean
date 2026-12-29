import SectionConjecture.LogBound.PlaneAnchor.MarkedTurn
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Functoriality

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo

/-- Rewriting along an equality of points preserves an expression. -/
private theorem remark_expresses {H : Hall} {n : Type} [Fintype n] {X : Cell (SchFT H.A)}
    {x y : H.Pt} (e : x = y) {T : Matrix n n ℚ} {a b : n → X.HB (H.seat x) ℚ 1}
    (h : Expresses T a b) :
    Expresses T (Marking.remark e ∘ a) (Marking.remark e ∘ b) := by
  subst e
  exact h

/-- The change of basis between two markings at one mark holds at every mark. -/
private theorem marking_change [BettiMarkingLaws] {H : Hall} {n : Type} [Fintype n]
    [DecidableEq n] {X : Cell (SchFT H.A)} (hX : IteratedPeriods.Etale.BettiStiff X)
    (m w : Marking H n X 1) :
    ∃ T : GL n ℚ, ∀ s, Expresses T.val (m.b s) (w.b s) := by
  let s₀ := H.zero
  let T : GL n ℚ := ⟨(w.b s₀).toMatrix (m.b s₀), (m.b s₀).toMatrix (w.b s₀),
    (w.b s₀).toMatrix_mul_toMatrix_flip (m.b s₀), (m.b s₀).toMatrix_mul_toMatrix_flip (w.b s₀)⟩
  refine ⟨T, fun s ↦ ?_⟩
  let q : Path.Homotopic.Quotient s₀ s := .mk (PathConnectedSpace.somePath _ _)
  have h₀ : Expresses T.val (m.b s₀) (w.b s₀) := Expresses.basis (w.b s₀) (m.b s₀)
  exact (h₀.map (hX.tr ℚ 1 (q.map (H.seat.comp H.loc))).toLinearMap).congr
    (BettiMarkingLaws.move hX m q) (BettiMarkingLaws.move hX w q)

/-- Abstract form: one matrix reads the second marking and conjugates the turn. -/
private theorem basis_turn [BettiMarkingLaws] {H : Hall} {n : Type} [Fintype n]
    [DecidableEq n] {X : Cell (SchFT H.A)} (hX : IteratedPeriods.Etale.BettiStiff X)
    (m w : Marking H n X 1) (mat : H.Mark → Matrix n n ℂ)
    (turn : ∀ {s t : H.Mark} (e : H.loc s = H.loc t) {M : Matrix n n ℚ},
      (∀ i, Marking.remark e (m.b s i) = ∑ l, M l i • m.b t l) →
        mat t = M.map (algebraMap ℚ ℂ) * mat s) :
    ∃ T : GL n ℚ, (∀ s, Expresses T.val (m.b s) (w.b s)) ∧
      (∀ s (f : X.HB (H.seat (H.loc s)) ℚ 1 →ₗ[ℚ] ℚ) (i : n),
        (∀ j, f (w.b s j) = if j = i then 1 else 0) →
          ∀ k, f (m.b s k) = T.val i k) ∧
      ∀ {s t : H.Mark} (e : H.loc s = H.loc t) (R : Matrix n n ℚ),
        (∀ i, Marking.remark e (w.b s i) = ∑ j, R j i • w.b t j) →
          T.val.map (algebraMap ℚ ℂ) * mat t =
            R.map (algebraMap ℚ ℂ) * (T.val.map (algebraMap ℚ ℂ) * mat s) := by
  obtain ⟨T, hT⟩ := marking_change hX m w
  refine ⟨T, hT, ?_, ?_⟩
  · intro s f i hf k
    rw [(hT s).eq k, map_sum]
    simp_rw [map_smul, hf, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp
  · intro s t e R hR
    let M := (m.b t).toMatrix (Marking.remark e ∘ m.b s)
    have hM : Expresses M (Marking.remark e ∘ m.b s) (m.b t) := Expresses.basis _ _
    have h₁ : Expresses (T.val * M) (Marking.remark e ∘ m.b s) (w.b t) := hM.trans (hT t)
    have h₂ : Expresses (R * T.val) (Marking.remark e ∘ m.b s) (w.b t) :=
      (remark_expresses e (hT s)).trans ⟨hR⟩
    have hTM : T.val * M = R * T.val := h₁.unique h₂ (w.b t).linearIndependent
    rw [turn e hM.eq, ← Matrix.mul_assoc, ← Matrix.map_mul, hTM, Matrix.map_mul,
      Matrix.mul_assoc]

/-- In C2.5 and C2.16 of #2721 (trperiod, Lemma `lem:gen`), use one matrix to
read the adapted loops and to identify the positive turn of the measured
periods. The second marking need not be integral. -/
theorem marked_basis_turn [BettiMarkingLaws] [Comparison]
    {H : Hall} {n : Type} [Fintype n] [DecidableEq n] (P : MarkedPlane H n)
    (w : Marking H n (Cell.single P.X) 1) :
    ∃ T : GL n ℚ, (∀ s, Expresses T.val (P.m.b s) (w.b s)) ∧
      (∀ s (f : (Cell.single P.X).HB (H.seat (H.loc s)) ℚ 1 →ₗ[ℚ] ℚ) (i : n),
        (∀ j, f (w.b s j) = if j = i then 1 else 0) →
          ∀ k, f (P.m.b s k) = T.val i k) ∧
      ∀ {s t : H.Mark} (e : H.loc s = H.loc t) (R : Matrix n n ℚ),
        (∀ i, Marking.remark e (w.b s i) = ∑ j, R j i • w.b t j) →
          T.val.map (algebraMap ℚ ℂ) * P.matrix t =
            R.map (algebraMap ℚ ℂ) * (T.val.map (algebraMap ℚ ℂ) * P.matrix s) :=
  basis_turn (BettiMarkingLaws.solid P.compat) P.m w P.matrix
    (fun e _ h ↦ P.matrix_turn e h)

end SectionConjecture.LogBound.PlaneTest
