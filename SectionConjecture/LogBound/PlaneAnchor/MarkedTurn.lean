import SectionConjecture.LogBound.PlaneAnchor.MarkedPlane

/-!
# A turn of a marked plane before the basis test

Duality reads the coordinates of each lifted period in the complexified Betti
basis. Changing the marking acts on those coordinates from the left, even
when the lifted classes are linearly dependent.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo

variable {H : Hall} {n : Type} [DecidableEq n] [Fintype n]

section Readings

variable {X U : Cell (SchFT H.A)} {j : U ⟶ X} {m : Marking H n X 1} {a : n → U.HN 1}

/-- Coordinates of the lifted classes, with no independence assumption on them. -/
theorem Readings.expresses [Comparison] (r : Readings j m a) (s : H.Mark) :
    Expresses (r.matrix j m a s) (X.periodN (H.eval s) 1 ∘ r.lift)
      (X.castB (Sp.pt (H.eval s)) 1 ℚ ℂ ∘ m.b s) := by
  obtain ⟨b, hb⟩ := cast_basis (m.b s)
  let v := X.periodN (H.eval s) 1 ∘ r.lift
  have h : Expresses (b.toMatrix v) v (X.castB (Sp.pt (H.eval s)) 1 ℚ ℂ ∘ m.b s) :=
    (Expresses.basis b v).congr_right (congrFun hb)
  suffices r.matrix j m a s = b.toMatrix v by rw [this]; exact h
  ext i k
  rw [← r.period_before_basis s i k (r.lift k) (r.restrict k)]
  change r.cycles.atCycle s i (Cell.pullB (Sp.pt (H.eval s)) ℂ 1 j (v k)) = _
  rw [h.eq k]
  simp only [map_sum, map_smul]
  rw [Finset.sum_eq_single i]
  · exact (congrArg (b.toMatrix v i k • ·) (r.cycles.dual s i i)).trans (by simp)
  · intro l _ hli
    exact (congrArg (b.toMatrix v l k • ·) (r.cycles.dual s i l)).trans (by simp [hli])
  · simp

private def periodCoordinates (X : Cell (SchFT H.A)) (σ : H.A →+* ℂ)
    (b : Basis n ℚ (X.HB (Sp.pt σ) ℚ 1)) (d : n → X.HN 1) (P : Matrix n n ℂ) : Prop :=
  Expresses P (X.periodN σ 1 ∘ d) (X.castB (Sp.pt σ) 1 ℚ ℂ ∘ b)

omit [DecidableEq n] in
private theorem change_coordinates [Cell.HBFinite] {x y : H.Pt} (e : x = y)
    (b : Basis n ℚ (X.HB (H.seat x) ℚ 1)) (c : Basis n ℚ (X.HB (H.seat y) ℚ 1))
    (d : n → X.HN 1) {P Q : Matrix n n ℂ} {M : Matrix n n ℚ}
    (hP : periodCoordinates X x.toRingHom b d P)
    (hQ : periodCoordinates X y.toRingHom c d Q)
    (hM : Expresses M (Marking.remark e ∘ b) c) :
    Q = M.map (algebraMap ℚ ℂ) * P := by
  subst y
  unfold periodCoordinates at hP hQ
  exact hQ.unique (hP.trans (hM.mapₛₗ (X.coeffS _ 1 (algebraMap ℚ ℂ))))
    (cast_basis c).linearIndependent

/-- The shift law for arbitrary marked readings before the determinant test. -/
theorem Readings.matrix_turn [Comparison] (r : Readings j m a) {s t : H.Mark}
    (e : H.loc s = H.loc t) {M : Matrix n n ℚ}
    (shift : ∀ i, Marking.remark e (m.b s i) = ∑ l, M l i • m.b t l) :
    r.matrix j m a t = M.map (algebraMap ℚ ℂ) * r.matrix j m a s :=
  let coords (u : H.Mark) : periodCoordinates X (H.eval u) (m.b u) r.lift (r.matrix j m a u) :=
    r.expresses u
  change_coordinates (X := X) (M := M) (P := r.matrix j m a s) (Q := r.matrix j m a t)
    e (m.b s) (m.b t) r.lift (coords s) (coords t) ⟨shift⟩

end Readings

/-- The actual marked plane integrals transform by the rational Betti shift. -/
theorem MarkedPlane.matrix_turn [Comparison] (P : MarkedPlane H n) {s t : H.Mark}
    (e : H.loc s = H.loc t) {M : Matrix n n ℚ}
    (shift : ∀ i, Marking.remark e (P.m.b s i) = ∑ l, M l i • P.m.b t l) :
    P.matrix t = M.map (algebraMap ℚ ℂ) * P.matrix s :=
  P.readings.matrix_turn (s := s) (t := t) (M := M) e shift

end SectionConjecture.LogBound.PlaneTest
