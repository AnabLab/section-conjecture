import SectionConjecture.LogBound.PeriodFlags.ProductRelations
import OAI.AlgebraicGeometry.ZilberPink.Period.TransitionBound
import OAI.NumberTheory.Transcendence.Groups.Group.Localization

/-!
# Integral transport on the prescribed jet columns

For #2720, trperiod 1059–1073, 1139–1157 and trmark 7–31. Each
monomial has a signed coordinate lift through the last multiplication.
The arithmetic square computes its transport in the target basis.
Applying the same argument to the reverse route handles the inverse.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Matrix

variable {G H : Hall}

/-- Every target coordinate is the image, up to sign, of a coordinate
of an integral source. The source and the map can depend on the coordinate. -/
private theorem integral_of_columns {I J : Type}
    [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J] {Q : Panel 2 H J}
    (covers : ∀ j : J, ∃ (P : Panel 2 H I) (f : P.Map Q)
      (M : Matrix J I ℤ_[2]) (a : I) (ε : ℤ_[2]),
      P.toArithmeticSystem.Integral ∧
      M.map (algebraMap ℤ_[2] ℚ_[2]) = f.β.map (algebraMap ℚ ℚ_[2]) ∧
      ε * ε = 1 ∧ ∀ k, M k a = if k = j then ε else 0) :
    Q.toArithmeticSystem.Integral := by
  let ι := algebraMap ℤ_[2] ℚ_[2]
  have entry (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) (i j : J) :
      (Q.tr s t r).val i j ∈ Set.range ι := by
    obtain ⟨P, f, M, a, ε, hP, hM, hε, hc⟩ := covers j
    obtain ⟨g, hg⟩ := hP s t r
    have sq := f.ar s t r
    rw [← hM, ← hg] at sq
    change (Q.tr s t r).val * M.map ι = M.map ι * g.val.map ι at sq
    rw [← Matrix.map_mul] at sq
    have col : ((Q.tr s t r).val * M.map ι) i a = (Q.tr s t r).val i j * ι ε := by
      rw [Matrix.mul_apply]
      simp [hc, apply_ite ι, mul_ite]
    refine ⟨(M * g.val) i a * ε, ?_⟩
    calc
      _ = ((M * g.val).map ι) i a * ι ε := _root_.map_mul ι _ _
      _ = _ := by rw [← sq, col, mul_assoc, ← _root_.map_mul, hε, map_one, mul_one]
  intro s t r
  apply exists_GL_map _ Subtype.val_injective
  rintro ⟨(_|_), i, j⟩
  · exact entry s t r i j
  · have e := entry t s r.symm i j
    rw [ArithmeticSystem.tr_symm] at e
    exact e

/-- All torus coordinates are supplied in the specified basis. The path
column can be read from any coordinate. Surjectivity rules out an empty
family of Kummer panels. -/
theorem CommonBoundary.integral {H : Hall} {h : ℕ} {B : Panel 2 H (Unit ⊕ Fin h)}
    {y : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (z j v) = H.eval v (y j)}
    (b : CommonBoundary hz B) : B.toArithmeticSystem.Integral := by
  have ne : Nonempty (Fin h) := by
    by_contra he
    let : IsEmpty (Fin h) := not_nonempty_iff.mp he
    obtain ⟨x, hx⟩ := b.onto (fun _ => 1)
    have ht := congrFun hx (Sum.inl ())
    simp [Matrix.mulVec, dotProduct] at ht
  apply integral_of_columns (I := Fin 2) (Q := B)
  intro i
  have col : ∃ (j : Fin h) (p : Fin 2),
      (if p = 0 then Sum.inr j else Sum.inl ()) = i := by
    cases i with
    | inl u => exact ⟨Classical.choice ne, 1, by cases u; simp⟩
    | inr j => exact ⟨j, 0, rfl⟩
  obtain ⟨j, p, hp⟩ := col
  obtain ⟨f, hf, -⟩ := b.arrow j
  let M : Matrix (Unit ⊕ Fin h) (Fin 2) ℤ_[2] :=
    Matrix.of fun k q => if k = (if q = 0 then Sum.inr j else Sum.inl ()) then 1 else 0
  refine ⟨_, f, M, p, 1, KummerPanel.system_integral (hz j), ?_, one_mul _, ?_⟩
  · rw [hf]
    apply Matrix.ext
    intro k q
    simp only [M, torusColumn, Matrix.map_apply, Matrix.of_apply]
    split <;> simp
  · intro k
    simp only [M, Matrix.of_apply, hp]

variable {h m d R : ℕ}

private def productSign : Unit ⊕ Fin h → ℤ_[2]
  | .inl _ => -1
  | .inr _ => 1

/-- The quotient has a signed lift for every monomial, including those
of degree at most `m` that use the boundary factor. -/
private theorem integral_product
    {X : Panel 2 H (Request h m × (Unit ⊕ Fin h))}
    {Q : Panel 2 H (Request h (m + 1))} (f : X.Map Q)
    (hf : f.β = productMatrix h m) (hX : X.toArithmeticSystem.Integral) :
    Q.toArithmeticSystem.Integral := by
  let M : Matrix (Request h (m + 1)) (Request h m × (Unit ⊕ Fin h)) ℤ_[2] :=
    Matrix.of fun ν p => if ν = ProductRelations.step p then productSign p.2 else 0
  refine integral_of_columns (I := Request h m × (Unit ⊕ Fin h)) (Q := Q) ?_
  intro j
  obtain ⟨p, rfl⟩ := ProductRelations.step_surjective h m j
  refine ⟨X, f, M, p, productSign p.2, hX, ?_, ?_, fun _ => rfl⟩
  · rw [hf]
    apply Matrix.ext
    intro ν t
    have e : ν = ProductRelations.step t ↔ ν.exp = (ProductRelations.step t).exp :=
      ⟨fun a => congrArg Request.exp a, fun a => Request.ext (congrFun a)⟩
    simp only [M, Matrix.map_apply, Matrix.of_apply]
    rw [if_congr e rfl rfl]
    rcases t with ⟨μ, u | i⟩
    · cases u
      by_cases he : ν.exp = μ.exp <;> simp [productMatrix, productSign, he]
    · by_cases he : ν.exp = μ.exp + Pi.single i 1 <;> simp [productMatrix, productSign, he]
  · cases p.2 <;> simp [productSign]

variable {A B : Panel 2 H (Unit ⊕ Fin h)}
    {P : Panel 2 H (Request h d)} {Q : Panel 2 H (Request h (R - 1))}

/-- The base panel need only be integral after passing to the chosen desk. -/
theorem PolynomialPower.integral_pull (hp : PolynomialPower A d P) (r : Pass G H)
    (ha : (A.pull r).toArithmeticSystem.Integral) :
    (P.pull r).toArithmeticSystem.Integral := by
  induction hp with
  | zero =>
    have one : (Panel.powers 2 H (Request h 0) 0).toArithmeticSystem.Integral :=
      ArithmeticSystem.powers_integral
    exact one.pull r
  | succ _ f _ betti _ ih =>
    exact integral_product (f.pull r) betti (Tool.tensor.integral ih ha)

/-- The same conclusion in the original marking. -/
theorem PolynomialPower.integral (hp : PolynomialPower A d P)
    (ha : A.toArithmeticSystem.Integral) : P.toArithmeticSystem.Integral := by
  simpa only [Panel.pull_id] using
    hp.integral_pull (Pass.id H) (by simpa only [Panel.pull_id] using ha)

/-- Both blocks are integral in their original monomial coordinates on
any common refinement where the two linear panels are integral. -/
theorem jetSum_integral_pull (r : Pass G H)
    (hp : PolynomialPower A d P) (hq : PolynomialPower B (R - 1) Q)
    (ha : (A.pull r).toArithmeticSystem.Integral) (hb : (B.pull r).toArithmeticSystem.Integral) :
    ((jetSum (R := R) P Q).pull r).toArithmeticSystem.Integral := by
  have one : (Panel.powers 2 H (Request h d) 0).toArithmeticSystem.Integral :=
    ArithmeticSystem.powers_integral
  exact Tool.sum.integral (hp.integral_pull r ha)
    (Tool.tensor.integral (one.pull r) (hq.integral_pull r hb))

/-- The prescribed jet sum before passing to a refinement. -/
theorem jetSum_integral (hp : PolynomialPower A d P) (hq : PolynomialPower B (R - 1) Q)
    (ha : A.toArithmeticSystem.Integral) (hb : B.toArithmeticSystem.Integral) :
    (jetSum (R := R) P Q).toArithmeticSystem.Integral := by
  have one : (Panel.powers 2 H (Request h d) 0).toArithmeticSystem.Integral :=
    ArithmeticSystem.powers_integral
  exact Tool.sum.integral (hp.integral ha) (Tool.tensor.integral one (hq.integral hb))

/-- On the chosen desk the abelian level-four hypothesis and the common
Kummer boundary give the entire target action, with the original order
of the two polynomial blocks and the multiplicity factor. -/
theorem jetSum_integral_of_level_four (r : Pass G H)
    {y : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (z j v) = H.eval v (y j)}
    (ha : Period.LevelFour (A.pull r).toArithmeticSystem) (hb : CommonBoundary hz B)
    (hp : PolynomialPower A d P) (hq : PolynomialPower B (R - 1) Q) :
    ((jetSum (R := R) P Q).pull r).toArithmeticSystem.Integral :=
  jetSum_integral_pull r hp hq ha.integral (hb.integral.pull r)

end SectionConjecture.LogBound.PeriodFlags
