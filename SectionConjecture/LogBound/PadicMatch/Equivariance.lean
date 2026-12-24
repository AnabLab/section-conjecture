import SectionConjecture.LogBound.MovingGates.Route
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.TaylorBasics

/-!
# Moving gates under a change of the markings at the vertices

Two evaluations of a moving gate are compared at the receivers through a bijection of the
markings (`trmark.tex` l.256–267; `trradius.tex` l.377–396): the markings at a vertex form a
torsor, so the markings of the second evaluation are the deck translates `push g p` of those of
the first. This file computes the effect on the gate.

* `step_push`: a step between translated markings is the step between the original markings,
  conjugated by label permutations: the frame entries are translates of each other, so the
  deck translation permutes the rows and columns of `F` and `F′`, and the push fixes the line
  coordinate, so the Taylor variable is unchanged.
* `forward_push`, `backward_push`: along a route with deck elements `g i` at the vertices and
  the conjugated label permutations `ρ (g i) * shear i * (ρ (g i))⁻¹`, the products telescope.
* `gate_push`, `gate_inv_push`: the gate and its inverse change by block-diagonal label
  permutations (`turn`).

The representation `ρ` is assumed multiplicative; the frame laws are not needed (the deck law of
the diagonal recipe holds by definition, `Jet.Diagonal.deck`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PadicMatch

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds MarkedCharts
open scoped Kronecker

section Matrices

variable {L : Type} [Fintype L] [DecidableEq L] {R : Type} [CommRing R] (D : ℕ)

omit [Fintype L] in
/-- `shearMat D P` is the covariant permutation matrix of `P⁻¹` on the labels. -/
theorem shearMat_eq_pmat (P : Equiv.Perm L) :
    (MovingGates.shearMat D P : Matrix (L × Fin D) (L × Fin D) R) =
      Equiv.pmat R P⁻¹ ⊗ₖ (1 : Matrix (Fin D) (Fin D) R) := by
  have h : (MovingGates.shearMat D P : Matrix (L × Fin D) (L × Fin D) R) =
      Equiv.pmat R (Equiv.prodCongr P (Equiv.refl (Fin D))).symm := rfl
  rw [h, Equiv.prodCongr_symm, OAI.Analysis.PermutationMatrix.pmat_prodCongr,
    Equiv.refl_symm, OAI.Analysis.PermutationMatrix.pmat_refl, Equiv.Perm.inv_def]

theorem shearMat_mul (P Q : Equiv.Perm L) :
    (MovingGates.shearMat D P * MovingGates.shearMat D Q :
        Matrix (L × Fin D) (L × Fin D) R) = MovingGates.shearMat D (Q * P) := by
  rw [shearMat_eq_pmat, shearMat_eq_pmat, shearMat_eq_pmat, ← Matrix.mul_kronecker_mul,
    ← OAI.Analysis.PermutationMatrix.pmat_mul_perm, mul_inv_rev, Matrix.one_mul]

omit [Fintype L] in
theorem shearMat_one :
    (MovingGates.shearMat D 1 : Matrix (L × Fin D) (L × Fin D) R) = 1 := by
  rw [shearMat_eq_pmat, inv_one, OAI.Analysis.PermutationMatrix.pmat_one,
    Matrix.one_kronecker_one]

theorem shearMat_inv_mul (P : Equiv.Perm L) :
    (MovingGates.shearMat D P⁻¹ * MovingGates.shearMat D P :
        Matrix (L × Fin D) (L × Fin D) R) = 1 := by
  rw [shearMat_mul, mul_inv_cancel, shearMat_one]

theorem shearMat_mul_inv (P : Equiv.Perm L) :
    (MovingGates.shearMat D P * MovingGates.shearMat D P⁻¹ :
        Matrix (L × Fin D) (L × Fin D) R) = 1 := by
  rw [shearMat_mul, inv_mul_cancel, shearMat_one]

/-- The label permutation `a` on the first half and `b` on the second half of the doubled
modes. -/
def turn (a b : Equiv.Perm L) : Matrix (L × Bool × Fin D) (L × Bool × Fin D) R :=
  CompositeHeights.stack (MovingGates.shearMat D a) 0 0 (MovingGates.shearMat D b)

theorem turn_mul (a b a' b' : Equiv.Perm L) :
    (turn D a b * turn D a' b' : Matrix (L × Bool × Fin D) (L × Bool × Fin D) R) =
      turn D (a' * a) (b' * b) := by
  rw [turn, turn, turn, CompositeHeights.stack_mul, shearMat_mul, shearMat_mul]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

omit [Fintype L] in
theorem turn_one : (turn D 1 1 : Matrix (L × Bool × Fin D) (L × Bool × Fin D) R) = 1 := by
  rw [turn, shearMat_one, CompositeHeights.stack_one]

end Matrices

section Algebra

/-- A product of conjugated terms telescopes (reading from the right). -/
theorem prod_reverse_conj {Mo : Type} [Monoid Mo] :
    ∀ {n : ℕ} (X Y : Fin (n + 1) → Mo) (f : Fin n → Mo), (∀ i, X i * Y i = 1) →
      (∀ i, Y i * X i = 1) →
      (List.ofFn fun i => X i.succ * f i * Y i.castSucc).reverse.prod =
        X (Fin.last n) * (List.ofFn f).reverse.prod * Y 0
  | 0, X, Y, _, hXY, _ => by simp [hXY 0]
  | n + 1, X, Y, f, hXY, hYX => by
    have ih := prod_reverse_conj (fun i => X i.succ) (fun i => Y i.succ) (fun i => f i.succ)
      (fun i => hXY i.succ) (fun i => hYX i.succ)
    rw [List.ofFn_succ, List.ofFn_succ (f := f), List.reverse_cons, List.reverse_cons,
      List.prod_append, List.prod_append, List.prod_singleton, List.prod_singleton]
    change (List.ofFn fun i : Fin n => X i.succ.succ * f i.succ * Y i.castSucc.succ).reverse.prod
      * (X 1 * f 0 * Y 0) = _
    rw [ih, Fin.succ_last, Fin.succ_zero_eq_one]
    simp only [mul_assoc]
    rw [← mul_assoc (Y 1) (X 1), hYX 1, one_mul]

/-- A product of conjugated terms telescopes (reading from the left). -/
theorem prod_conj {Mo : Type} [Monoid Mo] :
    ∀ {n : ℕ} (X Y : Fin (n + 1) → Mo) (f : Fin n → Mo), (∀ i, X i * Y i = 1) →
      (∀ i, Y i * X i = 1) →
      (List.ofFn fun i => X i.castSucc * f i * Y i.succ).prod =
        X 0 * (List.ofFn f).prod * Y (Fin.last n)
  | 0, X, Y, _, hXY, _ => by simp [hXY 0]
  | n + 1, X, Y, f, hXY, hYX => by
    have ih := prod_conj (fun i => X i.succ) (fun i => Y i.succ) (fun i => f i.succ)
      (fun i => hXY i.succ) (fun i => hYX i.succ)
    rw [List.ofFn_succ, List.ofFn_succ (f := f), List.prod_cons, List.prod_cons]
    change (X 0 * f 0 * Y 1) *
      (List.ofFn fun i : Fin n => X i.castSucc.succ * f i.succ * Y i.succ.succ).prod = _
    rw [ih, Fin.succ_last, Fin.succ_zero_eq_one]
    simp only [mul_assoc]
    rw [← mul_assoc (Y 1) (X 1), hYX 1, one_mul]

/-- Conjugating a unit conjugates its inverse. -/
theorem units_inv_conj {Mo : Type} [Monoid Mo] {u v : Moˣ} {T T' W W' : Mo}
    (hT : T * T' = 1) (hW : W * W' = 1) (h : v.val = T * u.val * W) :
    (v⁻¹).val = W' * (u⁻¹).val * T' := by
  apply Units.inv_eq_of_mul_eq_one_right
  rw [h]
  simp only [mul_assoc]
  rw [← mul_assoc W W', hW, one_mul, Units.mul_inv_cancel_left, hT]

variable {R : Type} [CommRing R]

/-- The doubled operator of `P A Q` and `Q′ B P′`, for invertible `P`, `Q` with inverses
`P′`, `Q′`, is a block-diagonal conjugate of the doubled operator of `A` and `B`. -/
theorem double_conj {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (A B P P' Q Q' : Matrix (X × Y) (X × Y) R) (hP : P * P' = 1) (hP' : P' * P = 1)
    (hQ : Q * Q' = 1) (hQ' : Q' * Q = 1) :
    (CompositeHeights.double (P * A * Q) (Q' * B * P')).val =
      CompositeHeights.stack P 0 0 Q' * (CompositeHeights.double A B).val *
        CompositeHeights.stack Q 0 0 P' := by
  have hP2 (Z : Matrix (X × Y) (X × Y) R) : P' * (P * Z) = Z := by
    rw [← Matrix.mul_assoc, hP', Matrix.one_mul]
  have hQ2 (Z : Matrix (X × Y) (X × Y) R) : Q * (Q' * Z) = Z := by
    rw [← Matrix.mul_assoc, hQ, Matrix.one_mul]
  rw [CompositeHeights.double_eq, CompositeHeights.double_eq, CompositeHeights.stack_mul,
    CompositeHeights.stack_mul]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1 <;>
    simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_assoc, hP2, hQ2, hP, hQ',
      Matrix.mul_one]

end Algebra

section Deck

variable {A G : Type} [CommRing A] [Group G] [Fintype G] [Algebra ℚ A] {T : Torsor A G}
  (d : Jet.Diagonal T)

/-- The augmentation correction of the diagonal recipe is compatible with translation. -/
theorem extend_act (f : d.I → G → T) (g : G) (h : ∀ i k, T.act g (f i k) = f i (g * k))
    (j : Option d.I) (k : G) :
    T.act g (Jet.Diagonal.extend d f j k) = Jet.Diagonal.extend d f j (g * k) := by
  cases j with
  | none => simp [Jet.Diagonal.extend, Jet.Diagonal.inv]
  | some i =>
    have hs : ∑ k, f i (g * k) = ∑ k, f i k := Equiv.sum_comp (Equiv.mulLeft g) (f i)
    simp [Jet.Diagonal.extend, Jet.Diagonal.inv, h, hs]

/-- The deck law of the diagonal recipe: the frame entries are translates of each other. This
needs only that the action is multiplicative, not the frame laws. -/
theorem diagonal_deck (g : G) : Jet.Parts.Deck (Jet.Diagonal.parts d) g id (T.act g⁻¹) := by
  constructor
  · exact extend_act d (Jet.Diagonal.X d) g⁻¹ (by simp [Jet.Diagonal.X])
  · intro j h
    change _ = Jet.Diagonal.extend d (Jet.Diagonal.Y d) j (h * g)⁻¹
    rw [mul_inv_rev]
    exact extend_act d (Jet.Diagonal.Y d) g⁻¹ (by simp [Jet.Diagonal.Y, Jet.Diagonal.inv]) _ _

end Deck

section Ring

variable {S : Bottom} {M : MarkedChart S} {L : Type} [Fintype L] [DecidableEq L]
  {R : Type} [CommRing R] (C : qbar →+* R) (ρ : M.G → Equiv.Perm L) (D m : ℕ)

/-- Left multiplication of the frame row by a label permutation, and right multiplication of the
frame column, pass through the raw Cauchy step as Kronecker products with the identity on the
modes. -/
theorem lift_gate_pmat {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (d k : ℕ) (δ : R) (A : Matrix V U (PowerSeries R)) (B : Matrix U V (PowerSeries R))
    (e f : Equiv.Perm U) :
    Lift.gate d k δ (A * Equiv.pmat (PowerSeries R) f) (Equiv.pmat (PowerSeries R) e * B) =
      (Equiv.pmat R e ⊗ₖ (1 : Matrix (Fin d) (Fin d) R)) * Lift.gate d k δ A B *
        (Equiv.pmat R f ⊗ₖ (1 : Matrix (Fin d) (Fin d) R)) := by
  have hj (j : ℕ) (P : Equiv.Perm U) :
      jetMat j (Equiv.pmat (PowerSeries R) P) =
        Equiv.pmat R P ⊗ₖ (1 : Matrix (Fin j) (Fin j) R) := by
    rw [← OAI.Analysis.PermutationMatrix.pmat_map P (PowerSeries.C (R := R)), jetMat_C]
  have hc (Z : Matrix (U × Fin k) (U × Fin d) R) :
      ((1 : Matrix U U R) ⊗ₖ translateMat d k (-δ)) *
          ((Equiv.pmat R e ⊗ₖ (1 : Matrix (Fin k) (Fin k) R)) * Z) =
        (Equiv.pmat R e ⊗ₖ (1 : Matrix (Fin d) (Fin d) R)) *
          (((1 : Matrix U U R) ⊗ₖ translateMat d k (-δ)) * Z) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
      Matrix.one_mul]
  simp only [Lift.gate, jetMat_mul, hj, Matrix.mul_assoc]
  rw [hc]

/-- The push fixes the line coordinate. -/
theorem push_coord (g : M.G) (x : M.F.A →+* R) :
    Torsor.push M.F g x (Jet.coord S.C M.F) = x (Jet.coord S.C M.F) := by
  rw [Torsor.push_apply, Jet.coord, AlgEquiv.commutes]

/-- The deck law of the frame kit at a marking and its translate. -/
theorem kit_deck (g : M.G) (x : M.F.A →+* R) (δ : R) :
    Jet.Parts.Deck M.frame.kit g (Jet.cut S.C M.F C x δ)
      (Jet.cut S.C M.F C (Torsor.push M.F g x) δ) := by
  have ev (y : M.F.A →+* PowerSeries R) :
      Jet.price (PowerSeries.C.comp C) y ∘ (fun u => [((1 : qbar), u)]) = y := by
    ext
    simp [Jet.price]
  rw [Jet.Diagonal.kit, Jet.Parts.map_deck_iff, Jet.cut, Jet.cut, ev, ev, Jet.slide_push]
  exact Jet.Parts.Deck.map (diagonal_deck M.frame g) _

variable {ρ} (hρ : ∀ g h, ρ (g * h) = ρ g * ρ h)
include hρ

/-- The frame row at a translated marking: a row permutation. -/
theorem row_push (h : M.G) (x : M.F.A →+* R) (δ : R) :
    Jet.Parts.row M.frame.kit ρ (Jet.cut S.C M.F C (Torsor.push M.F h x) δ) =
      Equiv.pmat (PowerSeries R) (ρ h) * Jet.Parts.row M.frame.kit ρ (Jet.cut S.C M.F C x δ) :=
  Jet.Parts.Deck.row_eq (kit_deck C h x δ) (MonoidHom.mk' ρ hρ)

/-- The frame column at a translated marking: a column permutation. -/
theorem col_push (g : M.G) (x : M.F.A →+* R) (δ : R) :
    Jet.Parts.col M.frame.kit ρ (Jet.cut S.C M.F C (Torsor.push M.F g x) δ) =
      Jet.Parts.col M.frame.kit ρ (Jet.cut S.C M.F C x δ) * Equiv.pmat (PowerSeries R) (ρ g)⁻¹ := by
  have h1 : Jet.Parts.col M.frame.kit ρ (Jet.cut S.C M.F C (Torsor.push M.F g x) δ) *
      Equiv.pmat (PowerSeries R) (ρ g) = Jet.Parts.col M.frame.kit ρ (Jet.cut S.C M.F C x δ) :=
    Jet.Parts.Deck.col_mul (kit_deck C g x δ) (MonoidHom.mk' ρ hρ)
  rw [← h1, Matrix.mul_assoc, ← OAI.Analysis.PermutationMatrix.pmat_mul_perm, mul_inv_cancel,
    OAI.Analysis.PermutationMatrix.pmat_one, Matrix.mul_one]

/-- **A step between translated markings** (`trmark.tex` l.256–267, `trradius.tex` l.377–396).
Replacing the markings `p`, `q` at the two ends of a step by their deck translates `push g p`,
`push h q` conjugates the step by label permutations: `shearMat D (ρ h)⁻¹` on the output and
`shearMat D (ρ g)` on the input (`shearMat D P⁻¹` is the inverse of `shearMat D P`). -/
theorem step_push (g h : M.G) (p q : M.F.A →+* R) :
    MovingGates.step C ρ D m (Torsor.push M.F g p) (Torsor.push M.F h q) =
      MovingGates.shearMat D (ρ h)⁻¹ * MovingGates.step C ρ D m p q *
        MovingGates.shearMat D (ρ g) := by
  simp only [MovingGates.step, Jet.step, ↓reduceIte, push_coord]
  rw [row_push C hρ, col_push C hρ, lift_gate_pmat, shearMat_eq_pmat, shearMat_eq_pmat,
    inv_inv]

omit hρ in
theorem shear_conj_left (r s t : Equiv.Perm L) (h : t = r * s * r⁻¹) :
    (MovingGates.shearMat D t * MovingGates.shearMat D r⁻¹ :
        Matrix (L × Fin D) (L × Fin D) R) =
      MovingGates.shearMat D r⁻¹ * MovingGates.shearMat D s := by
  rw [shearMat_mul, shearMat_mul, h]
  congr 1
  group

omit hρ in
theorem shear_conj_right (r s t : Equiv.Perm L) (h : t = r * s * r⁻¹) :
    (MovingGates.shearMat D r * MovingGates.shearMat D t :
        Matrix (L × Fin D) (L × Fin D) R) =
      MovingGates.shearMat D s * MovingGates.shearMat D r := by
  rw [shearMat_mul, shearMat_mul, h]
  congr 1
  group

variable {n : ℕ} (shear : Fin (n + 1) → Equiv.Perm L) (γ : Fin (n + 1) → (M.F.A →+* R))
  (g : Fin (n + 1) → M.G)

/-- **`A₊` under a change of the markings.** With deck elements `g i` at the vertices and the
conjugated label permutations, the forward product is conjugated by the label permutations of
the end vertices. -/
theorem forward_push :
    MovingGates.forward C ρ D m (fun i => ρ (g i) * shear i * (ρ (g i))⁻¹)
        (fun i => Torsor.push M.F (g i) (γ i)) =
      MovingGates.shearMat D (ρ (g (Fin.last n)))⁻¹ * MovingGates.forward C ρ D m shear γ *
        MovingGates.shearMat D (ρ (g 0)) := by
  have hterm (i : Fin n) :
      MovingGates.shearMat D (ρ (g i.succ) * shear i.succ * (ρ (g i.succ))⁻¹) *
          (MovingGates.shearMat D (ρ (g i.succ))⁻¹ *
            MovingGates.step C ρ D m (γ i.castSucc) (γ i.succ) *
            MovingGates.shearMat D (ρ (g i.castSucc))) =
        MovingGates.shearMat D (ρ (g i.succ))⁻¹ *
          (MovingGates.shearMat D (shear i.succ) *
            MovingGates.step C ρ D m (γ i.castSucc) (γ i.succ)) *
          MovingGates.shearMat D (ρ (g i.castSucc)) := by
    simp only [← Matrix.mul_assoc]
    rw [shear_conj_left D _ _ _ rfl]
  have tel := prod_reverse_conj (fun j => MovingGates.shearMat (R := R) D (ρ (g j))⁻¹)
    (fun j => MovingGates.shearMat D (ρ (g j)))
    (fun i => MovingGates.shearMat D (shear i.succ) *
      MovingGates.step C ρ D m (γ i.castSucc) (γ i.succ))
    (fun j => shearMat_inv_mul D _) (fun j => shearMat_mul_inv D _)
  simp only [MovingGates.forward, ← List.ofFn_eq_map, step_push C D m hρ, hterm]
  rw [tel, Matrix.mul_assoc _ (MovingGates.shearMat D (ρ (g 0))),
    shear_conj_right D _ _ _ rfl]
  simp only [Matrix.mul_assoc]

/-- **`A₋` under a change of the markings.** The backward product is conjugated by the inverse
label permutations, in the opposite order. -/
theorem backward_push :
    MovingGates.backward C ρ D m (fun i => ρ (g i) * shear i * (ρ (g i))⁻¹)
        (fun i => Torsor.push M.F (g i) (γ i)) =
      MovingGates.shearMat D (ρ (g 0))⁻¹ * MovingGates.backward C ρ D m shear γ *
        MovingGates.shearMat D (ρ (g (Fin.last n))) := by
  have hconj (i : Fin (n + 1)) : (ρ (g i) * shear i * (ρ (g i))⁻¹)⁻¹ =
      ρ (g i) * (shear i)⁻¹ * (ρ (g i))⁻¹ := by group
  have hterm (i : Fin n) :
      MovingGates.shearMat D (ρ (g i.castSucc) * shear i.castSucc * (ρ (g i.castSucc))⁻¹)⁻¹ *
          (MovingGates.shearMat D (ρ (g i.castSucc))⁻¹ *
            MovingGates.step C ρ D m (γ i.succ) (γ i.castSucc) *
            MovingGates.shearMat D (ρ (g i.succ))) =
        MovingGates.shearMat D (ρ (g i.castSucc))⁻¹ *
          (MovingGates.shearMat D (shear i.castSucc)⁻¹ *
            MovingGates.step C ρ D m (γ i.succ) (γ i.castSucc)) *
          MovingGates.shearMat D (ρ (g i.succ)) := by
    simp only [← Matrix.mul_assoc]
    rw [shear_conj_left D _ _ _ (hconj _)]
  have tel := prod_conj (fun j => MovingGates.shearMat (R := R) D (ρ (g j))⁻¹)
    (fun j => MovingGates.shearMat D (ρ (g j)))
    (fun i => MovingGates.shearMat D (shear i.castSucc)⁻¹ *
      MovingGates.step C ρ D m (γ i.succ) (γ i.castSucc))
    (fun j => shearMat_inv_mul D _) (fun j => shearMat_mul_inv D _)
  simp only [MovingGates.backward, ← List.ofFn_eq_map, step_push C D m hρ, hterm]
  rw [tel, Matrix.mul_assoc _ (MovingGates.shearMat D (ρ (g (Fin.last n)))),
    shear_conj_right D _ _ _ (hconj _)]
  simp only [Matrix.mul_assoc]

/-- **The gate under a change of the markings** (`trmark.tex` l.256–267, `trradius.tex`
l.377–396). With deck elements `g i` at the vertices and the conjugated label permutations, the
moving gate is conjugated by block-diagonal label permutations, determined by the deck elements
at the two end vertices: with `a = ρ (g n)` and `b = ρ (g 0)`, it is
`turn a⁻¹ b⁻¹ * gate * turn b a`, and `turn b a` is the inverse of `turn b⁻¹ a⁻¹`. -/
theorem gate_push :
    (MovingGates.gate C ρ D m (fun i => ρ (g i) * shear i * (ρ (g i))⁻¹)
        (fun i => Torsor.push M.F (g i) (γ i))).val =
      turn D (ρ (g (Fin.last n)))⁻¹ (ρ (g 0))⁻¹ * (MovingGates.gate C ρ D m shear γ).val *
        turn D (ρ (g 0)) (ρ (g (Fin.last n))) := by
  rw [MovingGates.gate, MovingGates.gate, forward_push C D m hρ, backward_push C D m hρ, turn,
    turn]
  exact double_conj _ _ _ _ _ _ (shearMat_inv_mul D _) (shearMat_mul_inv D _)
    (shearMat_mul_inv D _) (shearMat_inv_mul D _)

/-- **The inverse gate under a change of the markings**: with `a = ρ (g n)` and `b = ρ (g 0)`, it
is `turn b⁻¹ a⁻¹ * gate⁻¹ * turn a b`. -/
theorem gate_inv_push :
    (MovingGates.gate C ρ D m (fun i => ρ (g i) * shear i * (ρ (g i))⁻¹)
        (fun i => Torsor.push M.F (g i) (γ i)))⁻¹.val =
      turn D (ρ (g 0))⁻¹ (ρ (g (Fin.last n)))⁻¹ * (MovingGates.gate C ρ D m shear γ)⁻¹.val *
        turn D (ρ (g (Fin.last n))) (ρ (g 0)) := by
  refine units_inv_conj ?_ ?_ (gate_push C D m hρ shear γ g)
  · rw [turn_mul, mul_inv_cancel, mul_inv_cancel, turn_one]
  · rw [turn_mul, inv_mul_cancel, inv_mul_cancel, turn_one]

end Ring

end

end SectionConjecture.LogBound.PadicMatch
