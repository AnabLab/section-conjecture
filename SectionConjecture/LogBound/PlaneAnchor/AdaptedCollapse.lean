import SectionConjecture.LogBound.PlaneAnchor.AdaptedLoops
import SectionConjecture.LogBound.PlaneAnchor.NodalLog

/-!
# Integral collapse and the rational logarithm in the adapted basis

Keep a single integral lift of each basis column. The component and graph
columns descend integrally and the same pullback equation then holds at
every finite level. The logarithm has this image as kernel over the rationals.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Loops

open Module OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {G B X Y O OC OJ : Type} [TopologicalSpace (Option G)] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace O] [TopologicalSpace OC] [TopologicalSpace OJ]
    {near : C(O, Y)} {neck : C(Option G × I × Circle, Y)}
    {t : I} {c : C(OC, O)} {j : C(OJ, O)} {join : G → Prop} {x : Y}
    (L : Loops B near neck t c j join x)
    [Fintype G] [DecidableEq G] [Fintype B] [DecidableEq B]

/-- Each based loop reads the corresponding coordinate of the dual basis. -/
theorem read (b : Basis (G ⊕ B ⊕ G) ℚ (cohom ℚ Y 1))
    (dual : ∀ i l, loopValue (L.based i) (b l) = if l = i then 1 else 0)
    (i : G ⊕ B ⊕ G) (v : cohom ℚ Y 1) :
    loopValue (L.based i) v = b.repr v i := by
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, loopValue_smul, dual]
  simp

/-- Conjugating to the common base point does not change the reading. -/
theorem read_waist (b : Basis (G ⊕ B ⊕ G) ℚ (cohom ℚ Y 1))
    (dual : ∀ i l, loopValue (L.based i) (b l) = if l = i then 1 else 0)
    (i : G) (v : cohom ℚ Y 1) :
    loopValue (L.waist (some i)) v = b.repr v (.inl i) :=
  (DFunLike.congr_fun (loopValue_conj (L.aw i) (L.waist (some i))) v).symm.trans (L.read b dual (.inl i) v)

variable [DecidablePred join]

/-- The tree term in graph coordinates. -/
def incidence (join : G → Prop) [DecidablePred join] (i : G) : ℤ :=
  if join i then 1 else 0

/-- Keep all the columns on the smooth fibre and precisely the last
two blocks on the central fibre. -/
structure Descent (f : C(Y, X)) (b : Basis (G ⊕ B ⊕ G) ℚ (cohom ℚ Y 1)) where
  d : (G ⊕ B ⊕ G) → cohom ℤ Y 1
  c : Basis (B ⊕ G) ℚ (cohom ℚ X 1)
  a : (B ⊕ G) → cohom ℤ X 1
  smooth : ∀ l, (post Y (Int.castRingHom ℚ).toAddMonoidHom).H 1 (d l) = b l
  central : ∀ l, (post X (Int.castRingHom ℚ).toAddMonoidHom).H 1 (a l) = c l
  rational : ∀ l, (pull ℚ f).H 1 (c l) = b (.inr l)
  integral : ∀ l, (pull ℤ f).H 1 (a l) = d (.inr l)
  change : ∀ l, ∀ A : Type, ∀ [AddCommGroup A], ∀ φ : ℤ →+ A,
    (pull A f).H 1 ((post X φ).H 1 (a l)) = (post Y φ).H 1 (d (.inr l))

/-- Use the generator of every collapsing circle, including the redundant
tree circle, to descend the given marked columns. -/
theorem descend [DiscreteTopology (Option G)] [PathConnectedSpace Y]
    {old : C(O, X)} {cone : C(Option G × I × Circle, X)} {node : C(Option G, X)}
    (P : Pinch old near cone neck node t) (rel : L.Relation)
    (b : Basis (G ⊕ B ⊕ G) ℚ (cohom ℚ Y 1))
    (dual : ∀ i l, loopValue (L.based i) (b l) = if l = i then 1 else 0)
    (span : ∀ q : Path x x, ∃ a : (G ⊕ B ⊕ G) → ℤ, ∀ v : cohom ℚ Y 1,
      loopValue q v = ∑ i, (a i : ℚ) * loopValue (L.based i) v) :
    ∃ R : Descent P.f b, ∀ i l, loopValue (L.based i) (R.d l) = if l = i then 1 else 0 := by
  obtain ⟨d, hd, hread⟩ := Integral.integral_dual_columns L.based (.refl ℚ _) b dual span
  have lift (l) : (post Y (Int.castRingHom ℚ).toAddMonoidHom).H 1 (d l) = b l := hd l
  let u := fun e => positiveTurn (L.d e)
  have ht (v : cohom ℚ Y 1) : loopValue (L.waist none) v =
      -∑ i, (incidence join i : ℚ) * b.repr v (.inl i) := by
    rw [rel v]
    simp only [L.read_waist b dual, incidence]
  have test := waist_test (neck.comp (middle t)) b (fun e => (e, L.d e))
    (fun e => (u e).map (waistIn e).continuous) (waist_cover L.d)
    (waist_gen u (fun _ _ => rfl)) (L.read_waist b dual) (incidence join) ht
  obtain ⟨b₀, a, hr, ha, hh⟩ := central_basis P.f _ P.exactness b test
    (fun l => d (.inr l)) (fun l => lift (.inr l))
  exact ⟨⟨d, b₀, a, lift, ha, hr, fun l => (hh l).1, fun l => (hh l).2⟩, hread⟩

omit [TopologicalSpace (Option G)] in
/-- The rational rank, square and kernel refer to the geometric pinch. -/
theorem Descent.spec {f : C(Y, X)} {b : Basis (G ⊕ B ⊕ G) ℚ (cohom ℚ Y 1)}
    (R : Descent f b) (p : G → ℤ) :
    LinearMap.toMatrix R.c b (pullH ℚ f 1) = collapseRows G B ∧
    (nodalLog b p) ^ 2 = 0 ∧
    finrank ℚ (LinearMap.range (nodalLog b p)) = Fintype.card G ∧
    LinearMap.range (pullH ℚ f 1) = LinearMap.ker (nodalLog b p) :=
  ⟨collapse_toMatrix f b R.c R.rational, nodalLog_spec f b R.c p R.rational⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Loops
