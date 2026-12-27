import OAI.NumberTheory.Transcendence.Geo.Betti.Coprod
import OAI.NumberTheory.Transcendence.Geo.Betti.Path
import OAI.NumberTheory.Transcendence.Geo.Cx.Cart
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Choose

/-!
# Integral component columns in the smooth fibre

An integral class on a chosen component extends by zero to the normalization.
The normalization square gives a class on the nodal curve. Pullback through
the pinch map keeps the prescribed component readings and kills every waist.
The base paths may cross the necks freely.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open OAI.NumberTheory.Transcendence Betti

variable {N X E R Y : Type} [TopologicalSpace N] [TopologicalSpace X]
    [TopologicalSpace E] [TopologicalSpace R] [TopologicalSpace Y]
    {node : C(E, X)} {π : C(N, X)} {g : C(R, E)} {branches : C(R, N)}
    {ι : Type} {Z : ι → Type} [∀ i, TopologicalSpace (Z i)]

/-- Give the class on one normalization component and zero on all others.
Restriction to the branches is automatically compatible with the zero
class on the node set. -/
theorem extend_component
    (m : Cx.IsCart (pull ℤ node) (pull ℤ π) (pull ℤ g) (pull ℤ branches))
    (hR : Subsingleton (cohom ℤ R 1))
    (k : ∀ i, C(Z i, N)) (split : IsHomeomorph (fun p : Sigma Z => k p.1 p.2))
    (c : ι) (α : cohom ℤ (Z c) 1) :
    ∃ v : cohom ℤ X 1, (pull ℤ node).H 1 v = 0 ∧
      (pull ℤ (k c)).H 1 ((pull ℤ π).H 1 v) = α ∧
      ∀ i, i ≠ c → (pull ℤ (k i)).H 1 ((pull ℤ π).H 1 v) = 0 := by
  classical
  let zeroClasses : ∀ i, cohom ℤ (Z i) 1 := fun _ => 0
  let d := Function.update zeroClasses c α
  obtain ⟨w, hw⟩ := (bijective_pull_H_of_sigma ℤ k split 1).surjective d
  obtain ⟨v, hn, hv⟩ := (m.mid_exact (i := 1) 0 w).mp (hR.elim _ _)
  refine ⟨v, hn, ?_, ?_⟩
  · rw [hv]
    exact (congrFun hw c).trans (Function.update_self c α zeroClasses)
  · intro i hi
    rw [hv]
    exact (congrFun hw i).trans (Function.update_of_ne hi α zeroClasses)

/-- Compare an unbased loop with its image after collapsing. The connecting
path to the common base point plays no role in its reading. -/
theorem collapsed_character {A : Type} [AddCommGroup A] (f : C(Y, X))
    {x y : Y} (a : Path x y) (p : Path y y)
    {z : X} (q : Path z z) (h : ∀ t, f (p t) = q t) (v : cohom A X 1) :
    character x ((pull A f).H 1 v) (loopClass ((a.trans p).trans a.symm)) = loopValue q v := by
  rw [character_class, loopValue_conj, loopValue_pull,
    loopValue_congr (p := p.map f.continuous) (q := q) h]

/-- Transfer an entire matrix from one normalization component. The chosen
central representatives and their integral pullbacks are retained together.
The matrix need not be the identity. In particular a unimodular matrix
on the normalization gives the very same middle block on the smoothing. -/
theorem component_columns
    (m : Cx.IsCart (pull ℤ node) (pull ℤ π) (pull ℤ g) (pull ℤ branches))
    (hR : Subsingleton (cohom ℤ R 1))
    (k : ∀ i, C(Z i, N)) (split : IsHomeomorph (fun p : Sigma Z => k p.1 p.2))
    (c : ι) (f : C(Y, X)) {B G : Type}
    {z : B → Z c} (q : ∀ b, Path (z b) (z b))
    (α : B → cohom ℤ (Z c) 1) (M : Matrix B B ℤ)
    (hM : ∀ b j, M b j = loopValue (q b) (α j))
    {y : B → Y} (p : ∀ b, Path (y b) (y b))
    (hp : ∀ b t, f (p b t) = π (k c (q b t)))
    {s : G → Y} (w : ∀ e, Path (s e) (s e))
    (hw : ∀ e, ∃ u : X, ∀ t, f (w e t) = u) :
    ∃ (v : B → cohom ℤ X 1) (d : B → cohom ℤ Y 1),
      (∀ j, d j = (pull ℤ f).H 1 (v j)) ∧
      (∀ j, (pull ℤ node).H 1 (v j) = 0 ∧
        (pull ℤ (k c)).H 1 ((pull ℤ π).H 1 (v j)) = α j ∧
        ∀ i, i ≠ c → (pull ℤ (k i)).H 1 ((pull ℤ π).H 1 (v j)) = 0) ∧
      (∀ (x : Y) (e : G) (a : Path x (s e)) (j : B),
        character x (d j) (loopClass ((a.trans (w e)).trans a.symm)) = 0) ∧
      ∀ (x : Y) (b j : B) (a : Path x (y b)),
        M b j = character x (d j) (loopClass ((a.trans (p b)).trans a.symm)) := by
  choose v hv using fun j => extend_component m hR k split c (α j)
  refine ⟨v, fun j => (pull ℤ f).H 1 (v j), fun _ => rfl, hv, ?_, ?_⟩
  · intro x e a j
    obtain ⟨u, hu⟩ := hw e
    exact (collapsed_character f a (w e) (Path.refl u) hu (v j)).trans (loopValue_refl u _)
  · intro x b j a
    have h := collapsed_character f a (p b)
      (((q b).map (k c).continuous).map π.continuous) (hp b) (v j)
    rw [← loopValue_pull π ((q b).map (k c).continuous) (v j),
      ← loopValue_pull (k c) (q b) ((pull ℤ π).H 1 (v j)), (hv j).2.1] at h
    exact (hM b j).trans h.symm

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
