import SectionConjecture.LogBound.MarkedCharts.Mixed
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.DoubleProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Shape
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.ScalarRestriction
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Comparison

/-!
# Moving leaf gates: the doubled transport along a path

The arithmetic part of a moving leaf gate at one marking (`trmark.tex` §20.4 "Keeping all
markings", l.269–304; [M] "Transport of jets around a loop", l.7224–7268):
* a step of the path from a vertex `p` to the next vertex `q` is the matrix
  `V ↦ [[F[F′V]_{0,D}]_{1,C₁D}]_{0,D}` in the normalized coordinate `z = (x − p)/(q − p)`.
  This is openai/math's `Jet.step` with `normalize = true` and the frames `F, F′` of the marked
  chart (`step`);
* the steps are composed in path order, with the label permutations at the auxiliary sections
  inserted (`forward`, `A₊`). The reverse loop with the inverse permutations gives `A₋`
  (`backward`);
* the gate is the doubled operator `U` of (K3loop), openai/math's `CompositeHeights.double`. It
  is a unit of determinant one, even when `A₊` or `A₋` is singular (`gate`, `det_gate`).

All vertices of the path carry markings of the same level, on the same torsor and the same
base. A vertex with centre `c` (a function on the chart) and arc `u` sits at the line
coordinate `c + u(w)`, with `w = (z^{1/e})^e` the cusp variable (`IsVertex`). The moving
endpoint at the cusp has `u = w`, and its markings are the mixed markings
(`isVertex_iff_isMixed`). The other vertices have arcs without constant term (usually `0`),
and don't use the root of the cusp variable.
The Puiseux variables are those of the mixed markings: the étale coordinates `u` (with
`σ = u 0`) and `z^{1/e}`.

The coefficients of the gate and of its inverse lie in every subring that contains those of
the markings (`gate_mem`, `gate_inv_mem`). So they lie in every number field that contains
them (`onM_gate`, `onM_gate_inv`).
-/

namespace SectionConjecture.LogBound.MovingGates

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison
open MarkedCharts

variable {S : Bottom} (M : MarkedChart S) (U : Coords S)

/-- The line coordinate of a path vertex with centre `c` and arc `u`: `c + u(w)`, where
`w = (z^{1/e})^e` is the cusp variable (as in openai/math's `CompositeHeights.Reed`). -/
def vertexLine (c : S.A) (u : Polynomial qbar) : Puiseux U.Var qbar :=
  U.baseSeries M.q c + u.eval₂ HahnSeries.C (U.zRoot ^ (M.e : ℕ))

/-- A marking of the level at a path vertex: a formal sheet over the centre of the chart that
sends the line coordinate to `c + u(w)`. -/
structure IsVertex (c : S.A) (u : Polynomial qbar) (χ : M.F.A →+* Puiseux U.Var qbar) :
    Prop where
  base (x : S.A) : χ (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B x)) = U.baseSeries M.q x
  line : χ (algebraMap S.C.B M.F.A S.C.w) = vertexLine M U c u

/-- At the vertex of the bottom data, with the arc `u = w`, the vertex markings are the mixed
markings: the moving endpoint at the cusp. -/
theorem isVertex_iff_isMixed (χ : M.F.A →+* Puiseux U.Var qbar) :
    IsVertex M U S.c Polynomial.X χ ↔ M.IsMixed U χ := by
  have h : vertexLine M U S.c Polynomial.X = U.baseSeries M.q S.c + U.zRoot ^ (M.e : ℕ) := by
    simp [vertexLine]
  exact ⟨fun ⟨hb, hl⟩ => ⟨hb, hl.trans h⟩, fun ⟨hb, hl⟩ => ⟨hb, hl.trans h.symm⟩⟩

/-- A path on the fixed covering (`trmark.tex` §20.2 "Choice of paths", [M] "Paths and modes"):
its vertices `0, …, n`, each with a centre and an arc, and the label permutation at each vertex.
The permutation is the identity except at the auxiliary sections. -/
structure Route (S : Bottom) (L : Type) where
  /-- The number of steps. -/
  n : ℕ
  /-- The centre of each vertex, a function on the chart. -/
  centre : Fin (n + 1) → S.A
  /-- The arc of each vertex, a polynomial in the cusp variable `w`. -/
  arc : Fin (n + 1) → Polynomial qbar
  /-- The label permutation at each vertex. -/
  shear : Fin (n + 1) → Equiv.Perm L

variable {L : Type} [Fintype L] [DecidableEq L]

/-- Markings along a route: one marking of the level at each vertex, all on the same torsor and
the same base. -/
def Route.Markings (r : Route S L) : Type :=
  ∀ i, {χ : M.F.A →+* Puiseux U.Var qbar // IsVertex M U (r.centre i) (r.arc i) χ}

variable {M U} (ρ : M.G → Equiv.Perm L) (D m : ℕ)

/-- The label permutation `P` acting on the labels, fixing the modes. -/
def shearMat (P : Equiv.Perm L) : Matrix (L × Fin D) (L × Fin D) (Puiseux U.Var qbar) :=
  (Equiv.prodCongr P (Equiv.refl (Fin D))).toPEquiv.toMatrix

/-- One step from the marking `p` to the marking `q`: openai/math's `Jet.step` in the normalized
coordinate (`normalize = true`), with `D` modes and intermediate jets of length `m` (`m = C₁ D`
in (K3step)). -/
def step (p q : M.F.A →+* Puiseux U.Var qbar) :
    Matrix (L × Fin D) (L × Fin D) (Puiseux U.Var qbar) :=
  Jet.step S.C M.F M.frame.kit HahnSeries.C ρ p q true D m

variable {r : Route S L}

/-- `A₊`: the steps in path order, with the label permutation at each vertex. Reading from the
right: the permutation at vertex `0`, the step from `0` to `1`, the permutation at `1`, … -/
def forward (r : Route S L) (γ : r.Markings M U) :
    Matrix (L × Fin D) (L × Fin D) (Puiseux U.Var qbar) :=
  ((List.finRange r.n).map fun i =>
    shearMat D (r.shear i.succ) * step ρ D m (γ i.castSucc).1 (γ i.succ).1).reverse.prod *
    shearMat D (r.shear 0)

/-- `A₋`: the reverse loop with the inverse permutations. Reading from the right: the inverse
permutation at vertex `n`, the step from `n` to `n − 1`, …, the inverse permutation at `0`. -/
def backward (r : Route S L) (γ : r.Markings M U) :
    Matrix (L × Fin D) (L × Fin D) (Puiseux U.Var qbar) :=
  ((List.finRange r.n).map fun i =>
    shearMat D (r.shear i.castSucc)⁻¹ * step ρ D m (γ i.succ).1 (γ i.castSucc).1).prod *
    shearMat D (r.shear (Fin.last r.n))⁻¹

/-- The moving leaf gate at the markings `γ`: the doubled operator (K3loop) of `A₊` and `A₋`,
on the labels times the doubled modes. -/
def gate (r : Route S L) (γ : r.Markings M U) : Air U.Var qbar (L × Bool × Fin D) :=
  CompositeHeights.double (forward ρ D m r γ) (backward ρ D m r γ)

theorem gate_val (γ : r.Markings M U) :
    (gate ρ D m r γ).val =
      CompositeHeights.stack
        (forward ρ D m r γ + forward ρ D m r γ -
          forward ρ D m r γ * backward ρ D m r γ * forward ρ D m r γ)
        (forward ρ D m r γ * backward ρ D m r γ - 1)
        (1 - backward ρ D m r γ * forward ρ D m r γ) (backward ρ D m r γ) :=
  CompositeHeights.double_eq _ _

theorem det_gate (γ : r.Markings M U) : (gate ρ D m r γ).val.det = 1 :=
  CompositeHeights.det_double _ _

/-! ## Coefficients -/

section Sub

variable (T : Subring (Puiseux U.Var qbar))

/-- All entries of a matrix lie in the subring `T`. -/
def Inside {X Y : Type} (A : Matrix X Y (Puiseux U.Var qbar)) : Prop := ∀ i j, A i j ∈ T

variable {T}

theorem inside_iff {X Y : Type} (A : Matrix X Y (Puiseux U.Var qbar)) :
    Inside T A ↔ ∃ B : Matrix X Y T, B.map T.subtype = A :=
  ⟨fun h => ⟨.of fun i j => ⟨A i j, h i j⟩, Matrix.ext fun _ _ => rfl⟩,
    fun ⟨B, hB⟩ i j => hB ▸ (B i j).property⟩

theorem Inside.mul {X Y Z : Type} [Fintype Y] {A : Matrix X Y (Puiseux U.Var qbar)}
    {B : Matrix Y Z (Puiseux U.Var qbar)} (hA : Inside T A) (hB : Inside T B) :
    Inside T (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  exact T.sum_mem fun k _ => T.mul_mem (hA i k) (hB k j)

theorem Inside.add {X Y : Type} {A B : Matrix X Y (Puiseux U.Var qbar)}
    (hA : Inside T A) (hB : Inside T B) : Inside T (A + B) :=
  fun i j => T.add_mem (hA i j) (hB i j)

theorem Inside.sub {X Y : Type} {A B : Matrix X Y (Puiseux U.Var qbar)}
    (hA : Inside T A) (hB : Inside T B) : Inside T (A - B) :=
  fun i j => T.sub_mem (hA i j) (hB i j)

theorem inside_one {X : Type} [DecidableEq X] : Inside T (1 : Matrix X X (Puiseux U.Var qbar)) :=
  fun i j => by
    rw [Matrix.one_apply]
    split
    · exact T.one_mem
    · exact T.zero_mem

omit [Fintype L] [DecidableEq L] in
theorem inside_stack {X Y : Type} {A B C E : Matrix (X × Y) (X × Y) (Puiseux U.Var qbar)}
    (hA : Inside T A) (hB : Inside T B) (hC : Inside T C) (hE : Inside T E) :
    Inside T (CompositeHeights.stack A B C E) := by
  rintro ⟨x, a, y⟩ ⟨z, b, w⟩
  cases a <;> cases b
  · exact hA _ _
  · exact hB _ _
  · exact hC _ _
  · exact hE _ _

omit [Fintype L] in
theorem inside_shearMat (P : Equiv.Perm L) : Inside T (shearMat (U := U) D P) := fun i j => by
  rw [shearMat, PEquiv.toMatrix_apply]
  split
  · exact T.one_mem
  · exact T.zero_mem

theorem inside_list_prod {X : Type} [Fintype X] [DecidableEq X]
    {l : List (Matrix X X (Puiseux U.Var qbar))} (h : ∀ A ∈ l, Inside T A) :
    Inside T l.prod := by
  induction l with
  | nil => exact inside_one
  | cons A l ih =>
    rw [List.prod_cons]
    exact (h A List.mem_cons_self).mul (ih fun B hB => h B (List.mem_cons_of_mem _ hB))

/-- The weights of the diagonal kit are all `1`. -/
theorem mem_weights_kit {x : qbar} (hx : x ∈ CompositeHeights.weights M.frame.kit) : x = 1 := by
  simp only [CompositeHeights.weights, Finset.mem_biUnion, Finset.mem_univ, true_and,
    List.mem_toFinset, List.mem_map, List.mem_append] at hx
  obtain ⟨_, _, w, hw, rfl⟩ := hx
  simp only [Jet.Diagonal.kit, Jet.Parts.map, List.mem_singleton] at hw
  rcases hw with rfl | rfl <;> rfl

theorem inside_step {p q : M.F.A →+* Puiseux U.Var qbar} (hp : ∀ f, p f ∈ T)
    (hq : ∀ f, q f ∈ T) : Inside T (step ρ D m p q) := fun i j =>
  CompositeHeights.step_mem T M.frame.kit HahnSeries.C ρ p q true D m
    (fun x hx => by rw [mem_weights_kit hx, map_one]; exact T.one_mem) hp hq i j

variable {γ : r.Markings M U} (hγ : ∀ i f, (γ i).1 f ∈ T)
include hγ

theorem inside_forward : Inside T (forward ρ D m r γ) := by
  refine (inside_list_prod fun A hA => ?_).mul (inside_shearMat D _)
  simp only [List.mem_reverse, List.mem_map] at hA
  obtain ⟨i, -, rfl⟩ := hA
  exact (inside_shearMat D _).mul (inside_step ρ D m (hγ _) (hγ _))

theorem inside_backward : Inside T (backward ρ D m r γ) := by
  refine (inside_list_prod fun A hA => ?_).mul (inside_shearMat D _)
  simp only [List.mem_map] at hA
  obtain ⟨i, -, rfl⟩ := hA
  exact (inside_shearMat D _).mul (inside_step ρ D m (hγ _) (hγ _))

/-- The coefficients of the gate lie in every subring containing those of the markings. -/
theorem gate_mem : Inside T (gate ρ D m r γ).val := by
  have hf := inside_forward ρ D m hγ
  have hb := inside_backward ρ D m hγ
  rw [gate_val]
  exact inside_stack ((hf.add hf).sub ((hf.mul hb).mul hf)) ((hf.mul hb).sub inside_one)
    (inside_one.sub (hb.mul hf)) hb

/-- The coefficients of the inverse gate lie in every subring containing those of the
markings. -/
theorem gate_inv_mem : Inside T (gate ρ D m r γ)⁻¹.val := by
  have hf := inside_forward ρ D m hγ
  have hb := inside_backward ρ D m hγ
  rw [gate, CompositeHeights.double_inv_eq]
  exact inside_stack hb (inside_one.sub (hb.mul hf)) ((hf.mul hb).sub inside_one)
    ((hf.add hf).sub ((hf.mul hb).mul hf))

end Sub

section Field

variable {K : Type} [Field K] (φ : K →+* qbar) {γ : r.Markings M U}
  (hγ : ∀ i f j, ((γ i).1 f).coeff j ∈ Set.range φ)
include hγ

omit [Fintype L] [DecidableEq L] in
theorem mem_range_up (i f) : (γ i).1 f ∈ (Puiseux.up (J := U.Var) φ).range :=
  RingHom.mem_range.mpr ((Puiseux.mem_range_up_iff (φ := φ) _).mpr (hγ i f))

/-- **Field descent.** If the coefficients of the markings lie in a field `K`, so do those of
the gate. -/
theorem onM_gate : Puiseux.OnM φ (gate ρ D m r γ).val :=
  (Puiseux.onM_iff (φ := φ) _).mpr fun i j => RingHom.mem_range.mp
    (gate_mem (T := (Puiseux.up (J := U.Var) φ).range) ρ D m (mem_range_up φ hγ) i j)

/-- **Field descent** for the inverse gate. -/
theorem onM_gate_inv : Puiseux.OnM φ (gate ρ D m r γ)⁻¹.val :=
  (Puiseux.onM_iff (φ := φ) _).mpr fun i j => RingHom.mem_range.mp
    (gate_inv_mem (T := (Puiseux.up (J := U.Var) φ).range) ρ D m (mem_range_up φ hγ) i j)

end Field

end

end SectionConjecture.LogBound.MovingGates
