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

The gate is a polynomial expression in the values of the markings. So it is defined over every
commutative ring with a map from `qbar` (`gate C ρ D m shear γ`, for markings `γ i` with values
in that ring), and it commutes with ring maps (`gate_map`, `gate_inv_map`): substitutions of the
variables, or evaluations. The coefficients of the gate and of its inverse lie in every subring
that contains those of the markings (`gate_mem`, `gate_inv_mem`). So, for Puiseux series, they
lie in every number field that contains them (`onM_gate`, `onM_gate_inv`).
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

/-- The route with the same vertices, centres and arcs as `r`, and the label permutations
`shear` on the labels `L'`. The markings along a route (`Route.Markings`) and the fit to a chart
(`Route.Fit`) see only the centres and the arcs. -/
def Route.withShear {L : Type} (r : Route S L) {L' : Type} (shear : Fin (r.n + 1) → Equiv.Perm L') :
    Route S L' :=
  ⟨r.n, r.centre, r.arc, shear⟩

variable {L : Type} [Fintype L] [DecidableEq L]

/-- Markings along a route: one marking of the level at each vertex, all on the same torsor and
the same base. -/
def Route.Markings (r : Route S L) : Type :=
  ∀ i, {χ : M.F.A →+* Puiseux U.Var qbar // IsVertex M U (r.centre i) (r.arc i) χ}

/-! ## The gate over any coefficient ring

The gate is a polynomial expression in the values of the markings, so it makes sense over every
commutative ring `R` with a map `C : qbar →+* R` for the scalars. This is used with the Puiseux
series of the mixed markings, with their images under substitutions of the variables, and with
complex evaluations; the gate is compatible with every ring map (`gate_map`). -/

section Ring

variable {M} {R : Type} [CommRing R] (C : qbar →+* R) (ρ : M.G → Equiv.Perm L) (D m : ℕ)

/-- The label permutation `P` acting on the labels, fixing the modes. -/
def shearMat (P : Equiv.Perm L) : Matrix (L × Fin D) (L × Fin D) R :=
  (Equiv.prodCongr P (Equiv.refl (Fin D))).toPEquiv.toMatrix

/-- One step from the marking `p` to the marking `q`: openai/math's `Jet.step` in the normalized
coordinate (`normalize = true`), with `D` modes and intermediate jets of length `m` (`m = C₁ D`
in (K3step)). -/
def step (p q : M.F.A →+* R) : Matrix (L × Fin D) (L × Fin D) R :=
  Jet.step S.C M.F M.frame.kit C ρ p q true D m

variable {n : ℕ} (shear : Fin (n + 1) → Equiv.Perm L) (γ : Fin (n + 1) → (M.F.A →+* R))

/-- `A₊`: the steps in path order, with the label permutation at each vertex. Reading from the
right: the permutation at vertex `0`, the step from `0` to `1`, the permutation at `1`, … -/
def forward : Matrix (L × Fin D) (L × Fin D) R :=
  ((List.finRange n).map fun i =>
    shearMat D (shear i.succ) * step C ρ D m (γ i.castSucc) (γ i.succ)).reverse.prod *
    shearMat D (shear 0)

/-- `A₋`: the reverse loop with the inverse permutations. Reading from the right: the inverse
permutation at vertex `n`, the step from `n` to `n − 1`, …, the inverse permutation at `0`. -/
def backward : Matrix (L × Fin D) (L × Fin D) R :=
  ((List.finRange n).map fun i =>
    shearMat D (shear i.castSucc)⁻¹ * step C ρ D m (γ i.succ) (γ i.castSucc)).prod *
    shearMat D (shear (Fin.last n))⁻¹

/-- The moving leaf gate at the markings `γ` of the vertices: the doubled operator (K3loop) of
`A₊` and `A₋`, on the labels times the doubled modes. For the markings of a route `r` over the
centre of the chart this is `gate HahnSeries.C ρ D m r.shear fun i => (γ i).1`, an element of
openai/math's `Air U.Var qbar (L × Bool × Fin D)`. -/
def gate : (Matrix (L × Bool × Fin D) (L × Bool × Fin D) R)ˣ :=
  CompositeHeights.double (forward C ρ D m shear γ) (backward C ρ D m shear γ)

theorem gate_val :
    (gate C ρ D m shear γ).val =
      CompositeHeights.stack
        (forward C ρ D m shear γ + forward C ρ D m shear γ -
          forward C ρ D m shear γ * backward C ρ D m shear γ * forward C ρ D m shear γ)
        (forward C ρ D m shear γ * backward C ρ D m shear γ - 1)
        (1 - backward C ρ D m shear γ * forward C ρ D m shear γ) (backward C ρ D m shear γ) :=
  CompositeHeights.double_eq _ _

theorem gate_inv_val :
    (gate C ρ D m shear γ)⁻¹.val =
      CompositeHeights.stack (backward C ρ D m shear γ)
        (1 - backward C ρ D m shear γ * forward C ρ D m shear γ)
        (forward C ρ D m shear γ * backward C ρ D m shear γ - 1)
        (forward C ρ D m shear γ + forward C ρ D m shear γ -
          forward C ρ D m shear γ * backward C ρ D m shear γ * forward C ρ D m shear γ) :=
  CompositeHeights.double_inv_eq _ _

theorem det_gate : (gate C ρ D m shear γ).val.det = 1 :=
  CompositeHeights.det_double _ _

/-! ### Change of rings -/

variable {R' : Type} [CommRing R'] (φ : R →+* R')

omit [Fintype L] in
theorem shearMat_map (P : Equiv.Perm L) :
    (shearMat D P : Matrix (L × Fin D) (L × Fin D) R).map φ = shearMat D P := by
  ext i j
  simp only [shearMat, Matrix.map_apply, PEquiv.toMatrix_apply]
  split <;> simp

theorem step_map (p q : M.F.A →+* R) :
    (step C ρ D m p q).map φ = step (φ.comp C) ρ D m (φ.comp p) (φ.comp q) :=
  Jet.step_map S.C M.F M.frame.kit C ρ p q true D m φ

omit [Fintype L] [DecidableEq L] in
theorem list_prod_map {X : Type} [Fintype X] [DecidableEq X] (l : List (Matrix X X R)) :
    l.prod.map φ = (l.map fun A => A.map φ).prod := by
  induction l with
  | nil => simp
  | cons A l ih => simp [Matrix.map_mul, ih]

theorem forward_map :
    (forward C ρ D m shear γ).map φ =
      forward (φ.comp C) ρ D m shear (fun i => φ.comp (γ i)) := by
  simp only [forward, Matrix.map_mul, list_prod_map, List.map_reverse, List.map_map,
    Function.comp_def, shearMat_map, step_map]

theorem backward_map :
    (backward C ρ D m shear γ).map φ =
      backward (φ.comp C) ρ D m shear (fun i => φ.comp (γ i)) := by
  simp only [backward, Matrix.map_mul, list_prod_map, List.map_map, Function.comp_def,
    shearMat_map, step_map]

/-- **Change of rings.** The gate of the images of the markings under a ring map is the image of
the gate: under a substitution of the variables, or a complex evaluation. -/
theorem gate_map :
    (gate C ρ D m shear γ).val.map φ =
      (gate (φ.comp C) ρ D m shear (fun i => φ.comp (γ i))).val := by
  rw [gate, CompositeHeights.double_map, forward_map, backward_map, gate]

/-- **Change of rings** for the inverse gate. -/
theorem gate_inv_map :
    (gate C ρ D m shear γ)⁻¹.val.map φ =
      (gate (φ.comp C) ρ D m shear (fun i => φ.comp (γ i)))⁻¹.val := by
  rw [gate, CompositeHeights.double_inv_map, forward_map, backward_map, gate]

/-! ### Coefficients -/

section Sub

variable (T : Subring R)

/-- All entries of a matrix lie in the subring `T`. -/
def Inside {X Y : Type} (A : Matrix X Y R) : Prop := ∀ i j, A i j ∈ T

variable {T}

omit [Fintype L] [DecidableEq L] in
theorem inside_iff {X Y : Type} (A : Matrix X Y R) :
    Inside T A ↔ ∃ B : Matrix X Y T, B.map T.subtype = A :=
  ⟨fun h => ⟨.of fun i j => ⟨A i j, h i j⟩, Matrix.ext fun _ _ => rfl⟩,
    fun ⟨B, hB⟩ i j => hB ▸ (B i j).property⟩

omit [Fintype L] [DecidableEq L] in
theorem Inside.mul {X Y Z : Type} [Fintype Y] {A : Matrix X Y R}
    {B : Matrix Y Z R} (hA : Inside T A) (hB : Inside T B) :
    Inside T (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  exact T.sum_mem fun k _ => T.mul_mem (hA i k) (hB k j)

omit [Fintype L] [DecidableEq L] in
theorem Inside.add {X Y : Type} {A B : Matrix X Y R}
    (hA : Inside T A) (hB : Inside T B) : Inside T (A + B) :=
  fun i j => T.add_mem (hA i j) (hB i j)

omit [Fintype L] [DecidableEq L] in
theorem Inside.sub {X Y : Type} {A B : Matrix X Y R}
    (hA : Inside T A) (hB : Inside T B) : Inside T (A - B) :=
  fun i j => T.sub_mem (hA i j) (hB i j)

omit [Fintype L] [DecidableEq L] in
theorem inside_one {X : Type} [DecidableEq X] : Inside T (1 : Matrix X X R) :=
  fun i j => by
    rw [Matrix.one_apply]
    split
    · exact T.one_mem
    · exact T.zero_mem

omit [Fintype L] [DecidableEq L] in
theorem inside_stack {X Y : Type} {A B C E : Matrix (X × Y) (X × Y) R}
    (hA : Inside T A) (hB : Inside T B) (hC : Inside T C) (hE : Inside T E) :
    Inside T (CompositeHeights.stack A B C E) := by
  rintro ⟨x, a, y⟩ ⟨z, b, w⟩
  cases a <;> cases b
  · exact hA _ _
  · exact hB _ _
  · exact hC _ _
  · exact hE _ _

omit [Fintype L] in
theorem inside_shearMat (P : Equiv.Perm L) :
    Inside T (shearMat D P : Matrix (L × Fin D) (L × Fin D) R) := fun i j => by
  rw [shearMat, PEquiv.toMatrix_apply]
  split
  · exact T.one_mem
  · exact T.zero_mem

omit [Fintype L] [DecidableEq L] in
theorem inside_list_prod {X : Type} [Fintype X] [DecidableEq X]
    {l : List (Matrix X X R)} (h : ∀ A ∈ l, Inside T A) :
    Inside T l.prod := by
  induction l with
  | nil => exact inside_one
  | cons A l ih =>
    rw [List.prod_cons]
    exact (h A List.mem_cons_self).mul (ih fun B hB => h B (List.mem_cons_of_mem _ hB))

omit [Fintype L] [DecidableEq L] in
variable (M) in
/-- The weights of the diagonal kit are all `1`. -/
theorem mem_weights_kit {x : qbar} (hx : x ∈ CompositeHeights.weights M.frame.kit) : x = 1 := by
  simp only [CompositeHeights.weights, Finset.mem_biUnion, Finset.mem_univ, true_and,
    List.mem_toFinset, List.mem_map, List.mem_append] at hx
  obtain ⟨_, _, w, hw, rfl⟩ := hx
  simp only [Jet.Diagonal.kit, Jet.Parts.map, List.mem_singleton] at hw
  rcases hw with rfl | rfl <;> rfl

theorem inside_step {p q : M.F.A →+* R} (hp : ∀ f, p f ∈ T)
    (hq : ∀ f, q f ∈ T) : Inside T (step C ρ D m p q) := fun i j =>
  CompositeHeights.step_mem T M.frame.kit C ρ p q true D m
    (fun x hx => by rw [mem_weights_kit M hx, map_one]; exact T.one_mem) hp hq i j

variable {shear γ} (hγ : ∀ i f, γ i f ∈ T)
include hγ

theorem inside_forward : Inside T (forward C ρ D m shear γ) := by
  refine (inside_list_prod fun A hA => ?_).mul (inside_shearMat D _)
  simp only [List.mem_reverse, List.mem_map] at hA
  obtain ⟨i, -, rfl⟩ := hA
  exact (inside_shearMat D _).mul (inside_step C ρ D m (hγ _) (hγ _))

theorem inside_backward : Inside T (backward C ρ D m shear γ) := by
  refine (inside_list_prod fun A hA => ?_).mul (inside_shearMat D _)
  simp only [List.mem_map] at hA
  obtain ⟨i, -, rfl⟩ := hA
  exact (inside_shearMat D _).mul (inside_step C ρ D m (hγ _) (hγ _))

/-- The coefficients of the gate lie in every subring containing those of the markings. -/
theorem gate_mem : Inside T (gate C ρ D m shear γ).val := by
  have hf := inside_forward C ρ D m (shear := shear) hγ
  have hb := inside_backward C ρ D m (shear := shear) hγ
  rw [gate_val]
  exact inside_stack ((hf.add hf).sub ((hf.mul hb).mul hf)) ((hf.mul hb).sub inside_one)
    (inside_one.sub (hb.mul hf)) hb

/-- The coefficients of the inverse gate lie in every subring containing those of the
markings. -/
theorem gate_inv_mem : Inside T (gate C ρ D m shear γ)⁻¹.val := by
  have hf := inside_forward C ρ D m (shear := shear) hγ
  have hb := inside_backward C ρ D m (shear := shear) hγ
  rw [gate_inv_val]
  exact inside_stack hb (inside_one.sub (hb.mul hf)) ((hf.mul hb).sub inside_one)
    ((hf.add hf).sub ((hf.mul hb).mul hf))

end Sub

end Ring

section Field

variable {M} {J : Type} (ρ : M.G → Equiv.Perm L) (D m : ℕ) {n : ℕ}
  (shear : Fin (n + 1) → Equiv.Perm L) {γ : Fin (n + 1) → (M.F.A →+* Puiseux J qbar)}
  {K : Type} [Field K] (φ : K →+* qbar) (hγ : ∀ i f j, (γ i f).coeff j ∈ Set.range φ)
include hγ

omit [Fintype L] [DecidableEq L] in
theorem mem_range_up (i f) : γ i f ∈ (Puiseux.up (J := J) φ).range :=
  RingHom.mem_range.mpr ((Puiseux.mem_range_up_iff (φ := φ) _).mpr (hγ i f))

/-- **Field descent.** If the coefficients of the markings lie in a field `K`, so do those of
the gate. -/
theorem onM_gate : Puiseux.OnM φ (gate HahnSeries.C ρ D m shear γ).val := by
  have h := gate_mem (T := (Puiseux.up (J := J) φ).range) HahnSeries.C ρ D m (shear := shear)
    (mem_range_up φ hγ)
  rw [Puiseux.onM_iff]
  intro i j
  exact RingHom.mem_range.mp (h i j)

/-- **Field descent** for the inverse gate. -/
theorem onM_gate_inv : Puiseux.OnM φ (gate HahnSeries.C ρ D m shear γ)⁻¹.val := by
  have h := gate_inv_mem (T := (Puiseux.up (J := J) φ).range) HahnSeries.C ρ D m
    (shear := shear) (mem_range_up φ hγ)
  rw [Puiseux.onM_iff]
  intro i j
  exact RingHom.mem_range.mp (h i j)

end Field

end

end SectionConjecture.LogBound.MovingGates
