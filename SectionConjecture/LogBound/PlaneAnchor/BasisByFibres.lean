import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology.Periods
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ConstantRank

/-!
# Descending a specified basis from the marked fibres

Let `M` be a finite projective module over the coordinate ring `H.A` of a hall `H`, and let `v` be
a finite family in `M` that becomes a basis after base change along every marking of `H`. Then `v`
is a basis of `M` (`basis_by_fibres`). No frame of `M` is assumed. This is part of steps C2.3–7 of
the plan on issue #2721.

The proof writes `M` as a retract of a free module `H.A ^ k`, with inclusion `u` and retraction
`p`, and considers the matrix `D` with columns `u (v j)`.

* At a marking `s`, the maps `u` and `p` extend to the fibre `V s` and still split, so `D` has
  full column rank there (`BasisByFibres.injective_eval`).
* By `Polish.split` there is a matrix `G` with `D * G * D = D`. At each marking `D` can be
  cancelled on the left, so `G * D = 1` there, hence over `H.A`.
* The columns of `E = u ∘ p` are combinations of the columns of `D` at each marking
  (`BasisByFibres.exists_eval_eq`), so `D * G * E = E` at each marking, hence over `H.A`.
* Therefore `G ∘ u` is a two-sided inverse of the map `H.A ^ n → M` given by `v`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Regular

open Module
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Geo

namespace BasisByFibres

/-- The semilinear map `R ^ k → S ^ k` given by a ring homomorphism on each coordinate. -/
def mapCoord {R S : Type*} [CommRing R] [CommRing S] (σ : R →+* S) (k : Type*) :
    (k → R) →ₛₗ[σ] (k → S) where
  toFun x i := σ (x i)
  map_add' x y := funext fun i => map_add σ (x i) (y i)
  map_smul' r x := funext fun i => map_mul σ r (x i)

/-- The matrix whose columns are the images of the family `v` under `u`. -/
def columns {R M n k : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (u : M →ₗ[R] (k → R)) (v : n → M) : Matrix k n R :=
  Matrix.of fun i j => u (v j) i

section

variable {R S M V n k : Type*} [CommRing R] [CommRing S] [Fintype n]
  [AddCommGroup M] [Module R M] [AddCommGroup V] [Module S V]
  {σ : R →+* S} {f : M → V} (h : IsBC σ f) (u : M →ₗ[R] (k → R)) (v : n → M)

/-- The matrix of columns acts as `u` applied to the linear combinations of the family. -/
lemma columns_mulVec (c : n → R) :
    (columns u v).mulVec c = u (Fintype.linearCombination R v c) := by
  ext i
  simp [columns, Matrix.mulVec, dotProduct, Fintype.linearCombination_apply, mul_comm]

/-- The extension of `u` to the base change. -/
def extend : V →ₗ[S] (k → S) := h.lift ((mapCoord σ k).comp u)

/-- The extension of `u` agrees with `u` on elements that come from `M`. -/
lemma extend_apply (x : M) (i : k) : extend h u (f x) i = σ (u x i) :=
  congrFun (h.lift_apply ((mapCoord σ k).comp u) x) i

/-- After base change, the matrix of columns acts as the extension of `u` applied to the linear
combinations of the images of the family. -/
lemma columns_map_mulVec (c : n → S) :
    ((columns u v).map σ).mulVec c =
      extend h u (Fintype.linearCombination S (f ∘ v) c) := by
  ext i
  simp [columns, Matrix.mulVec, dotProduct, Fintype.linearCombination_apply, extend_apply,
    mul_comm]

/-- The extension of a split injection to the base change is injective. -/
lemma injective_extend [Fintype k] (p : (k → R) →ₗ[R] M) (hp : p ∘ₗ u = LinearMap.id) :
    Function.Injective (extend h u) := by
  classical
  let q : (k → S) →ₗ[S] V := Fintype.linearCombination S fun i => f (p (Pi.single i 1))
  have hq (x : M) : q (extend h u (f x)) = f x := by
    have hx : x = ∑ i, u x i • p (Pi.single i 1) := by
      conv_lhs => rw [← LinearMap.id_apply (R := R) x, ← hp, LinearMap.comp_apply,
        pi_eq_sum_univ' (u x), map_sum]
      simp only [map_smul]
    have hs : f x = ∑ i, σ (u x i) • f (p (Pi.single i 1)) := by
      conv_lhs => rw [hx]
      change h.linearMap _ = _
      simp [map_sum]
    rw [hs]
    simp only [q, Fintype.linearCombination_apply, ← hs, extend_apply]
  have hc : q ∘ₗ extend h u = LinearMap.id := h.ext hq
  exact Function.LeftInverse.injective (g := q) fun y => LinearMap.congr_fun hc y

variable {v}

include h in
/-- If the family is a basis after base change, then the matrix of columns of a split injection
is injective after base change. -/
lemma injective_eval [Fintype k] (p : (k → R) →ₗ[R] M) (hp : p ∘ₗ u = LinearMap.id)
    (hv : FormsBasis S (f ∘ v)) :
    Function.Injective ((columns u v).map σ).mulVec := by
  intro a b hab
  rw [columns_map_mulVec h, columns_map_mulVec h] at hab
  exact hv.bijective_linearCombination.injective (injective_extend h u p hp hab)

include h in
/-- If the family is a basis after base change, then the image of each `u x` is a combination of
the columns after base change. -/
lemma exists_eval_eq (hv : FormsBasis S (f ∘ v)) (x : M) :
    ∃ c : n → S, ((columns u v).map σ).mulVec c = fun i => σ (u x i) := by
  obtain ⟨c, hc⟩ := hv.bijective_linearCombination.surjective (f x)
  refine ⟨c, ?_⟩
  rw [columns_map_mulVec h, hc]
  exact funext (extend_apply h u x)

end

/-- A matrix with injective action can be cancelled on the left. -/
lemma mul_left_cancel_of_injective {R l m n : Type*} [CommRing R] [Fintype m]
    {D : Matrix l m R} (hD : Function.Injective D.mulVec) {X Y : Matrix m n R}
    (h : D * X = D * Y) : X = Y := by
  ext i j
  exact congrFun (hD (a₁ := X.col j) (a₂ := Y.col j)
    (funext fun a => congrFun (congrFun h a) j)) i

end BasisByFibres

open BasisByFibres

/-- Use the specified columns at all marked fibres, without assuming that
the ambient finite projective module has been given a basis. -/
theorem basis_by_fibres [GeometricPeriods.Tin] {H : Hall}
    {n M : Type} [Fintype n] [AddCommGroup M] [Module H.A M]
    [Module.Finite H.A M] [Projective H.A M] (v : n → M)
    (V : H.Mark → Type) [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)]
    (f : ∀ s, M → V s) (h : ∀ s, IsBC (H.eval s) (f s))
    (hv : ∀ s, FormsBasis ℂ (f s ∘ v)) :
    FormsBasis H.A v := by
  classical
  obtain ⟨k, p, hp⟩ := Module.Finite.exists_fin' H.A M
  obtain ⟨u, hu⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have inj (s) := injective_eval (h s) u p hu (hv s)
  -- a generalized inverse of the matrix of columns
  obtain ⟨G, hG⟩ := Polish.split (d := columns u v) (k := Fintype.card n) fun s => by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj (inj s), Module.finrank_fintype_fun_eq_card]
  have hGs (s) : (columns u v).map (H.eval s) * G.map (H.eval s) * (columns u v).map (H.eval s) =
      (columns u v).map (H.eval s) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hG]
  have left : G * columns u v = 1 := Hall.eval_matrix_ext fun s => by
    apply mul_left_cancel_of_injective (inj s)
    rw [Matrix.map_mul, ← Matrix.mul_assoc, hGs, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.mul_one]
  have right (x : M) : (columns u v).mulVec (G.mulVec (u x)) = u x := by
    have e : columns u v * (G * columns u fun _ : Unit => x) = columns u fun _ : Unit => x :=
      Hall.eval_matrix_ext fun s => by
        obtain ⟨c, hc⟩ := exists_eval_eq (h s) u (hv s) x
        have hx : (columns u fun _ : Unit => x).map (H.eval s) =
            (columns u v).map (H.eval s) * Matrix.of fun i (_ : Unit) => c i := by
          ext i j
          exact (congrFun hc i).symm
        rw [Matrix.map_mul, Matrix.map_mul, hx, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hGs]
    exact funext fun i => congrFun (congrFun e i) ()
  have hu' : Function.Injective u := Function.LeftInverse.injective (g := p)
    fun x => LinearMap.congr_fun hu x
  refine FormsBasis.of_bijective_linearCombination ⟨fun a b hab => ?_, fun x => ?_⟩
  · have e := congrArg (fun y => G.mulVec (u y)) hab
    simpa only [← columns_mulVec, Matrix.mulVec_mulVec, left, Matrix.one_mulVec] using e
  · exact ⟨G.mulVec (u x), hu' ((columns_mulVec u v _).symm.trans (right x))⟩

end SectionConjecture.LogBound.PlaneAnchor.Regular
