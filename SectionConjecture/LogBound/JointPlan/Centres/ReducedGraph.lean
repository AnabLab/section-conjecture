import SectionConjecture.LogBound.JointPlan.Centres.Restriction

/-!
# The two projections of the reduced moving restriction

Trmark 7–31, poread 23–37, Proof-Bands §7. Reduce the moving lattice
before adjoining the duplicate copy. Recover the two projections by
the integral splitting. The duplicate coordinates are copied literally,
whereas the polynomial coordinates use the nominated frame.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres.Restriction

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet
open MarkedWires

variable {W : FI} {h d R : ℕ} {a : Restriction W h d R} (K : Region)

/-- Reduction on the current band, component by component. -/
def reduce {I : Type} (x : I → ℤ) : Columns I K := fun i => x i

theorem reduce_surjective (I : Type) : Function.Surjective (reduce K (I := I)) := by
  intro x
  choose y hy using fun i => ZMod.intCast_surjective (x i)
  exact ⟨y, funext hy⟩

theorem mv_reduce {I J : Type} [Fintype J] (m : Matrix I J ℤ) (x : J → ℤ) :
    mv m (reduce K x) = reduce K (mv m x) := by
  ext i
  simp [reduce, mv, zsmul_eq_mul]

namespace Basis

open LinearMap
variable (b : a.Basis)

/-- The moving part of the fixed integral diagram. -/
def moving : Matrix W.α (Source a.forgotten h d R) ℤ :=
  toMatrix' (a.U.subtype.comp b.lift.toLinearMap)

/-- The integral left inverse of the moving columns. -/
def project : Matrix (Source a.forgotten h d R) W.α ℤ :=
  toMatrix' (b.lift.symm.toLinearMap.comp b.retraction)

theorem project_moving : b.project * b.moving = 1 := by
  rw [project, moving, ← toMatrix'_comp, ← toMatrix'_id]
  congr 1
  apply LinearMap.ext
  intro y
  change b.lift.symm (b.retraction (b.lift y).val) = y
  rw [b.left, LinearEquiv.symm_apply_apply]

/-- Reduction keeps the kernel and both independent sets of lifts. -/
theorem independent :
    Function.Injective (mv b.moving : Columns (Source a.forgotten h d R) K → Columns W.α K) := by
  intro x y h
  have h' := congrArg (mv b.project) h
  rwa [← mul_mv, ← mul_mv, project_moving, one_mv, one_mv] at h'

/-- The basis of the allowed moving coordinates before taking the
graph. -/
def allowed : AddSubgroup (Columns W.α K) := (mvAdd b.moving).range

def coords : Columns (Source a.forgotten h d R) K ≃+ b.allowed K :=
  by
    unfold allowed
    apply AddMonoidHom.ofInjective
    exact b.independent K

theorem coords_apply (x : Columns (Source a.forgotten h d R) K) :
    (b.coords K x).val = mv b.moving x := rfl

theorem coords_reduce (x : a.U) :
    (b.coords K (reduce K (b.lift.symm x))).val = reduce K x.val := by
  rw [coords_apply, mv_reduce, moving, mv_eq_mulVec, toMatrix'_mulVec]
  change reduce K (b.lift (b.lift.symm x)).val = _
  rw [LinearEquiv.apply_symm_apply]

/-- The reduction depends only on the actual sublattice. -/
theorem mem_allowed (x : Columns W.α K) :
    x ∈ b.allowed K ↔ ∃ y : a.U, reduce K y.val = x := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (b.coords K).surjective ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := reduce_surjective K _ y
    refine ⟨b.lift z, ?_⟩
    have h := b.coords_reduce K (b.lift z)
    rw [LinearEquiv.symm_apply_apply, hy] at h
    exact h.symm
  · rintro ⟨y, rfl⟩
    rw [← b.coords_reduce K y]
    exact Subtype.property _

variable (I X O : FI) (F : ShortTranslations.Frame h K.len)

/-- The falling-factorial expansion followed by the affine change of
frame and the arithmetic twist. -/
def polynomial (d : ℕ) : Columns (Request h d) K ≃+ Ranks.Block h d K.len :=
  (ShortTranslations.fromMonomial (Word K) h d).toAddEquiv.trans (F.act d)

/-- The two simultaneous projections on the reduction of the actual
moving restriction. -/
def ingress : Ingress (systems W h d R I X O) K h d where
  allowed := b.allowed K
  poly :=
    { toFun := fun x => polynomial K F d (fun j => (b.coords K).symm x (.inr (.inl j)))
      map_zero' := by simp; rfl
      map_add' := by
        intro x y
        rw [map_add]
        exact map_add (polynomial K F d) (fun j => (b.coords K).symm x (.inr (.inl j)))
          (fun j => (b.coords K).symm y (.inr (.inl j))) }
  coeff :=
    { toFun := fun x j => (b.coords K).symm x (.inr (.inr j))
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  onto := by
    intro x
    let y := (polynomial K F d).symm x
    let z : Columns (Source a.forgotten h d R) K := Sum.elim 0 (Sum.elim y 0)
    refine ⟨b.coords K z, ?_⟩
    change polynomial K F d (fun j => (b.coords K).symm (b.coords K z) (.inr (.inl j))) = x
    simp only [AddEquiv.symm_apply_apply]
    exact AddEquiv.apply_symm_apply _ _

/-- The two readings of any integral element are the reductions of the
specified projections, through the chosen polynomial frame. -/
theorem ingress_read (x : a.U) (hx : reduce K x.val ∈ (b.ingress K I X O F).allowed) :
    (b.ingress K I X O F).poly ⟨_, hx⟩ =
      polynomial K F d (fun j => (a.read x (.inl j) : Word K)) ∧
    (b.ingress K I X O F).coeff ⟨_, hx⟩ =
      (fun j => (a.read x (.inr j) : Word K)) := by
  have he : (b.coords K).symm ⟨_, hx⟩ = reduce K (b.lift.symm x) := by
    apply (b.coords K).symm_apply_eq.mpr
    exact Subtype.ext (b.coords_reduce K x).symm
  have hr (j) : b.lift.symm x (.inr j) = a.read x j := by
    rw [← b.read (b.lift.symm x) j, LinearEquiv.apply_symm_apply]
  constructor
  · change polynomial K F d (fun j => (b.coords K).symm ⟨_, hx⟩ (.inr (.inl j))) = _
    simp only [he, reduce, hr]
  · change (fun j => (b.coords K).symm ⟨_, hx⟩ (.inr (.inr j))) = _
    simp only [he, reduce, hr]

/-- Adding the copy of D produces the reduction of the same integral
graph at every band. -/
theorem diagonal (x : Columns (Source a.forgotten h d R) K) :
    (b.ingress K I X O F).diagonal (b.coords K x) = mv (b.diagram I X O).matrix x := by
  funext j
  cases j with
  | inl i =>
    change mv b.moving x i = _
    rfl
  | inr z =>
    change (b.coords K).symm (b.coords K x) (.inr (.inr z)) =
      mv (b.diagram I X O).matrix x ((b.diagram I X O).duplicate z)
    rw [AddEquiv.symm_apply_apply, mv_apply, Finset.sum_eq_single (.inr (.inr z))]
    · rw [(b.diagram I X O).diagonal, ite_eq_left rfl, one_smul]
    · intro j _ hj
      rw [(b.diagram I X O).diagonal, ite_eq_right hj, zero_smul]
    · simp

/-- The reduction uses the actual ingress maps. In particular it
retains the D coordinates in the kernel of the polynomial projection. -/
theorem presents : (b.diagram I X O).Presents (b.ingress K I X O F).central F where
  raw x := by
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨y, hy⟩ := (b.coords K).surjective z
      exact ⟨y, by rw [← b.diagonal K I X O F, hy]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, b.diagonal K I X O F y⟩
  polynomial x hx := by
    let t := b.ingress K I X O F
    have h : (⟨_, hx⟩ : t.central.raw) = t.graph (b.coords K x) :=
      Subtype.ext (b.diagonal K I X O F x).symm
    rw [h]
    refine (t.read (b.coords K x)).trans ?_
    change polynomial K F d (fun j => (b.coords K).symm (b.coords K x) (.inr (.inl j))) = _
    simp only [AddEquiv.symm_apply_apply]
    rfl

variable (band : ℕ → Region) (frame : ∀ i, ShortTranslations.Frame h (band i).len)

/-- The family at the full sequence of bands, before any thinning. -/
def family : Family (systems W h d R I X O).shape h d where
  band := band
  view i := (b.ingress (band i) I X O (frame i)).central

/-- The uniform diagram used in the simultaneous shift problem. It
continues to present the family on every retained sequence. -/
def integral (w : ℕ → ℕ) :
    (b.family I X O band frame).Integral w a.forgotten R where
  diagram := b.diagram I X O
  frame i := frame (w i)
  presents i := b.presents (band (w i)) I X O (frame (w i))

end Basis
end
end SectionConjecture.LogBound.JointPlan.Centres.Restriction
