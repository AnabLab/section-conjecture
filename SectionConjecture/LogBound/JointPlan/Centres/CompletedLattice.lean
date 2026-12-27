import SectionConjecture.LogBound.JointPlan.Centres.ClearedLattice
import SectionConjecture.LogBound.MarkedCharts.IsogenyDepth
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Arithmetic transport on the completed adjusted lattice

For #2720 and trmark 7–31, 340–346. The arithmetic comparison is integral
over the dyadic integers in the initial frames. It need not come from an
integral Betti comparison. Flatness lets us impose the equations and the
column divisibility condition directly on the completed source.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.ClearedLattice

section Semiring

variable {R : Type*} [CommSemiring R] (A : Type*) [Semiring A] [Algebra R A]
  {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

private theorem baseChange_map (P : Submodule R M) (f : M →ₗ[R] N) :
    (P.map f).baseChange A = (P.baseChange A).map (f.baseChange A) := by
  rw [← P.span_eq]
  simp only [Submodule.map_span, Submodule.baseChange_span, Set.image_image,
    TensorProduct.mk_apply, LinearMap.baseChange_tmul]

private theorem baseChange_sup (P Q : Submodule R M) :
    (P ⊔ Q).baseChange A = P.baseChange A ⊔ Q.baseChange A := by
  rw [← P.span_eq, ← Q.span_eq, ← Submodule.span_union, Submodule.baseChange_span,
    Set.image_union, Submodule.span_union, Submodule.baseChange_span, Submodule.baseChange_span]

end Semiring

section Flat

variable {R : Type*} [CommRing R] (A : Type*) [CommRing A] [Algebra R A] [Module.Flat R A]
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private theorem baseChange_ker (f : M →ₗ[R] N) :
    f.ker.baseChange A = (f.baseChange A).ker :=
  (Module.Flat.ker_lTensor_eq A A f).symm

private theorem baseChange_comap (P : Submodule R N) (f : M →ₗ[R] N) :
    (P.comap f).baseChange A = (P.baseChange A).comap (f.baseChange A) := by
  rw [← P.ker_mkQ, ← LinearMap.ker_comp, baseChange_ker, LinearMap.baseChange_comp,
    LinearMap.ker_comp, baseChange_ker]

end Flat

variable {M Q V M' Q' V' : Type}
  [AddCommGroup M] [AddCommGroup Q] [AddCommGroup V]
  [AddCommGroup M'] [AddCommGroup Q'] [AddCommGroup V']

open TensorProduct

section Completion

variable (A : Type) [CommRing A] [Module.Flat ℤ A]
  (p : M →ₗ[ℤ] Q) (c : M →ₗ[ℤ] V) (m n : ℕ)

/-- When the columns extend to the ambient group, the original equations and
divisibility condition still describe the lattice after flat base change. -/
theorem mem_model_baseChange (x : A ⊗[ℤ] M) :
    x ∈ (model p (c.comp p.ker.subtype) m n).baseChange A ↔
      ∃ u : A ⊗[ℤ] M, p.baseChange A u = 0 ∧
      ∃ y : A ⊗[ℤ] V, c.baseChange A u = (m : ℤ) • y ∧
      ∃ z : A ⊗[ℤ] M, u + ((m * n : ℕ) : ℤ) • z = x := by
  rw [model, baseChange_sup, baseChange_map, baseChange_comap, LinearMap.baseChange_comp]
  simp only [times, baseChange_map, Submodule.baseChange_top, LinearMap.baseChange_smul,
    LinearMap.baseChange_id]
  constructor
  · intro hx
    obtain ⟨_, ⟨k, hk, rfl⟩, _, ⟨z, -, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y, -, hy⟩ := hk
    refine ⟨p.ker.subtype.baseChange A k, ?_, y, hy.symm, z, rfl⟩
    rw [← LinearMap.mem_ker, ← baseChange_ker]
    exact ⟨k, rfl⟩
  · rintro ⟨u, hu, y, hy, z, hz⟩
    have hu' : u ∈ p.ker.baseChange A := by rw [baseChange_ker]; exact hu
    obtain ⟨k, rfl⟩ := hu'
    exact Submodule.mem_sup.mpr
      ⟨_, ⟨k, ⟨y, trivial, hy.symm⟩, rfl⟩, _, ⟨z, trivial, rfl⟩, hz⟩

/-- A route on the original completed lattices. Only the restriction of
the columns to the solution space has to intertwine the two actions. -/
structure CompletedRoute (p' : M' →ₗ[ℤ] Q') (c' : M' →ₗ[ℤ] V') where
  move : A ⊗[ℤ] M ≃ₗ[A] A ⊗[ℤ] M'
  out : A ⊗[ℤ] V ≃ₗ[A] A ⊗[ℤ] V'
  ker : ∀ x, p'.baseChange A (move x) = 0 ↔ p.baseChange A x = 0
  read : ∀ x, p.baseChange A x = 0 → c'.baseChange A (move x) = out (c.baseChange A x)

variable {A p c} {p' : M' →ₗ[ℤ] Q'} {c' : M' →ₗ[ℤ] V'}
  (r : CompletedRoute A p c p' c')

/-- It suffices to transport the graph. The output map at the target
can be pulled back even when the restricted readout is not surjective. -/
def CompletedRoute.of_graph (e : A ⊗[ℤ] M ≃ₗ[A] A ⊗[ℤ] M')
    (v : A ⊗[ℤ] V ≃ₗ[A] A ⊗[ℤ] V')
    (h : ∀ x y, (p'.baseChange A (e x) = 0 ∧ c'.baseChange A (e x) = v y) ↔
      (p.baseChange A x = 0 ∧ c.baseChange A x = y)) :
    CompletedRoute A p c p' c' where
  move := e
  out := v
  ker x := ⟨fun hx => ((h x _).mp ⟨hx, (v.apply_symm_apply _).symm⟩).1,
    fun hx => ((h x _).mpr ⟨hx, rfl⟩).1⟩
  read x hx := ((h x _).mpr ⟨hx, rfl⟩).2

/-- The completed change of coordinates carries the entire adjusted model
onto the target one, including its multiple of the original lattice. -/
theorem CompletedRoute.map_model :
    ((model p (c.comp p.ker.subtype) m n).baseChange A).map r.move.toLinearMap =
      (model p' (c'.comp p'.ker.subtype) m n).baseChange A := by
  ext x
  rw [Submodule.mem_map_equiv, mem_model_baseChange, mem_model_baseChange]
  constructor
  · rintro ⟨u, hu, y, hy, z, hz⟩
    refine ⟨r.move u, (r.ker _).mpr hu, r.out y, ?_, r.move z, ?_⟩
    · rw [r.read u hu, hy, map_zsmul]
    · rw [← map_zsmul, ← map_add, hz, r.move.apply_symm_apply]
  · rintro ⟨u, hu, y, hy, z, hz⟩
    have hk : p.baseChange A (r.move.symm u) = 0 :=
      (r.ker _).mp (by rw [r.move.apply_symm_apply, hu])
    refine ⟨r.move.symm u, hk, r.out.symm y, r.out.injective ?_, r.move.symm z, ?_⟩
    · rw [← r.read _ hk, r.move.apply_symm_apply, hy, map_zsmul, r.out.apply_symm_apply]
    · rw [← map_zsmul, ← map_add, hz]

/-- Restriction to the completed adjusted lattices. -/
def CompletedRoute.adjust :
    (model p (c.comp p.ker.subtype) m n).baseChange A ≃ₗ[A]
      (model p' (c'.comp p'.ker.subtype) m n).baseChange A :=
  r.move.ofSubmodules _ _ (r.map_model m n)

end Completion

open Module Matrix

section Matrices

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X Y : Type} [AddCommMonoid X] [AddCommMonoid Y] [Module ℤ_[2] X] [Module ℤ_[2] Y]

/-- Matrix of a completed transport in the two endpoint frames. -/
def frameGL (a : Basis I ℤ_[2] X) (b : Basis I ℤ_[2] Y) (e : X ≃ₗ[ℤ_[2]] Y) :
    GL I ℤ_[2] where
  val := LinearMap.toMatrix a b e.toLinearMap
  inv := LinearMap.toMatrix b a e.symm.toLinearMap
  val_inv := by rw [← LinearMap.toMatrix_comp, e.comp_symm, LinearMap.toMatrix_id]
  inv_val := by rw [← LinearMap.toMatrix_comp, e.symm_comp, LinearMap.toMatrix_id]

private theorem frame_square (a : Basis I ℤ_[2] X) (b : Basis I ℤ_[2] Y)
    {U : Submodule ℤ_[2] X} {W : Submodule ℤ_[2] Y}
    (s : Basis J ℤ_[2] U) (t : Basis J ℤ_[2] W)
    (e : X ≃ₗ[ℤ_[2]] Y) (g : U ≃ₗ[ℤ_[2]] W) (h : ∀ x : U, (g x).val = e x.val) :
    (frameGL a b e).val * LinearMap.toMatrix s a U.subtype =
      LinearMap.toMatrix t b W.subtype * (frameGL s t g).val := by
  have comm : e.toLinearMap.comp U.subtype = W.subtype.comp g.toLinearMap :=
    LinearMap.ext fun x => (h x).symm
  change LinearMap.toMatrix a b e.toLinearMap * _ = _ * LinearMap.toMatrix s t g.toLinearMap
  rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, comm]

end Matrices

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {p : M →ₗ[ℤ] Q} {c : M →ₗ[ℤ] V} {p' : M' →ₗ[ℤ] Q'} {c' : M' →ₗ[ℤ] V'}

/-- Congruence in the original dyadic frames controls the adjusted frames
at a loss of at most the valuation of the common multiple. The transports
need not descend to equivalences over the integers. -/
theorem CompletedRoute.change_level (r s : CompletedRoute ℤ_[2] p c p' c')
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a : Basis I ℤ_[2] (ℤ_[2] ⊗[ℤ] M)) (b : Basis I ℤ_[2] (ℤ_[2] ⊗[ℤ] M'))
    (u : Basis J ℤ_[2] ((model p (c.comp p.ker.subtype) m n).baseChange ℤ_[2]))
    (v : Basis J ℤ_[2] ((model p' (c'.comp p'.ker.subtype) m n).baseChange ℤ_[2]))
    (l : ℕ)
    (eq : GeneralLinearGroup.map (PadicInt.toZModPow (l + (↑(m * n) : ℤ_[2]).valuation))
        (frameGL a b r.move) =
      GeneralLinearGroup.map (PadicInt.toZModPow (l + (↑(m * n) : ℤ_[2]).valuation))
        (frameGL a b s.move)) :
    GeneralLinearGroup.map (PadicInt.toZModPow l) (frameGL u v (r.adjust m n)) =
      GeneralLinearGroup.map (PadicInt.toZModPow l) (frameGL u v (s.adjust m n)) := by
  let U := (model p (c.comp p.ker.subtype) m n).baseChange ℤ_[2]
  let W := (model p' (c'.comp p'.ker.subtype) m n).baseChange ℤ_[2]
  let d : ℤ_[2] := ↑(m * n)
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hm hn).ne'
  have mem (x : ℤ_[2] ⊗[ℤ] M') : d • x ∈ W := by
    rw [mem_model_baseChange]
    refine ⟨0, map_zero _, 0, by simp, x, ?_⟩
    rw [zero_add, ← Int.cast_smul_eq_zsmul ℤ_[2], Int.cast_natCast]
  let q := (d • (LinearMap.id : (ℤ_[2] ⊗[ℤ] M') →ₗ[ℤ_[2]] (ℤ_[2] ⊗[ℤ] M'))).codRestrict W mem
  have clear : LinearMap.toMatrix b v q * LinearMap.toMatrix v b W.subtype =
      d • (1 : Matrix J J ℤ_[2]) := by
    have h : q.comp W.subtype = d • LinearMap.id := LinearMap.ext fun _ => Subtype.ext rfl
    rw [← LinearMap.toMatrix_comp, h, map_smul, LinearMap.toMatrix_id]
  exact MarkedCharts.LevelTorsors.change_level l d hd (LinearMap.toMatrix u a U.subtype)
    _ _ clear _ _ _ _ (frame_square a b u v r.move (r.adjust m n) (fun _ => rfl))
    (frame_square a b u v s.move (s.adjust m n) (fun _ => rfl)) eq

end SectionConjecture.LogBound.JointPlan.Centres.ClearedLattice
