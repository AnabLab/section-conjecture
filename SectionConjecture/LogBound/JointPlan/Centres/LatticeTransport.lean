import SectionConjecture.LogBound.JointPlan.Centres.ClearedLattice
import SectionConjecture.LogBound.MarkedCharts.IsogenyDepth

/-!
# Transport on the adjusted moving lattice

Trmark 7–31 and 340–346, and Proof-RankTable, “Legitimacy of the lattice choice”.
Use the same two clearing factors at both ends of a route. The transport
of the whole lattice need only respect the restriction and its readout.
The comparison in the supplied endpoint bases loses at most the valuation
of the product of the two factors. All clearing takes place before reduction.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.ClearedLattice

variable {M Q V M' Q' V' : Type}
  [AddCommGroup M] [AddCommGroup Q] [AddCommGroup V]
  [AddCommGroup M'] [AddCommGroup Q'] [AddCommGroup V']

private theorem map_times_top (e : M ≃ₗ[ℤ] M') (d : ℕ) :
    (times d ⊤).map e.toLinearMap = times d ⊤ := by
  have h : e.toLinearMap.comp ((d : ℤ) • LinearMap.id) =
      ((d : ℤ) • LinearMap.id).comp e.toLinearMap := by
    ext x
    exact map_smul e (d : ℤ) x
  rw [times, times, ← Submodule.map_comp, h, Submodule.map_comp,
    ← LinearMap.range_eq_map, e.range]

variable (p : M →ₗ[ℤ] Q) (f : p.ker →ₗ[ℤ] V)
  (p' : M' →ₗ[ℤ] Q') (f' : p'.ker →ₗ[ℤ] V')
  (e : M ≃ₗ[ℤ] M') (v : V ≃ₗ[ℤ] V')
  (hk : ∀ x, e x ∈ p'.ker ↔ x ∈ p.ker)
  (hf : ∀ x : p.ker, f' ⟨e x.val, (hk x.val).mpr x.property⟩ = v (f x))
  (m n : ℕ)

include hk hf in
/-- Transport preserves both summands of the adjusted lattice. The readout
on the restriction can change by any integral equivalence of the outputs. -/
theorem map_model_of_compatible :
    (model p f m n).map e.toLinearMap = model p' f' m n := by
  rw [model, model, Submodule.map_sup, map_times_top]
  refine congrArg (· ⊔ times (m * n) (⊤ : Submodule ℤ M')) ?_
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨⟨e x.val, (hk x.val).mpr x.property⟩, ?_, rfl⟩
    change f' ⟨e x.val, (hk x.val).mpr x.property⟩ ∈ times m ⊤
    rw [hf, ← map_times_top v m]
    exact ⟨f x, hx, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hker : e.symm y.val ∈ p.ker := by
      rw [← hk, e.apply_symm_apply]
      exact y.property
    let x : p.ker := ⟨e.symm y.val, hker⟩
    have hxy : (⟨e x.val, (hk x.val).mpr x.property⟩ : p'.ker) = y :=
      Subtype.ext (e.apply_symm_apply y.val)
    have hx : v (f x) ∈ times m ⊤ := by
      rw [← hf, hxy]
      exact hy
    rw [← map_times_top v m, Submodule.mem_map_equiv, v.symm_apply_apply] at hx
    exact ⟨x.val, ⟨x, hx, rfl⟩, e.apply_symm_apply y.val⟩

include hk hf in
/-- The adjusted lattice test is independent of the endpoint used to read it. -/
theorem mem_model_transport_iff (x : M) :
    e x ∈ model p' f' m n ↔ x ∈ model p f m n := by
  rw [← map_model_of_compatible p f p' f' e v hk hf m n,
    Submodule.mem_map_equiv, e.symm_apply_apply]

open Matrix Module

section Matrices

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  [DecidableEq I] [DecidableEq J]
  {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

/-- Coordinates of an integral map over the dyadic integers, in the supplied bases. -/
def dyadicMatrix (a : Basis I ℤ M) (b : Basis J ℤ N) (g : M →ₗ[ℤ] N) : Matrix J I ℤ_[2] :=
  (LinearMap.toMatrix a b g).map (Int.castRingHom ℤ_[2])

private theorem dyadicMatrix_comp (a : Basis I ℤ M) (b : Basis J ℤ N) (c : Basis L ℤ P)
    (g : N →ₗ[ℤ] P) (h : M →ₗ[ℤ] N) :
    dyadicMatrix a c (g.comp h) = dyadicMatrix b c g * dyadicMatrix a b h := by
  rw [dyadicMatrix, LinearMap.toMatrix_comp a b c, Matrix.map_mul]
  rfl

private theorem dyadicMatrix_id (a : Basis I ℤ M) :
    dyadicMatrix a a LinearMap.id = 1 := by
  rw [dyadicMatrix, LinearMap.toMatrix_id]
  exact Matrix.map_one _ (map_zero _) (map_one _)

/-- A transport between two framed integral lattices, in dyadic coordinates. -/
def dyadicTransport (a : Basis I ℤ M) (b : Basis I ℤ N) (e : M ≃ₗ[ℤ] N) :
    GL I ℤ_[2] where
  val := dyadicMatrix a b e.toLinearMap
  inv := dyadicMatrix b a e.symm.toLinearMap
  val_inv := by rw [← dyadicMatrix_comp, e.comp_symm, dyadicMatrix_id]
  inv_val := by rw [← dyadicMatrix_comp, e.symm_comp, dyadicMatrix_id]

private theorem transport_square (a : Basis I ℤ M) (b : Basis I ℤ N)
    {U : Submodule ℤ M} {W : Submodule ℤ N} (s : Basis J ℤ U) (t : Basis J ℤ W)
    (e : M ≃ₗ[ℤ] N) (g : U ≃ₗ[ℤ] W) (h : ∀ x : U, (g x).val = e x.val) :
    (dyadicTransport a b e).val * dyadicMatrix s a U.subtype =
      dyadicMatrix t b W.subtype * (dyadicTransport s t g).val := by
  have comm : e.toLinearMap.comp U.subtype = W.subtype.comp g.toLinearMap :=
    LinearMap.ext fun x => (h x).symm
  change dyadicMatrix a b e.toLinearMap * _ = _ * dyadicMatrix s t g.toLinearMap
  rw [← dyadicMatrix_comp, ← dyadicMatrix_comp, comm]

end Matrices

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {M Q V : Type} [AddCommGroup M] [AddCommGroup Q] [AddCommGroup V]

/-- Multiplication by the common denominator lands in the adjusted lattice. -/
def clearMap (p : M →ₗ[ℤ] Q) (f : p.ker →ₗ[ℤ] V) (m n : ℕ) :
    M →ₗ[ℤ] model p f m n :=
  ((↑(m * n) : ℤ) • (LinearMap.id : M →ₗ[ℤ] M)).codRestrict _ fun x =>
    Submodule.mem_sup_right ⟨x, trivial, rfl⟩

/-- Composing inclusion with the reverse comparison clears both factors. -/
theorem clear_matrix {p : M →ₗ[ℤ] Q} {f : p.ker →ₗ[ℤ] V} {m n : ℕ}
    (b : Basis I ℤ M) (t : Basis J ℤ (model p f m n)) :
    dyadicMatrix b t (clearMap p f m n) * dyadicMatrix t b (model p f m n).subtype =
      ((m * n : ℕ) : ℤ_[2]) • (1 : Matrix J J ℤ_[2]) := by
  have eq : (clearMap p f m n).comp (model p f m n).subtype =
      ((↑(m * n) : ℤ) • LinearMap.id) := by
    exact LinearMap.ext fun x => Subtype.ext rfl
  rw [← dyadicMatrix_comp, eq, dyadicMatrix, map_smul, LinearMap.toMatrix_id]
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
  split <;> simp

variable {M' Q' V' : Type} [AddCommGroup M'] [AddCommGroup Q'] [AddCommGroup V']
    {p : M →ₗ[ℤ] Q} {f : p.ker →ₗ[ℤ] V}
    {p' : M' →ₗ[ℤ] Q'} {f' : p'.ker →ₗ[ℤ] V'}

/-- A route identifies the original integral lattices, their restrictions
and the read maps in the given output lattices. -/
structure Route (p : M →ₗ[ℤ] Q) (f : p.ker →ₗ[ℤ] V)
    (p' : M' →ₗ[ℤ] Q') (f' : p'.ker →ₗ[ℤ] V') where
  move : M ≃ₗ[ℤ] M'
  output : V ≃ₗ[ℤ] V'
  ker (x) : move x ∈ p'.ker ↔ x ∈ p.ker
  read (x : p.ker) : f' ⟨move x.val, (ker x.val).mpr x.property⟩ = output (f x)

/-- Use the original route on the adjusted sum, before any central restriction. -/
def Route.adjust (r : Route p f p' f') (m n : ℕ) :
    model p f m n ≃ₗ[ℤ] model p' f' m n :=
  r.move.ofSubmodules _ _ (map_model_of_compatible p f p' f' r.move r.output r.ker r.read m n)

/-- The adjusted transport has the same underlying map on lattice elements. -/
@[simp] theorem Route.adjust_apply (r : Route p f p' f') (m n : ℕ) (x : model p f m n) :
    (r.adjust m n x).val = r.move x.val := rfl

/-- The constant route, including the given readout. -/
def Route.refl (p : M →ₗ[ℤ] Q) (f : p.ker →ₗ[ℤ] V) : Route p f p f where
  move := LinearEquiv.refl ℤ M
  output := LinearEquiv.refl ℤ V
  ker _ := Iff.rfl
  read _ := rfl

/-- The constant route acts trivially on the adjusted lattice. -/
@[simp] theorem Route.adjust_refl (m n : ℕ) :
    (Route.refl p f).adjust m n = LinearEquiv.refl ℤ (model p f m n) :=
  LinearEquiv.ext fun _ => Subtype.ext rfl

section Composition

variable {M'' Q'' V'' : Type} [AddCommGroup M''] [AddCommGroup Q''] [AddCommGroup V'']
    {p'' : M'' →ₗ[ℤ] Q''} {f'' : p''.ker →ₗ[ℤ] V''}

/-- Concatenate at the same intermediate lattice and readout. -/
def Route.trans (r : Route p f p' f') (s : Route p' f' p'' f'') : Route p f p'' f'' where
  move := r.move.trans s.move
  output := r.output.trans s.output
  ker x := (s.ker (r.move x)).trans (r.ker x)
  read x := (s.read ⟨r.move x.val, (r.ker x.val).mpr x.property⟩).trans
    (congrArg s.output (r.read x))

/-- Adjusting the lattice is compatible with concatenating routes. -/
theorem Route.adjust_trans (r : Route p f p' f') (s : Route p' f' p'' f'') (m n : ℕ) :
    (r.trans s).adjust m n = (r.adjust m n).trans (s.adjust m n) :=
  LinearEquiv.ext fun _ => Subtype.ext rfl

end Composition

/-- The higher marking on the original lattice determines transport on
the adjusted sum. The two endpoints may use different bases. The denominator
can be even, since we clear it before reducing the two matrices. -/
theorem Route.change_level (r s : Route p f p' f') {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a : Basis I ℤ M) (b : Basis I ℤ M')
    (u : Basis J ℤ (model p f m n)) (v : Basis J ℤ (model p' f' m n))
    (l : ℕ)
    (eq : GeneralLinearGroup.map (PadicInt.toZModPow (l + (↑(m * n) : ℤ_[2]).valuation))
        (dyadicTransport a b r.move) =
      GeneralLinearGroup.map (PadicInt.toZModPow (l + (↑(m * n) : ℤ_[2]).valuation))
        (dyadicTransport a b s.move)) :
    GeneralLinearGroup.map (PadicInt.toZModPow l) (dyadicTransport u v (r.adjust m n)) =
      GeneralLinearGroup.map (PadicInt.toZModPow l) (dyadicTransport u v (s.adjust m n)) := by
  have hd : (↑(m * n) : ℤ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hm hn).ne'
  exact MarkedCharts.LevelTorsors.change_level l _ hd
    (dyadicMatrix u a (model p f m n).subtype) _ _ (clear_matrix b v)
    _ _ _ _ (transport_square a b u v r.move (r.adjust m n) (fun _ => rfl))
    (transport_square a b u v s.move (s.adjust m n) (fun _ => rfl)) eq

end SectionConjecture.LogBound.JointPlan.Centres.ClearedLattice
