import SectionConjecture.LogBound.JointPlan.Centres.CompletedLattice

/-!
# Arithmetic action on the graph of the marked restriction

For #2720 and trmark 7–31. First compare the cleared and marked readouts
on the completed lattice, cancelling the possibly even factor by flatness.
Only then pass to the digit rings. At each depth the relation is the
simultaneous image of the restriction and the readout.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.ClearedLattice

open TensorProduct

section Graph

variable {P Q V : Type} [AddCommGroup P] [AddCommGroup Q] [AddCommGroup V]

/-- Graph of the marked restriction after extension of scalars. A witness
is a vector of the actual restricted module, before adding any duplicates. -/
def readGraph (A : Type) [CommRing A] {U : Submodule ℤ P} (f : U →ₗ[ℤ] V)
    (x : A ⊗[ℤ] P) (y : A ⊗[ℤ] V) : Prop :=
  ∃ z : A ⊗[ℤ] U, U.subtype.baseChange A z = x ∧ f.baseChange A z = y

variable (A : Type) [CommRing A] [Module.Flat ℤ A] [Module.IsTorsionFree ℤ V]

/-- Express the completed graph by equations on the ambient coordinates.
The factor is cancelled on the torsion-free output, before reduction. -/
theorem readGraph_iff (q : P →ₗ[ℤ] Q) (c : P →ₗ[ℤ] V) {U : Submodule ℤ P}
    (f : U →ₗ[ℤ] V) (hu : U = q.ker) {m : ℕ} (hm : 0 < m)
    (hc : ∀ z : U, (m : ℤ) • f z = c z.val) (x : A ⊗[ℤ] P) (y : A ⊗[ℤ] V) :
    readGraph A f x y ↔ q.baseChange A x = 0 ∧ c.baseChange A x = (m : ℤ) • y := by
  have kernel : U.baseChange A = (q.baseChange A).ker := by
    rw [hu]
    exact (Module.Flat.ker_lTensor_eq A A q).symm
  have eq : (m : ℤ) • f = c.comp U.subtype := LinearMap.ext hc
  have ext := congrArg (LinearMap.baseChange A) eq
  rw [LinearMap.baseChange_smul, LinearMap.baseChange_comp] at ext
  have agree (z) : (m : ℤ) • f.baseChange A z = c.baseChange A (U.subtype.baseChange A z) :=
    LinearMap.congr_fun ext z
  constructor
  · rintro ⟨z, rfl, rfl⟩
    refine ⟨?_, (agree z).symm⟩
    rw [← LinearMap.mem_ker, ← kernel]
    exact ⟨z, rfl⟩
  · rintro ⟨hx, hy⟩
    have mem : x ∈ U.baseChange A := by rw [kernel]; exact hx
    obtain ⟨z, rfl⟩ := mem
    have inj : Function.Injective
        (((m : ℤ) • (LinearMap.id : V →ₗ[ℤ] V)).baseChange A) :=
      Module.Flat.lTensor_preserves_injective_linearMap (M := A)
        ((m : ℤ) • LinearMap.id) (smul_right_injective V (show (m : ℤ) ≠ 0 by exact_mod_cast hm.ne'))
    rw [LinearMap.baseChange_smul, LinearMap.baseChange_id] at inj
    exact ⟨z, rfl, inj ((agree z).trans hy)⟩

end Graph

variable {M Q V P : Type} [AddCommGroup M] [AddCommGroup Q] [AddCommGroup V] [AddCommGroup P]
  {A : Type} [CommRing A] [Module.Flat ℤ A] {p : M →ₗ[ℤ] Q} {c : M →ₗ[ℤ] V}
  (r : CompletedRoute A p c p c) {m n : ℕ}

private def markedFrame (A : Type) [CommRing A] [Module.Flat ℤ A] {N : Submodule ℤ M}
    (e : P ≃ₗ[ℤ] N) : (A ⊗[ℤ] P) ≃ₗ[A] N.baseChange A :=
  (e.baseChange ℤ A _ _).trans (Submodule.toBaseChange.toLinearEquiv A N)

/-- Transport in the chosen integral marking of the adjusted lattice. -/
def CompletedRoute.marked (e : P ≃ₗ[ℤ] model p (c.comp p.ker.subtype) m n) :
    (A ⊗[ℤ] P) ≃ₗ[A] (A ⊗[ℤ] P) :=
  ((markedFrame A e).trans (r.adjust m n)).trans (markedFrame A e).symm

theorem CompletedRoute.marked_val (e : P ≃ₗ[ℤ] model p (c.comp p.ker.subtype) m n)
    (x : A ⊗[ℤ] P) :
    let i := (model p (c.comp p.ker.subtype) m n).subtype.comp e.toLinearMap
    i.baseChange A (r.marked e x) = r.move (i.baseChange A x) := by
  intro i
  dsimp only [i]
  rw [LinearMap.baseChange_comp]
  change (markedFrame A e (r.marked e x)).val =
    ((r.adjust m n) (markedFrame A e x)).val
  exact congrArg Subtype.val ((markedFrame A e).apply_symm_apply _)

/-- The actions on the adjusted marking and the prescribed output preserve
the actual graph. No equivariance of the ambient extension is assumed. -/
theorem CompletedRoute.marked_graph [Module.IsTorsionFree ℤ V]
    (e : P ≃ₗ[ℤ] model p (c.comp p.ker.subtype) m n) {U : Submodule ℤ P}
    (f : U →ₗ[ℤ] V) (hm : 0 < m)
    (hu : U = ((p.comp (model p (c.comp p.ker.subtype) m n).subtype).comp
      e.toLinearMap).ker)
    (hc : ∀ z : U, (m : ℤ) • f z = c (e z.val).val)
    (x : A ⊗[ℤ] P) (y : A ⊗[ℤ] V) :
    readGraph A f (r.marked e x) (r.out y) ↔ readGraph A f x y := by
  let i := (model p (c.comp p.ker.subtype) m n).subtype.comp e.toLinearMap
  have eq := readGraph_iff A (p.comp i) (c.comp i) f hu hm hc
  rw [eq, eq, LinearMap.baseChange_comp (f := i) (g := p),
    LinearMap.baseChange_comp (f := i) (g := c)]
  have move : i.baseChange A (r.marked e x) = r.move (i.baseChange A x) := r.marked_val e x
  simp only [LinearMap.comp_apply, move, r.ker]
  apply and_congr_right
  intro hx
  rw [r.read _ hx, ← map_zsmul, r.out.injective.eq_iff]

/-- In the coordinates of an adapted basis it suffices to know the image
of the restricted submodule and the agreement on its original vectors.
These are the two conclusions of the integral marking construction. -/
theorem CompletedRoute.basis_graph [Module.IsTorsionFree ℤ V]
    {J : Type} [Fintype J] (b : Module.Basis J ℤ (model p (c.comp p.ker.subtype) m n))
    {U : Submodule ℤ (J → ℤ)} (f : U →ₗ[ℤ] V) (hm : 0 < m)
    (hu : U = (p.comp (model p (c.comp p.ker.subtype) m n).subtype).ker.map
      b.equivFun.toLinearMap)
    (hc : ∀ z : (p.comp (model p (c.comp p.ker.subtype) m n).subtype).ker,
      ∃ w : U, w.val = b.equivFun z.val ∧ (m : ℤ) • f w = c z.val.val)
    (x : A ⊗[ℤ] (J → ℤ)) (y : A ⊗[ℤ] V) :
    readGraph A f (r.marked b.equivFun.symm x) (r.out y) ↔ readGraph A f x y := by
  apply r.marked_graph b.equivFun.symm f hm
  · rw [hu]
    ext z
    rw [Submodule.mem_map_equiv]
    rfl
  · intro w
    have mem (z : J → ℤ) : z ∈ U ↔ b.equivFun.symm z ∈
        (p.comp (model p (c.comp p.ker.subtype) m n).subtype).ker := by
      rw [hu, Submodule.mem_map_equiv]
    obtain ⟨w', hw', h⟩ := hc ⟨_, (mem _).mp w.property⟩
    have he : w' = w := Subtype.ext (hw'.trans (b.equivFun.apply_symm_apply w.val))
    rw [he] at h
    exact h

section Reduction

variable {R : Type} [CommRing R] (B : Type) [CommRing B] [Algebra R B]
  {S X Y : Type} [AddCommGroup S] [Module R S] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y]

private theorem lift_graph (i : S →ₗ[R] X) (f : S →ₗ[R] Y)
    (e : X ≃ₗ[R] X) (g : Y ≃ₗ[R] Y)
    (h : ∀ z, ∃ w, i w = e (i z) ∧ f w = g (f z)) (z : B ⊗[R] S) :
    ∃ w, i.baseChange B w = e.baseChange R B _ _ (i.baseChange B z) ∧
      f.baseChange B w = g.baseChange R B _ _ (f.baseChange B z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b z =>
    obtain ⟨w, hi, hf⟩ := h z
    exact ⟨b ⊗ₜ w, by simp only [LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul, hi, hf,
      and_self]⟩
  | add x y hx hy =>
    obtain ⟨v, hv, hv'⟩ := hx
    obtain ⟨w, hw, hw'⟩ := hy
    exact ⟨v + w, by simp only [map_add, hv, hw, hv', hw', and_self]⟩

/-- Transport the graph through a further change of scalars, for instance
reduction from the dyadic integers to a digit ring. No flatness of the
second algebra is required. Both sides are images of the restricted
module. The proof does not recompute the kernels after reduction. -/
private theorem graph_tower {U : Submodule ℤ P} (f : U →ₗ[ℤ] V)
    (e : (R ⊗[ℤ] P) ≃ₗ[R] (R ⊗[ℤ] P)) (g : (R ⊗[ℤ] V) ≃ₗ[R] (R ⊗[ℤ] V))
    (h : ∀ x y, readGraph R f (e x) (g y) ↔ readGraph R f x y)
    (x : B ⊗[R] (R ⊗[ℤ] P)) (y : B ⊗[R] (R ⊗[ℤ] V)) :
    let i := U.subtype.baseChange R
    let q := f.baseChange R
    (∃ z, i.baseChange B z = e.baseChange R B _ _ x ∧
      q.baseChange B z = g.baseChange R B _ _ y) ↔
    ∃ z, i.baseChange B z = x ∧ q.baseChange B z = y := by
  intro i q
  constructor
  · rintro ⟨z, hi, hq⟩
    have back (v) : ∃ w, i w = e.symm (i v) ∧ q w = g.symm (q v) := by
      apply (h _ _).mp
      rw [e.apply_symm_apply, g.apply_symm_apply]
      exact ⟨v, rfl, rfl⟩
    obtain ⟨w, hw, hw'⟩ := lift_graph B i q e.symm g.symm back z
    rw [hi, LinearEquiv.baseChange_symm, LinearEquiv.symm_apply_apply] at hw
    rw [hq, LinearEquiv.baseChange_symm, LinearEquiv.symm_apply_apply] at hw'
    exact ⟨w, hw, hw'⟩
  · rintro ⟨z, rfl, rfl⟩
    exact lift_graph B i q e g (fun v => (h _ _).mpr ⟨v, rfl, rfl⟩) z

open TensorProduct.AlgebraTensorModule

/-- Read a scalar extension of a completed action in the original coordinates. -/
def reduceAction (e : (R ⊗[ℤ] P) ≃ₗ[R] (R ⊗[ℤ] P)) :
    (B ⊗[ℤ] P) ≃ₗ[B] (B ⊗[ℤ] P) :=
  let k := cancelBaseChange ℤ R B B P
  (k.symm.trans (e.baseChange R B _ _)).trans k

private theorem tower_iff {U : Submodule ℤ P} (f : U →ₗ[ℤ] V)
    (x : B ⊗[R] (R ⊗[ℤ] P)) (y : B ⊗[R] (R ⊗[ℤ] V)) :
    (∃ z, (U.subtype.baseChange R).baseChange B z = x ∧
      (f.baseChange R).baseChange B z = y) ↔
    readGraph B f (cancelBaseChange ℤ R B B P x) (cancelBaseChange ℤ R B B V y) := by
  rw [LinearMap.baseChange_baseChange, LinearMap.baseChange_baseChange]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨cancelBaseChange ℤ R B B U z, hz⟩
  · rintro ⟨w, hw⟩
    obtain ⟨z, rfl⟩ := (cancelBaseChange ℤ R B B U).surjective w
    exact ⟨z, hw⟩

/-- Invariance of the completed graph descends to every further algebra,
including a digit ring with its reduction map. There is no cancellation
of the adjustment factor in the digit ring. -/
theorem readGraph.reduce {U : Submodule ℤ P} (f : U →ₗ[ℤ] V)
    (e : (R ⊗[ℤ] P) ≃ₗ[R] (R ⊗[ℤ] P)) (g : (R ⊗[ℤ] V) ≃ₗ[R] (R ⊗[ℤ] V))
    (h : ∀ x y, readGraph R f (e x) (g y) ↔ readGraph R f x y)
    (x : B ⊗[ℤ] P) (y : B ⊗[ℤ] V) :
    readGraph B f (reduceAction B e x) (reduceAction B g y) ↔ readGraph B f x y := by
  have ht := graph_tower B f e g h ((cancelBaseChange ℤ R B B P).symm x)
    ((cancelBaseChange ℤ R B B V).symm y)
  dsimp only at ht
  rw [tower_iff, tower_iff, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at ht
  exact ht

end Reduction

/-- In particular the same two marking identities give the graph
comparison at each finite depth, including when the adjustment is even. -/
theorem CompletedRoute.basis_graph_level [Module.IsTorsionFree ℤ V]
    (s : CompletedRoute ℤ_[2] p c p c) {J : Type} [Fintype J]
    (b : Module.Basis J ℤ (model p (c.comp p.ker.subtype) m n))
    {U : Submodule ℤ (J → ℤ)} (f : U →ₗ[ℤ] V) (hm : 0 < m)
    (hu : U = (p.comp (model p (c.comp p.ker.subtype) m n).subtype).ker.map
      b.equivFun.toLinearMap)
    (hc : ∀ z : (p.comp (model p (c.comp p.ker.subtype) m n).subtype).ker,
      ∃ w : U, w.val = b.equivFun z.val ∧ (m : ℤ) • f w = c z.val.val)
    (l : ℕ) (x : ZMod (2 ^ l) ⊗[ℤ] (J → ℤ)) (y : ZMod (2 ^ l) ⊗[ℤ] V) :
    let _ := (PadicInt.toZModPow (p := 2) l).toAlgebra
    readGraph (ZMod (2 ^ l)) f (reduceAction (ZMod (2 ^ l)) (s.marked b.equivFun.symm) x)
        (reduceAction (ZMod (2 ^ l)) s.out y) ↔
      readGraph (ZMod (2 ^ l)) f x y := by
  let _ := (PadicInt.toZModPow (p := 2) l).toAlgebra
  exact readGraph.reduce (ZMod (2 ^ l)) f _ _ (s.basis_graph b f hm hu hc) x y

end SectionConjecture.LogBound.JointPlan.Centres.ClearedLattice
