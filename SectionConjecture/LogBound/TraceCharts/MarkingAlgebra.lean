import Mathlib.RingTheory.PiTensorProduct
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Flat.EquationalCriterion
import OAI.NumberTheory.Transcendence.AffineSol

/-!
# The algebra of joint markings

Part of the étale cover of the window index (#2120). The markings
at the named vertices are solutions of finite étale algebras `A i`
over the cover ring `E` of the base. A joint marking is one
solution of each `A i` above the same solution of `E`. Its algebra
is the tensor product `⨂[E] i, A i`. Over `E` it is finite étale
(`etale`, through `projective`); if the `A i` are free, it is free
of rank `∏ i, rank (A i)`. Its solutions over `u : E →+* L`
are the families of solutions of the `A i`. Over a base `R` below
`E`, a solution is a solution of `E` and a family above it.

Solutions are also determined by their values on the elements of
a basis, which gives the coordinates of the graph cover.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section
open PiTensorProduct Module OAI.NumberTheory.Transcendence
open scoped TensorProduct

namespace MarkingAlgebra

section Lift

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
  {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]
  {S : Type*} [CommRing S] [Algebra R S]

/-- The product of a family of algebra maps into a commutative
algebra, as an algebra map from the tensor product. -/
def prodHom (f : ∀ i, A i →ₐ[R] S) : (⨂[R] i, A i) →ₐ[R] S :=
  liftAlgHom ((MultilinearMap.mkPiAlgebra R ι S).compLinearMap fun i => (f i).toLinearMap)
    (by simp) (fun x y => by simp [Finset.prod_mul_distrib])

omit [DecidableEq ι] in
theorem prodHom_tprod (f : ∀ i, A i →ₐ[R] S) (x : ∀ i, A i) :
    prodHom f (tprod R x) = ∏ i, f i (x i) := by
  change PiTensorProduct.lift _ (tprod R x) = _
  rw [PiTensorProduct.lift.tprod]
  simp

theorem prodHom_single (f : ∀ i, A i →ₐ[R] S) (i : ι) (a : A i) :
    prodHom f (singleAlgHom i a) = f i a := by
  rw [singleAlgHom_apply, prodHom_tprod, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.mulSingle_eq_of_ne hj]
  · simp

/-- Algebra maps out of the tensor product are the families of
algebra maps out of the factors. -/
def homEquiv : ((⨂[R] i, A i) →ₐ[R] S) ≃ ∀ i, A i →ₐ[R] S where
  toFun φ i := φ.comp (singleAlgHom i)
  invFun := prodHom
  left_inv _ := algHom_ext fun i => AlgHom.ext fun a => prodHom_single _ i a
  right_inv f := funext fun i => AlgHom.ext fun a => prodHom_single f i a

@[simp] theorem homEquiv_apply (φ : (⨂[R] i, A i) →ₐ[R] S) (i : ι) (a : A i) :
    homEquiv φ i a = φ (singleAlgHom i a) := rfl

@[simp] theorem homEquiv_symm_tprod (f : ∀ i, A i →ₐ[R] S) (x : ∀ i, A i) :
    homEquiv.symm f (tprod R x) = ∏ i, f i (x i) :=
  prodHom_tprod f x

end Lift

section Etale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
  {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]

/-- A finite tensor product of formally étale algebras is formally
étale: lifts along a square-zero ideal are taken factor by factor. -/
instance formallyEtale [∀ i, Algebra.FormallyEtale R (A i)] :
    Algebra.FormallyEtale R (⨂[R] i, A i) := by
  rw [Algebra.FormallyEtale.iff_comp_bijective]
  intro B _ _ I hI
  have key : ((Ideal.Quotient.mkₐ R I).comp : ((⨂[R] i, A i) →ₐ[R] B) → _) =
      homEquiv.symm ∘ Pi.map (fun _ => (Ideal.Quotient.mkₐ R I).comp) ∘ homEquiv := by
    funext φ
    apply homEquiv.injective
    rw [Function.comp_apply, Equiv.apply_symm_apply]
    rfl
  rw [key]
  exact homEquiv.symm.bijective.comp ((Function.Bijective.piMap fun i =>
    Algebra.FormallyEtale.comp_bijective R (A i) I hI).comp homEquiv.bijective)

/-- A finite tensor product of free modules is free. -/
instance free [∀ i, Module.Free R (A i)] : Module.Free R (⨂[R] i, A i) :=
  .of_basis (Basis.piTensorProduct fun i => Module.Free.chooseBasis R (A i))

/-- The rank of a finite tensor product of finite free algebras. -/
theorem finrank_eq [Nontrivial R] [∀ i, Module.Free R (A i)] [∀ i, Module.Finite R (A i)] :
    finrank R (⨂[R] i, A i) = ∏ i, finrank R (A i) := by
  rw [Module.finrank_eq_card_basis
    (Basis.piTensorProduct fun i => Module.Free.chooseBasis R (A i)), Fintype.card_pi]
  simp [Module.finrank_eq_card_chooseBasisIndex]

/-- A finite tensor product of projective modules is projective: it is
a retract of the tensor product of the free modules on the factors. -/
instance projective [∀ i, Module.Projective R (A i)] : Module.Projective R (⨂[R] i, A i) := by
  choose s hs using fun i => (Module.projective_def' (R := R) (P := A i)).mp inferInstance
  have : Module.Free R (⨂[R] i, (A i →₀ R)) :=
    .of_basis (Basis.piTensorProduct fun i => Finsupp.basisSingleOne)
  refine Module.Projective.of_split (M := ⨂[R] i, (A i →₀ R)) (PiTensorProduct.map s)
    (PiTensorProduct.map fun i => Finsupp.linearCombination R id) ?_
  rw [← PiTensorProduct.map_comp]
  simp only [hs, PiTensorProduct.map_id]

/-- A finite étale algebra is projective (it is flat and finitely presented). -/
theorem projective_of_etale (B : Type*) [CommRing B] [Algebra R B] [Algebra.Etale R B]
    [Module.Finite R B] : Module.Projective R B := by
  have : Module.FinitePresentation R B :=
    Module.FinitePresentation.of_finite_of_finitePresentation R B
  exact Module.Flat.projective_of_finitePresentation

/-- A finite tensor product of finite étale algebras is étale. -/
instance etale [∀ i, Algebra.Etale R (A i)] [∀ i, Module.Finite R (A i)] :
    Algebra.Etale R (⨂[R] i, A i) where
  formallyEtale := inferInstance
  finitePresentation := by
    have := fun i => projective_of_etale (R := R) (A i)
    have := Module.finitePresentation_of_projective R (⨂[R] i, A i)
    infer_instance

end Etale

section Sol

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Type*} [CommRing F]
  {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra F (A i)] {L : Type*} [CommRing L]

/-- The solutions of the tensor product over `u` are the families
of solutions of the factors over `u`. -/
def solEquiv (u : F →+* L) : Sol u (⨂[F] i, A i) ≃ ∀ i, Sol u (A i) :=
  letI := u.toAlgebra
  Sol.equivAlgHom.trans (homEquiv.trans (Equiv.piCongrRight fun _ => Sol.equivAlgHom.symm))

@[simp] theorem solEquiv_apply (u : F →+* L) (q : Sol u (⨂[F] i, A i)) (i : ι) (a : A i) :
    solEquiv u q i a = q (singleAlgHom i a) := rfl

theorem solEquiv_symm_tprod (u : F →+* L) (s : ∀ i, Sol u (A i)) (x : ∀ i, A i) :
    (solEquiv u).symm s (tprod F x) = ∏ i, s i (x i) := by
  let := u.toAlgebra
  exact homEquiv_symm_tprod (fun i => Sol.equivAlgHom (s i)) x

end Sol

section Tower

variable {R F D L : Type*} [CommRing R] [CommRing F] [CommRing D] [CommRing L]
  [Algebra R F] [Algebra F D] [Algebra R D] [IsScalarTower R F D]

omit [Algebra R D] [IsScalarTower R F D] in
private theorem sigma_ext {χ : R →+* L} {e e' : Sol χ F} {s : Sol e.toRingHom D}
    {s' : Sol e'.toRingHom D} (he : e = e') (hs : ∀ a, s a = s' a) :
    (⟨e, s⟩ : Σ e : Sol χ F, Sol e.toRingHom D) = ⟨e', s'⟩ := by
  subst he
  rw [Sol.ext hs]

variable (F) in
/-- A solution over `R` of an algebra `D` over `F` is a solution
of `F` together with a solution of `D` above it. -/
def towerEquiv (χ : R →+* L) : Sol χ D ≃ Σ e : Sol χ F, Sol e.toRingHom D where
  toFun q := ⟨q.comp (IsScalarTower.toAlgHom R F D), ⟨q.toRingHom, fun _ => rfl⟩⟩
  invFun p := ⟨p.2.toRingHom, fun r => by
    rw [IsScalarTower.algebraMap_apply R F D]
    exact (p.2.commutes _).trans (p.1.commutes r)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨e, s⟩
    exact sigma_ext (Sol.ext fun a => s.commutes a) fun _ => rfl

@[simp] theorem towerEquiv_fst (χ : R →+* L) (q : Sol χ D) (e : F) :
    (towerEquiv F χ q).1 e = q (algebraMap F D e) := rfl

@[simp] theorem towerEquiv_snd (χ : R →+* L) (q : Sol χ D) (d : D) :
    (towerEquiv F χ q).2 d = q d := rfl

end Tower

section Joint

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R F L : Type*}
  [CommRing R] [CommRing F] [CommRing L] [Algebra R F]
  {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra F (A i)]

/-- The joint markings over `R`: a solution of `F` and a solution of
each `A i` above it. -/
def jointEquiv (χ : R →+* L) :
    Sol χ (⨂[F] i, A i) ≃ Σ e : Sol χ F, ∀ i, Sol e.toRingHom (A i) :=
  (towerEquiv F χ).trans (Equiv.sigmaCongrRight fun e => solEquiv e.toRingHom)

@[simp] theorem jointEquiv_fst (χ : R →+* L) (q : Sol χ (⨂[F] i, A i)) (e : F) :
    (jointEquiv χ q).1 e = q (algebraMap F _ e) := rfl

@[simp] theorem jointEquiv_snd (χ : R →+* L) (q : Sol χ (⨂[F] i, A i)) (i : ι) (a : A i) :
    (jointEquiv χ q).2 i a = q (singleAlgHom i a) := rfl

/-- The joint marking algebra is étale over the base. -/
theorem etale_joint [Algebra.Etale R F] [∀ i, Algebra.Etale F (A i)]
    [∀ i, Module.Finite F (A i)] :
    Algebra.Etale R (⨂[F] i, A i) :=
  Algebra.Etale.comp R F _

omit [DecidableEq ι] in
theorem free_joint [Module.Free R F] [∀ i, Module.Free F (A i)] :
    Module.Free R (⨂[F] i, A i) :=
  Module.Free.trans (S := F)

omit [DecidableEq ι] in
theorem finite_joint [Module.Finite R F] [∀ i, Module.Finite F (A i)] :
    Module.Finite R (⨂[F] i, A i) :=
  .trans F _

/-- The rank of the joint marking algebra over the base. -/
theorem finrank_joint [Nontrivial R] [Nontrivial F] [Module.Free R F]
    [∀ i, Module.Free F (A i)] [∀ i, Module.Finite F (A i)] :
    finrank R (⨂[F] i, A i) = finrank R F * ∏ i, finrank F (A i) := by
  rw [← finrank_eq, Module.finrank_mul_finrank]

end Joint

section Coordinates

variable {R D L : Type*} [CommRing R] [CommRing D] [CommRing L] [Algebra R D]

/-- Solutions are determined by their values on generators. -/
theorem sol_injective {κ : Type*} (coord : κ → D)
    (hgen : Algebra.adjoin R (Set.range coord) = ⊤) (χ : R →+* L) :
    Function.Injective fun q : Sol χ D => fun j => q (coord j) := by
  intro q q' h
  ext a
  have ha : a ∈ Algebra.adjoin R (Set.range coord) := hgen ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem _ hx =>
    obtain ⟨j, rfl⟩ := hx
    exact congrFun h j
  | algebraMap r => rw [Sol.commutes, Sol.commutes]
  | add _ _ _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul _ _ _ _ hx hy => rw [map_mul, map_mul, hx, hy]

/-- The elements of a basis generate the algebra. -/
theorem adjoin_basis {κ : Type*} (b : Basis κ R D) :
    Algebra.adjoin R (Set.range b) = ⊤ :=
  eq_top_iff.2 fun _ _ => Algebra.span_le_adjoin R _ (b.span_eq ▸ Submodule.mem_top)

end Coordinates

end MarkingAlgebra

end

end SectionConjecture.LogBound.TraceCharts
