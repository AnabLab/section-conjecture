import SectionConjecture.LogBound.PlaneAnchor.FibreIncidence
import SectionConjecture.LogBound.PlaneAnchor.AdjointSpecialize

/-!
# Specialization of a signed column

Pull the representative through a cartesian square on the curve. The
other leg of the square is arbitrary. The sign information is retained
by working on the cone throughout, including the zero boundary component.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.SignedForms

open AlgebraicGeometry CategoryTheory Opposite PlaneTest MvPolynomial
open OAI.NumberTheory.Transcendence Cell PeriodBounds MarkedSystems GeometricFamilies Geo LogFam

attribute [local implicit_reducible] SFT.baseChangeFunctor

variable {R : Type} [CommRing R] {V : SchFT R} {L : Cell (SchFT R)} (g : L ⟶ single V)

local notation "dR" => rd (Sp.adj V.π)

/-- A global one-form with zero in the boundary summand. -/
def row (ω : (dR).cdga.Piece 1) : ((cone g).coh (NΓ R)).E 1 :=
  (cohConeIso (NΓ R) g).inv.f 1
    (Cx.fiber.mk ((cohSingleIso (NΓ R) V).inv.f 1 ((toNΓ V).f 1 ω)) 0)

/-- The column represents z on this cone. -/
def HasValue (ω : (dR).cdga.Piece 1) (z : (cone g).HN 1) : Prop :=
  ((cone g).coh (NΓ R)).Cycle (row g ω) ∧
    z = ((cone g).cohNat (Ninto R)).H 1 (((cone g).coh (NΓ R)).cl (row g ω))

/-- Coordinates for an affine plane representative. -/
def oneForm (V : SchFT R) (x y : Γ(V.X, ⊤)) (P Q : MvPolynomial (Fin 2) R) :
    (rd (Sp.adj V.π)).cdga.Piece 1 :=
  planeEval V x y P • (rd (Sp.adj V.π)).dx₁ x +
    planeEval V x y Q • (rd (Sp.adj V.π)).dx₁ y

private lemma row_add_smul (a : R) (ω η : (dR).cdga.Piece 1) :
    row g (Sp.adj V.π a • ω + η) = a • row g ω + row g η := by
  have hinv := Cx.linear_iso_inv (cohSingleIso (NΓ R) V) (cohSingleIso_linear (NΓ R) R V)
  have hα : (cohSingleIso (NΓ R) V).inv.f 1 ((toNΓ V).f 1 (Sp.adj V.π a • ω + η)) =
      a • (cohSingleIso (NΓ R) V).inv.f 1 ((toNΓ V).f 1 ω) +
        (cohSingleIso (NΓ R) V).inv.f 1 ((toNΓ V).f 1 η) := by
    rw [map_add, toNΓ_smul, map_add, hinv.map_smul]
  ext b q
  rw [Cell.val_add, Cell.val_smul]
  rcases b with b | b
  · change (0 : _) = a • (0 : _) + 0
    rw [smul_zero, add_zero]
  · exact congrArg (fun z => z.val b q) hα

variable {κ : Type} [Fintype κ]

/-- Take a linear combination of the full representatives on the fibre. -/
theorem sum (x y : Γ(V.X, ⊤)) (v : κ → R)
    {P Q : κ → MvPolynomial (Fin 2) R} {z : κ → (cone g).HN 1}
    (hz : ∀ k, HasValue g (oneForm V x y (P k) (Q k)) (z k)) :
    HasValue g (oneForm V x y (∑ k, v k • P k) (∑ k, v k • Q k)) (∑ k, v k • z k) := by
  classical
  suffices ∀ t : Finset κ, HasValue g
      (oneForm V x y (∑ k ∈ t, v k • P k) (∑ k ∈ t, v k • Q k))
      (∑ k ∈ t, v k • z k) from this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    have h := row_add_smul g 1 0 0
    simp only [smul_zero, add_zero, one_smul] at h
    have h0 : row g 0 = 0 := by simpa using h
    simp [HasValue, oneForm, h0]
  | insert k t hk ih =>
    have lin (p q : MvPolynomial (Fin 2) R) :
        oneForm V x y (v k • P k + p) (v k • Q k + q) =
          Sp.adj V.π (v k) • oneForm V x y (P k) (Q k) + oneForm V x y p q := by
      simp only [oneForm, MvPolynomial.smul_eq_C_mul, map_add, map_mul, PlaneTest.planeEval,
        MvPolynomial.eval₂Hom_C, add_smul, mul_smul, smul_add]
      abel
    have hl := cohNat_linear (A := Cell.cone g) (Ninto_linear (K := R))
    have hj := hz k
    unfold HasValue
    rw [Finset.sum_insert hk, Finset.sum_insert hk, Finset.sum_insert hk, lin, row_add_smul]
    refine ⟨(hj.1.smul _).add ih.1, ?_⟩
    rw [hj.2, ih.2, Cx.cl_add (hj.1.smul (v k)) ih.1, Cx.cl_smul _ hj.1, map_add, hl.H_smul]

/-- A relation in the specialized matrix holds after any semilinear map out
of the original space. No flatness or specialized basis is required. -/
theorem semilinear_zero {ι A W : Type} [Fintype ι] [AddCommGroup A] [Module R A]
    [AddCommGroup W] [Module ℂ W] {σ : R →+* ℂ} (d : Module.Basis ι R A)
    (f : A →ₛₗ[σ] W) {T : Matrix ι κ R} {v : κ → ℂ} (hv : Matrix.mulVec (T.map σ) v = 0) :
    ∑ k, v k • f (d.equivFun.symm (T.col k)) = 0 := by
  simp only [Module.Basis.equivFun_symm_apply, map_sum, map_smulₛₗ, Finset.smul_sum,
    ← mul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_smul]
  have hi : ∑ k, v k * σ (T.col k i) = 0 := by
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply,
      Matrix.col_apply, mul_comm] using congrFun hv i
  rw [hi, zero_smul]

private theorem sum_zero (x y : Γ(V.X, ⊤)) (v : κ → R)
    {P Q : κ → MvPolynomial (Fin 2) R} {z : κ → (cone g).HN 1}
    (hz : ∀ k, HasValue g (oneForm V x y (P k) (Q k)) (z k))
    (zero : ∑ k, v k • z k = 0) :
    HasValue g (oneForm V x y (∑ k, v k • P k) (∑ k, v k • Q k)) 0 :=
  zero ▸ sum g x y v hz

private theorem composite_zero {ι A B W : Type} [Fintype ι] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup W] [Module ℂ W]
    {σ : R →+* ℂ} (d : Module.Basis ι R A) (ρ : A →ₗ[R] B)
    (f : B →ₛₗ[σ] W) {T : Matrix ι κ R} {v : κ → ℂ} (hv : Matrix.mulVec (T.map σ) v = 0) :
    ∑ k, v k • f (ρ (d.equivFun.symm (T.col k))) = 0 :=
  semilinear_zero d (f.comp ρ) hv

variable (σ : R →+* ℂ)

private theorem ring_pull (ω : (dR).cdga.Piece 1) :
    ((Along.singleCart (V.cart (Sp.map σ))).pull (NΓbase σ)).f 1
      ((cohSingleIso (NΓ R) V).inv.f 1 ((toNΓ V).f 1 ω)) =
      (cohSingleIso (NΓ ℂ) (V.baseChange (Sp.map σ))).inv.f 1
        ((toNΓ (V.baseChange (Sp.map σ))).f 1
          (((naiveCart σ).app V).globalAllows.pieceMap 1 ω)) := by
  have hi : ((V.cart (Sp.map σ)).iso (V.cart (Sp.map σ))).hom = 𝟙 _ := by
    apply (V.cart (Sp.map σ)).hom_ext
    rw [SFT.Cart.iso_hom]
    simp
  apply (Cx.iso_bijective (cohSingleIso (NΓ ℂ) (V.baseChange (Sp.map σ))) 1).injective
  rw [Cx.square_f_apply (Along.pull_singleCart (NΓbase σ) (V.cart (Sp.map σ))),
    Cx.iso_inv_hom_apply, Cx.iso_inv_hom_apply, ← NΓbase_toNΓ, hi, op_id,
    (NΓ ℂ).map_id]
  rfl

private lemma mono_pull (x y t : Γ(V.X, ⊤)) (P : MvPolynomial (Fin 2) R) :
    let c := V.cart (Sp.map σ)
    let Y := V.baseChange (Sp.map σ)
    ((naiveCart σ).app V).globalAllows.pieceMap 1 (planeEval V x y P • (dR).dx₁ t) =
      planeEval Y (c.hom.appTop.hom x) (c.hom.appTop.hom y) (MvPolynomial.map σ P) •
        (rd (Sp.adj Y.π)).dx₁ (c.hom.appTop.hom t) := by
  intro c Y
  rw [← pull_planeEval σ c x y P]
  erw [LinearMap.map_smulₛₗ, Diff.Allows.pieceMap_dx₁]
  rfl

variable {L' : Cell (SchFT ℂ)} {h : L' ⟶ single (V.baseChange (Sp.map σ))}
  {l : Along L' L (Sp.map σ)}
  (comm : l.Comm (Along.singleCart (V.cart (Sp.map σ))) h g)
include comm

private theorem row_pull (ω : (dR).cdga.Piece 1) :
    ((Along.cone h g l (Along.singleCart (V.cart (Sp.map σ))) comm).pull (NΓbase σ)).f 1 (row g ω) =
      row h (((naiveCart σ).app V).globalAllows.pieceMap 1 ω) := by
  apply (Cx.iso_bijective (cohConeIso (NΓ ℂ) h) 1).injective
  unfold row
  rw [Cx.square_f_apply (Along.pull_cone (NΓbase σ) comm),
    Cx.iso_inv_hom_apply, Cx.iso_inv_hom_apply]
  apply Cx.fiber.ext
  · simp only [Cx.fiber.fst_map, Cx.fiber.fst_mk, ring_pull]
  · simp only [Cx.fiber.snd_map, Cx.fiber.snd_mk, map_zero]

/-- Pull back the closed cochain and its class along the same map of cones. -/
theorem specialize {ω : (dR).cdga.Piece 1} {z : (cone g).HN 1} (hz : HasValue g ω z) :
    HasValue h (((naiveCart σ).app V).globalAllows.pieceMap 1 ω)
      ((Along.cone h g l (Along.singleCart (V.cart (Sp.map σ))) comm).pullN 1 z) := by
  let f := Along.cone h g l (Along.singleCart (V.cart (Sp.map σ))) comm
  have sq := f.pull_square (NΓbase σ) (Nbase σ) (Ninto R)
    (Ninto ℂ) (fun W => congrArg (fun b => Cx.NatX.app b (op W))
      (Ninto_base σ).symm)
  unfold HasValue
  rw [← row_pull g σ comm]
  refine ⟨hz.1.map _, ?_⟩
  rw [Along.pullN_apply, hz.2, Cx.square_H_apply sq.symm, Cx.Hom.H_cl _ hz.1]

/-- Specializing this representative just maps its polynomial coefficients. -/
theorem specialize_form {x y : Γ(V.X, ⊤)} {P Q : MvPolynomial (Fin 2) R}
    {z : (cone g).HN 1} (hz : HasValue g (oneForm V x y P Q) z) :
    HasValue h (oneForm (V.baseChange (Sp.map σ))
        ((V.cart (Sp.map σ)).hom.appTop.hom x) ((V.cart (Sp.map σ)).hom.appTop.hom y)
      (MvPolynomial.map σ P) (MvPolynomial.map σ Q))
      ((Along.cone h g l (Along.singleCart (V.cart (Sp.map σ))) comm).pullN 1 z) := by
  have eq : ((naiveCart σ).app V).globalAllows.pieceMap 1 (oneForm V x y P Q) =
      oneForm (V.baseChange (Sp.map σ))
        ((V.cart (Sp.map σ)).hom.appTop.hom x) ((V.cart (Sp.map σ)).hom.appTop.hom y)
        (MvPolynomial.map σ P) (MvPolynomial.map σ Q) := by
    unfold oneForm
    erw [map_add]
    exact congrArg₂ (· + ·) (mono_pull σ x y x P) (mono_pull σ x y y Q)
  rw [← eq]
  exact specialize g σ comm hz

set_option maxHeartbeats 400000 in
/-- A specialized matrix relation kills the class of the sum of the specialized
representatives. The original restriction need not be an isomorphism. -/
theorem relation {ι A : Type} [Fintype ι] [AddCommGroup A] [Module R A]
    (d : Module.Basis ι R A) (ρ : A →ₗ[R] (cone g).HN 1)
    {x y : Γ(V.X, ⊤)} {P Q : κ → MvPolynomial (Fin 2) R}
    {T : Matrix ι κ R} {v : κ → ℂ}
    (rep : ∀ k, HasValue g (oneForm V x y (P k) (Q k)) (ρ (d.equivFun.symm (T.col k))))
    (hv : Matrix.mulVec (T.map σ) v = 0) :
    let τ := (V.cart (Sp.map σ)).hom.appTop.hom
    HasValue h (oneForm (V.baseChange (Sp.map σ)) (τ x) (τ y)
      (∑ k, v k • MvPolynomial.map σ (P k)) (∑ k, v k • MvPolynomial.map σ (Q k))) 0 := by
  let τ := (V.cart (Sp.map σ)).hom.appTop.hom
  let f := Along.cone h g l (Along.singleCart (V.cart (Sp.map σ))) comm
  have cols (k : κ) :
      HasValue h (oneForm (V.baseChange (Sp.map σ)) (τ x) (τ y)
        (MvPolynomial.map σ (P k)) (MvPolynomial.map σ (Q k)))
        (f.pullN 1 (ρ (d.equivFun.symm (T.col k)))) :=
    specialize_form g σ comm (rep k)
  exact sum_zero h (τ x) (τ y) v cols (composite_zero d ρ (f.pullN 1) hv)

end SectionConjecture.LogBound.PlaneAnchor.Relative.SignedForms
