import SectionConjecture.LogBound.PlaneAnchor.PlaneSmoothing
import SectionConjecture.LogBound.PlaneAnchor.VerticalLoops
import SectionConjecture.LogBound.PlaneAnchor.MarkedPull
import SectionConjecture.LogBound.PlaneAnchor.FermatGlue
import SectionConjecture.LogBound.PlaneAnchor.FermatBasis
import SectionConjecture.LogBound.PlaneAnchor.FibreSpan

/-!
# The span on one vertical fibre from the Fermat curve

Prefix piece III, the span (part of #2920). In the smooth plane family of a `PlaneSmoothing`,
the vertical fibre of the plane chart sees the full monodromy of the universal curve near
the Fermat form (`both`, `transport`). On the Fermat fibre two rotation transports of finite
order and a transvection along one functional `ℓ` detect everything. `rotation_witnesses_of_detect`
then gives the eigenbasis and `fibre_span_of_rotations` the span.

The geometric inputs are hypotheses here: the vertical chart (`PlaneSmoothing.vertical` with
`VerticalLoops.zo_eval`), the rotations (`swept_stiff`), detection (`FermatGraph.detect`
through the affine chart) and the single twist (`FermatTwist.single_twist`), each stated
on the rational Betti cohomology of the fibre at `t₀`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.FermatFibreSpan

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems IteratedPeriods GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent Coefficients FlagGeneration.CurveDetection
open CurveAnchor LegendreFamily PlaneEquation Matrix

/-- The Stiff transport along a loop of a Betti-stiff family, on the fibre at its base point. -/
def trAt {H : Hall} {X : Cell (SchFT H.A)} (h : Etale.BettiStiff X) (i : ℤ) {t₀ : H.Pt}
    (γ : Path t₀ t₀) : X.HB (H.seat t₀) ℚ i ≃ₗ[ℚ] X.HB (H.seat t₀) ℚ i :=
  h.tr ℚ i ((Path.Homotopic.Quotient.mk γ).map H.seat)

section Coordinates

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Powers of a linear automorphism with a matrix in coordinates `φ`. -/
theorem pow_coord {V : Type} [AddCommGroup V] [Module ℚ V] (φ : (n → ℚ) → V)
    (T : V ≃ₗ[ℚ] V) (Bm : Matrix n n ℚ) (hT : ∀ w, T (φ w) = φ (Bm *ᵥ w)) :
    ∀ (k : ℕ) (w : n → ℚ), (T ^ k) (φ w) = φ ((Bm ^ k) *ᵥ w) := by
  intro k
  induction k with
  | zero => intro w; simp
  | succ k ih =>
    intro w
    rw [pow_succ, LinearEquiv.mul_apply, hT, ih, pow_succ, mulVec_mulVec]

/-- A matrix fixing every vector is the identity. -/
theorem eq_one_of_mulVec {Bm : Matrix n n ℚ} (h : ∀ w : n → ℚ, Bm *ᵥ w = w) : Bm = 1 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single, Pi.single_apply, one_apply] using this

/-- Matrices with the same action are equal. -/
theorem eq_of_mulVec {B₁ B₂ : Matrix n n ℚ} (h : ∀ w : n → ℚ, B₁ *ᵥ w = B₂ *ᵥ w) : B₁ = B₂ :=
  Matrix.toLin'.injective (LinearMap.ext fun w => by simpa using h w)

/-- The Stiff transport in the coordinates of a marking. -/
theorem trAt_coord [BettiMarkingLaws] {H : Hall} {X : Cell (SchFT H.A)} {i : ℤ}
    (h : Etale.BettiStiff X) (m : Marking H n X i) {R : ArithmeticSystem 2 H n}
    (hR : m.DefinesArithmeticTransport R) (sF : H.Mark) (γ : Path (H.loc sF) (H.loc sF))
    (w : n → ℚ) :
    trAt h i γ ((m.b sF).equivFun.symm w) =
      (m.b sF).equivFun.symm ((R.betti sF sF (.mk γ)).val *ᵥ w) := by
  simp only [Module.Basis.equivFun_symm_apply]
  exact FermatGlue.tr_sum h m hR sF (.mk γ) w

end Coordinates

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite ι] [Finite τ] {d : ℕ} {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option (Terms d)) S.A} {n : Type} [Fintype n] [DecidableEq n]
    {P : PlaneChart S z F} {Y : Panel 2 S.H n}

attribute [local instance] VerticalLoops.varPt

omit [Finite ι] in
/-- **The span on one vertical fibre** (Prefix piece III, part of #2920).

`M` smooths the plane section `B` into the plain family `A` of plane curves of degree `d`,
and `s` is a marked point of the plane chart `P`. The hypotheses are:
* `vert`: `(M.c, B.g)` maps the fibre of `P.base` through `s` homeomorphically onto a
  Zariski-open subset `U` of `A.H.Pt × (line E).H.Pt`;
* `leg`: the Legendre side `L.dual` has spanning monodromy along `B.g` at `s`;
* at a point `t₀` of the coefficient space (in practice the Fermat form), on the rational
  `H¹` of the fibre: two loops `rx`, `ry` act by commuting transports of order dividing `d`;
  `ℓ` and its translates by the words in them separate vectors (`detect`); and a loop `γ`
  acts by a transformation whose fixed vectors are exactly the kernel of `ℓ` (`twist`).

Then some fibre of `P.base` has spanning loop matrices for `B.X ⊗ L.dual`.

Proof: `MarkedPull.exists_universal_system` writes the transports at `t₀` as rational Betti
matrices of a universal system `RA`. `VerticalLoops.exists_loop_of_zo` lifts pairs of loops
to the vertical fibre, and the loop matrices of `B.X` there are those of `RA`, conjugated by
one fixed matrix `G`. The pairing of `B.X` gives the preserved form `G Q⁻¹ Gᵀ`. Then
`Routes.rotation_witnesses_of_detect` and `fibre_span_of_rotations` conclude. -/
theorem fermat_fibre_span [BettiMarkingLaws] [MetricVelocity.Rules]
    {B : PlaneSection P Y} {A : Plain E (Terms d)} (M : PlaneSmoothing B A)
    (s : P.star.U.H.Mark)
    (vert : ∃ (U : Set (A.H.Pt × (line E).H.Pt)) (_ : AG.ZO U)
      (e : {x // P.base.pt x = P.base.pt (P.star.U.H.loc s)} ≃ₜ U),
      ∀ x, (e x).val = (M.c.pt x.val, B.g.pt x.val))
    (L : Coeff P.star.U.H (Fin 2))
    (leg : MonodromySpan B.g.pt L.dual.toArithmeticSystem s)
    {t₀ : A.H.Pt} (ℓ : (Cell.single (universal A)).HB (A.H.seat t₀) ℚ 1 →ₗ[ℚ] ℚ)
    (rx ry : Path t₀ t₀) (hd : 0 < d)
    (ox : trAt M.stiff 1 rx ^ d = 1) (oy : trAt M.stiff 1 ry ^ d = 1)
    (comm : trAt M.stiff 1 rx * trAt M.stiff 1 ry = trAt M.stiff 1 ry * trAt M.stiff 1 rx)
    (detect : ∀ w, (∀ k l : ℕ, ℓ ((trAt M.stiff 1 rx ^ k * trAt M.stiff 1 ry ^ l) w) = 0) →
      w = 0)
    (twist : ∃ γ : Path t₀ t₀, ∀ w, trAt M.stiff 1 γ w = w ↔ ℓ w = 0) :
    ∃ t, FibreSpan P.base (B.X.tensor L.dual).toArithmeticSystem t := by
  classical
  by_cases hn : IsEmpty n
  · exact ⟨s, Subsingleton.elim _ _⟩
  rw [not_isEmpty_iff] at hn
  -- the universal marking on the coefficient space
  obtain ⟨g', hg⟩ := Hom.exists_pass M.c
  have hpt : g'.pt = M.c.pt := congrArg Hom.pt hg
  have cart : SFT.Cart (Sp.map g'.ψ) B.curve (universal A) := by
    rw [show g'.ψ = M.c.ψ from congrArg Hom.ψ hg]
    exact M.cart
  obtain ⟨m, RA, hRA, hBX⟩ := MarkedPull.exists_universal_system M.stiff
    (Cell.Along.isCart_singleCart cart) B.transport
  obtain ⟨sF, rfl⟩ := A.H.surjective t₀
  -- the vertical fibre
  obtain ⟨U, hU, ev, hev⟩ := vert
  let W := {x // P.base.pt x = P.base.pt (P.star.U.H.loc s)}
  let b : W := ⟨P.star.U.H.loc s, rfl⟩
  let ιW : C(W, P.star.U.H.Pt) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(W, A.H.Pt) := M.c.pt.comp ιW
  let gY : C(P.star.U.H.Pt, (line E).H.Pt) := B.g.pt
  have hf₀ : f b = A.H.loc (g'.lift s) := by
    change M.c.pt (P.star.U.H.loc s) = _
    rw [g'.loc_lift, hpt]
  let a' : Path (A.H.loc (g'.lift s)) (A.H.loc sF) :=
    (PathConnectedSpace.somePath (g'.lift s) sF).map A.H.loc.continuous
  let a : Path (f b) (A.H.loc sF) := a'.cast hf₀ rfl
  have : AlgebraicGeometry.Smooth (AG.model A.H.Pt).π := VerticalLoops.smooth_pt A
  have : AlgebraicGeometry.Smooth (AG.model (line E).H.Pt).π := VerticalLoops.smooth_pt (line E)
  have both : ∀ (p : Path (A.H.loc sF) (A.H.loc sF)) (q : Path (gY (ιW b)) (gY (ιW b))),
      ∃ v : Path b b, (v.map f.continuous).Homotopic ((a.trans p).trans a.symm) ∧
        (v.map (gY.continuous.comp ιW.continuous)).Homotopic
          (((Path.refl _).trans q).trans (Path.refl _).symm) :=
    fun p q => VerticalLoops.exists_loop_of_zo hU ev f (gY.comp ιW) hev b a p q
  -- loop matrices on both sides and the conjugation between them
  let Mq : Path (ιW b) (ιW b) → Matrix n n ℂ := loopMatrix B.X.toArithmeticSystem s
  let R : Path (A.H.loc sF) (A.H.loc sF) → Matrix n n ℂ := loopMatrix RA sF
  have hR : R (.refl _) = 1 := by
    show ((RA.betti sF sF (Path.Homotopic.Quotient.refl _)).val).map _ = 1
    rw [RA.betti_refl]
    simp
  let φM := (algebraMap ℚ ℂ).mapMatrix (m := n)
  let G : GL n ℚ := RA.betti (g'.lift s) sF (.mk a')
  let Gc : GL n ℂ := Matrix.GeneralLinearGroup.map (algebraMap ℚ ℂ) G
  have hGc : Gc.val = φM G.val := rfl
  have hGc' : (Gc⁻¹).val = φM (G⁻¹).val := by
    rw [← map_inv]
    rfl
  have u₁ : φM G.val * φM (G⁻¹).val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  let e := FermatGlue.conjAlg Gc
  have transport : ∀ (v : Path b b) (p : Path (A.H.loc sF) (A.H.loc sF)),
      (v.map f.continuous).Homotopic ((a.trans p).trans a.symm) →
        e (Mq (v.map ιW.continuous)) = R p := by
    intro v p hv
    have h₁ : Mq (v.map ιW.continuous) = loopMatrix RA (g'.lift s)
        (((v.map ιW.continuous).map g'.pt.continuous).cast (g'.loc_lift s) (g'.loc_lift s)) := by
      show loopMatrix B.X.toArithmeticSystem s _ = _
      rw [hBX]
      exact MarkedPull.loopMatrix_pull RA g' s _
    have h₂ : (((v.map ιW.continuous).map g'.pt.continuous).cast (g'.loc_lift s)
        (g'.loc_lift s)).Homotopic ((a'.trans p).trans a'.symm) := by
      have := VerticalLoops.homotopic_cast hf₀.symm hf₀.symm hv
      convert this using 1
      · refine Path.ext (funext fun u => ?_)
        change g'.pt (v u).val = M.c.pt (v u).val
        rw [hpt]
      · rfl
    rw [h₁, MarkedPull.loopMatrix_homotopic RA _ h₂, MarkedPull.loopMatrix_conj]
    simp only [e, FermatGlue.conjAlg_apply, hGc, hGc']
    change φM G.val * (φM (G⁻¹).val * R p * φM G.val) * φM (G⁻¹).val = R p
    simp only [Matrix.mul_assoc, u₁, Matrix.mul_one]
    rw [← Matrix.mul_assoc, u₁, Matrix.one_mul]
  -- the Fermat fibre in the coordinates of the universal marking
  obtain ⟨γ, hγ⟩ := twist
  let φ := (m.b sF).equivFun.symm
  have φinj : Function.Injective φ := φ.injective
  let Bx := (RA.betti sF sF (.mk rx)).val
  let By := (RA.betti sF sF (.mk ry)).val
  let Bt := (RA.betti sF sF (.mk γ)).val
  have hx : ∀ w, trAt M.stiff 1 rx (φ w) = φ (Bx *ᵥ w) := trAt_coord M.stiff m hRA sF rx
  have hy : ∀ w, trAt M.stiff 1 ry (φ w) = φ (By *ᵥ w) := trAt_coord M.stiff m hRA sF ry
  have ht : ∀ w, trAt M.stiff 1 γ (φ w) = φ (Bt *ᵥ w) := trAt_coord M.stiff m hRA sF γ
  have hxy : ∀ (k l : ℕ) w, (trAt M.stiff 1 rx ^ k * trAt M.stiff 1 ry ^ l) (φ w) =
      φ ((Bx ^ k * By ^ l) *ᵥ w) := by
    intro k l w
    rw [LinearEquiv.mul_apply, pow_coord φ _ By hy, pow_coord φ _ Bx hx, mulVec_mulVec]
  let c : n → ℚ := fun j => ℓ (m.b sF j)
  have hc : ∀ w, ℓ (φ w) = c ⬝ᵥ w := by
    intro w
    simp [φ, c, Module.Basis.equivFun_symm_apply, map_sum, map_smul, dotProduct, mul_comm]
  let c' : n → ℂ := fun j => (c j : ℂ)
  have hRx : R rx = φM Bx := rfl
  have hRy : R ry = φM By := rfl
  have hRt : R γ = φM Bt := rfl
  have ox' : R rx ^ d = 1 := by
    rw [hRx, ← map_pow, show Bx ^ d = 1 from eq_one_of_mulVec fun w => φinj (by
      rw [← pow_coord φ _ Bx hx, ox]; rfl), map_one]
  have oy' : R ry ^ d = 1 := by
    rw [hRy, ← map_pow, show By ^ d = 1 from eq_one_of_mulVec fun w => φinj (by
      rw [← pow_coord φ _ By hy, oy]; rfl), map_one]
  have comm' : R rx * R ry = R ry * R rx := by
    rw [hRx, hRy, ← map_mul, ← map_mul, show Bx * By = By * Bx from eq_of_mulVec fun w => φinj (by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← hx (By *ᵥ w), ← hy w, ← hy (Bx *ᵥ w), ← hx w]
      exact DFunLike.congr_fun comm (φ w))]
  have detect' : ∀ w : n → ℂ,
      (∀ k l : ℕ, c' ⬝ᵥ ((R rx ^ k * R ry ^ l) *ᵥ w) = 0) → w = 0 := by
    have hQ := FermatGlue.detect_map (κ := ℕ × ℕ) (fun kl => c ᵥ* (Bx ^ kl.1 * By ^ kl.2))
      (fun w hw => φinj (by
        rw [map_zero]
        refine detect _ fun k l => ?_
        rw [hxy, hc, dotProduct_mulVec]
        exact hw (k, l)))
    intro w hw
    refine hQ w fun kl => ?_
    have := hw kl.1 kl.2
    rw [hRx, hRy, ← map_pow, ← map_pow, ← map_mul, dotProduct_mulVec] at this
    convert this using 2
    funext j
    exact (RingHom.map_vecMul (algebraMap ℚ ℂ) _ c j).trans rfl
  have fix' : ∀ w : n → ℂ, c' ⬝ᵥ w = 0 → R γ *ᵥ w = w :=
    FermatGlue.fix_map Bt c fun w hw => φinj (by rw [← ht, (hγ _).mpr (by rw [hc, hw])])
  have move' : R γ ≠ 1 := by
    intro h1
    have hBt : Bt = 1 := by
      have h2 : φM Bt = φM 1 := by rw [map_one]; exact h1
      exact Matrix.map_injective (algebraMap ℚ ℂ).injective h2
    have hℓ : ∀ v, ℓ v = 0 := by
      intro v
      obtain ⟨w, rfl⟩ := φ.surjective v
      exact (hγ _).mp (by rw [ht, hBt, one_mulVec])
    obtain ⟨j⟩ := hn
    exact (m.b sF).ne_zero j (detect _ fun k l => hℓ _)
  -- the pairing
  let Q := B.X.B.Q
  let J₀ := Gc.val * Q⁻¹ * Gc.valᵀ
  have pres : ∀ A ∈ ({R rx, R ry, R γ} : Set (Matrix n n ℂ)), A * J₀ * Aᵀ = J₀ := by
    have key : ∀ p : Path (A.H.loc sF) (A.H.loc sF), R p * J₀ * (R p)ᵀ = J₀ := by
      intro p
      obtain ⟨v, hv, -⟩ := both p (Path.refl _)
      rw [← transport v p hv]
      exact FermatGlue.conj_pres Q B.X.B.isUnit Gc _
        (FermatGlue.loopMatrix_isom B.X B.good s _)
    intro A hA
    rcases hA with rfl | rfl | rfl
    exacts [key rx, key ry, key γ]
  obtain ⟨e', x, y, T, lift, sep, nz, plane⟩ := Routes.rotation_witnesses_of_detect b ιW
    P.base.pt (fun v => v.property) f gY a both Mq R hR e transport rx ry γ hd ox' oy' comm' c'
    detect' J₀ (FermatGlue.conj_form_det Q B.X.B.isUnit Gc) pres fix' move'
  exact fibre_span_of_rotations P B.X L s gY leg lift e' x y sep T nz plane

end SectionConjecture.LogBound.PlaneAnchor.FermatFibreSpan
