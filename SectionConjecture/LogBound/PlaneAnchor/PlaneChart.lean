import OAI.AlgebraicGeometry.ZilberPink.Jacobi.InductionCriterion
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Deformation.Thickening
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Extending an étale chart by free coefficients and time

Let `S` be an affine chart over a number field `E`, with étale coordinates `z : ι → S.A`, and let
`F` be a polynomial over `S.A` in the variables `X none` (time) and `X (some j)`, `j : τ` (free
coefficients), whose restriction to time zero is a unit. We construct the principal open
`Y = {F ≠ 0}` of the product of `S` with affine space, its étale coordinates `z`, `X (some j)`,
`X none`, and its constant sections over the face at time zero (`exists_planeChart`). Since the
constants can be chosen freely, these sections avoid every nonzero polynomial condition in the
coordinates, which gives a `CurveInduction` (`PlaneChart.induction`).

This is the chart part of C2 step 1 of the plan on issue #2721 (issue #2990).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport MvPolynomial
open scoped TensorProduct

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite ι] [Finite τ]
    (S : AffineChart E) (z : ι → S.A)
    (F : MvPolynomial (Option τ) S.A)

/-- The product of an affine chart with an affine space with coordinates indexed by `σ`. -/
def polyChart (S : AffineChart E) (σ : Type) [Finite σ] : AffineChart E where
  A := MvPolynomial σ S.A
  smooth :=
    have : Algebra.Smooth S.A (MvPolynomial σ S.A) := .mk
    Algebra.Smooth.comp E S.A (MvPolynomial σ S.A)
  geometric K _ _ :=
    have := S.geometric K
    have : IsDomain (K ⊗[E] S.A) :=
      (Algebra.TensorProduct.comm E K S.A).toMulEquiv.isDomain _
    ((Algebra.TensorProduct.comm E (MvPolynomial σ S.A) K).trans
      ((rTensorAlgEquiv (R := E) (S := K) (N := S.A) (σ := σ)).restrictScalars E)
      ).toMulEquiv.isDomain _
  a := ⟨S.a.toRingHom.comp (aeval (R := S.A) (fun _ : σ => (0 : S.A))).toRingHom, fun r => by
    rw [IsScalarTower.algebraMap_apply E S.A (MvPolynomial σ S.A)]
    change S.a.toRingHom (aeval (R := S.A) (fun _ : σ => (0 : S.A)) (algebraMap S.A _ _)) = _
    rw [AlgHom.commutes]
    exact S.a.commutes' r⟩

omit [Finite ι] in
attribute [local instance] algebraMvPolynomial in
/-- Étale coordinates stay étale after adjoining free variables to both sides. -/
lemma charted_poly {R A σ κ : Type} [CommRing R] [CommRing A] [Algebra R A] {z : ι → A}
    (h : Charted R z) (e : κ ≃ σ ⊕ ι) :
    Charted R (Sum.elim (X (R := A) (σ := σ)) (fun i => C (z i)) ∘ e) := by
  let := (aeval (R := R) z).toRingHom.toAlgebra
  have et := RingHom.Etale.isStableUnderBaseChange (MvPolynomial ι R) A
    (MvPolynomial σ (MvPolynomial ι R)) (MvPolynomial σ A)
    (show (algebraMap (MvPolynomial ι R) A).Etale from h)
  let g : MvPolynomial κ R ≃ₐ[R] MvPolynomial σ (MvPolynomial ι R) :=
    (renameEquiv R e).trans (sumAlgEquiv R σ ι)
  have hg : g.toAlgHom.toRingHom.Etale := .of_bijective g.bijective
  have := RingHom.Etale.stableUnderComposition _ _ hg et
  rw [Charted]
  convert this using 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun k => ?_)
  · have h1 : g (C r) = C (C r) := by simp [g]
    have h2 : algebraMap (MvPolynomial σ (MvPolynomial ι R)) (MvPolynomial σ A) (C (C r)) =
        C (aeval z (C r)) := map_C _ _
    refine ((aeval _).commutes r).trans (Eq.trans ?_ ((congrArg _ h1).trans h2).symm)
    rw [algHom_C]
    rfl
  · have h1 : g (X k) = sumAlgEquiv R σ ι (X (e k)) := by simp [g]
    refine (aeval_X _ k).trans (Eq.trans ?_
      (congrArg (algebraMap (MvPolynomial σ (MvPolynomial ι R)) (MvPolynomial σ A)) h1).symm)
    rw [Function.comp_apply]
    rcases e k with j | i
    · rw [sumAlgEquiv_X_inl]
      exact (map_X _ j).symm
    · rw [sumAlgEquiv_X_inr]
      exact ((map_C _ _).trans (congrArg C (aeval_X z i))).symm

/-- Specialization of the free coefficients to constants `v` and of time to zero. -/
def specializeAt (S : AffineChart E) (v : τ → E) : MvPolynomial (Option τ) S.A →ₐ[S.A] S.A :=
  aeval (splice (fun a => algebraMap E S.A (v a)) 0)

omit [Finite τ] in
/-- Specialization at a constant section factors through the restriction to time zero. -/
lemma specializeAt_eq (v : τ → E) (F : MvPolynomial (Option τ) S.A) :
    specializeAt S v F = aeval (R := S.A) (fun a => algebraMap E S.A (v a))
      (aeval (R := S.A) (splice (X (σ := τ) (R := S.A)) 0) F) := by
  rw [comp_aeval_apply, specializeAt]
  congr 2
  funext i
  cases i <;> simp [splice]

omit [Finite ι] [Finite τ] in
/-- A nonzero polynomial stays nonzero after some constant specialization of the variables in `τ`,
with étale coordinates substituted for the variables in `ι`. -/
lemma exists_constants (hz : Charted E z) (f : MvPolynomial (ι ⊕ τ) E) (h : f ≠ 0) :
    ∃ v : τ → E, aeval (Sum.elim z (fun j => algebraMap E S.A (v j))) f ≠ 0 := by
  obtain ⟨c, hc⟩ := not_forall.mp (mt MvPolynomial.funext h)
  refine ⟨c ∘ Sum.inr, fun e => hc ?_⟩
  let w := Sum.elim (X (σ := ι) (R := E)) (fun j => C (c (.inr j)))
  have q : aeval w f = 0 := hz.injective (by
    rw [map_zero, comp_aeval_apply, ← e]
    congr 2
    funext i
    cases i <;> simp [w])
  have m := congrArg (aeval (R := E) (c ∘ Sum.inl)) q
  have hv : (fun i => aeval (c ∘ Sum.inl) (w i)) = c := by
    funext i
    cases i <;> simp [w]
  rw [comp_aeval_apply, hv] at m
  simpa using m

/-- Product with free coefficients indexed by τ and time indexed by none,
localized at F. The map p retains the actual coordinates. -/
structure PlaneChart where
  Y : AffineChart E
  p : MvPolynomial (Option τ) S.A →ₐ[E] Y.A
  away : letI := p.toRingHom.toAlgebra
         IsLocalization.Away F Y.A
  x : Hom Y.H S.H
  coeff (u : S.A) : x.ψ u = p (C u)
  chart : Charted E (splice
    (Sum.elim (fun i => x.ψ (z i)) (fun j : τ => p (X (some j)))) (p (X none)))
  star : AffineChart.Away Y (p (X none))
  sectionAt (v : τ → E) :
    ∃ j : Hom S.H Y.H, x.comp j = Hom.id S.H ∧ j.ψ (p (X none)) = 0 ∧
      ∀ a, j.ψ (p (X (some a))) = algebraMap E S.A (v a)

set_option linter.unusedSectionVars false in
/-- Produce the actual open, retaining every constant section on the face. -/
theorem exists_planeChart (hz : Charted E z)
    (hF : IsUnit (aeval (R := S.A) (splice (X (σ := τ) (R := S.A)) 0) F)) :
    Nonempty (PlaneChart S z F) := by
  let B := polyChart S (Option τ)
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  obtain ⟨a⟩ := AffineChart.away (X := B) (t := F) hF0
  let p : MvPolynomial (Option τ) S.A →ₐ[E] a.U.A := AffineChart.algHom a.loc
  have hloc : letI := p.toRingHom.toAlgebra
      IsLocalization.Away F a.U.A := a.inlet.away
  have hinj : Function.Injective p := by
    let := p.toRingHom.toAlgebra
    exact IsLocalization.injective a.U.A (powers_le_nonZeroDivisors_of_noZeroDivisors hF0)
  have hX : p (X none) ≠ 0 := fun h => X_ne_zero none (hinj (h.trans (map_zero p).symm))
  obtain ⟨star⟩ := AffineChart.away hX
  let c : S.A →ₐ[E] B.A := Algebra.algHom E S.A (MvPolynomial (Option τ) S.A)
  let e : Option (ι ⊕ τ) ≃ Option τ ⊕ ι :=
    { toFun := splice (Sum.elim Sum.inr (Sum.inl ∘ some)) (Sum.inl none)
      invFun := Sum.elim (splice (some ∘ Sum.inr) none) (some ∘ Sum.inl)
      left_inv := by rintro (_ | _ | _) <;> rfl
      right_inv := by rintro ((_ | _) | _) <;> rfl }
  refine ⟨⟨a.U, p, hloc, (AffineChart.hom c).comp a.loc, fun _ => rfl, ?_, star, fun v => ?_⟩⟩
  · convert (charted_poly hz e).map p a.etale using 1
    funext i
    rcases i with _ | _ | _ <;> rfl
  · let s : Hom S.H B.H := AffineChart.hom ((specializeAt S v).restrictScalars E)
    have hs : IsUnit (s.ψ F) := by
      change IsUnit (specializeAt S v F)
      rw [specializeAt_eq]
      exact hF.map _
    obtain ⟨j, hj⟩ := a.factor s hs
    have hj' (b : MvPolynomial (Option τ) S.A) : j.ψ (p b) = specializeAt S v b :=
      RingHom.congr_fun (congrArg Hom.ψ hj) b
    refine ⟨j, Hom.ext (RingHom.ext fun u => ?_), ?_, fun i => ?_⟩
    · exact (hj' (C u)).trans (by simp [specializeAt])
    · rw [hj', specializeAt, aeval_X]
      rfl
    · rw [hj', specializeAt, aeval_X]
      rfl

/-- Use different constant sections to avoid the different exceptional loci. -/
def PlaneChart.induction (hz : Charted E z) (P : PlaneChart S z F) :
    CurveInduction S.H where
  Y := P.Y
  x := P.x
  ι := ι ⊕ τ
  ξ := Sum.elim (fun i => P.x.ψ (z i)) (fun j => P.p (X (some j)))
  t := P.p (X none)
  chart := P.chart
  star := P.star
  reach := by
    intro f hf
    obtain ⟨v, hv⟩ := exists_constants S z hz f hf
    obtain ⟨j, hj, ht, hG⟩ := P.sectionAt v
    refine ⟨j, hj, ht, ?_⟩
    have hx (u : S.A) : j.ψ (P.x.ψ u) = u := RingHom.congr_fun (congrArg Hom.ψ hj) u
    change AffineChart.algHom j _ ≠ 0
    rw [comp_aeval_apply]
    convert hv using 3
    funext i
    cases i
    · exact hx _
    · exact hG _

end SectionConjecture.LogBound.PlaneAnchor
