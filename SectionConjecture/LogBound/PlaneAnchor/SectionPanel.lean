import SectionConjecture.LogBound.PlaneAnchor.ContinuedFiber

/-!
# The quotient panel on the section
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix CurveAnchor
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open scoped Matrix.Norms.Elementwise Kronecker

variable [Current] {S D W U : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {E : Edge D.A U.A} {E₀ : Edge S.A W.A} {ι : Pass S D} {k : Pass W U}
    {X : Coeff U n} {L : Coeff U (Fin 2)} {F : D.Mark → LinkFrame n}

local notation "ψ" => algebraMap ℚ ℚ_[2]
local notation "φ" => algebraMap ℚ ℂ

open OAI.NumberTheory.Transcendence Groups PeriodBounds.FlagInterpolation
open LimitFrame

/-- The panel assembly criterion for the given arithmetic system and grades.
Use the local logarithm at the underlying point and the rational change
into the marking of the arithmetic system. -/
def PanelLaw (T : ArithmeticSystem 2 S n) (d : n → ℤ) : Prop :=
  ∀ (P : S.Mark → GL n ℂ) (M : S.Mark → MHS n) (N : S.Pt → Matrix n n ℚ)
    (g : S.Mark → GL n ℚ),
    (∀ s t (e : S.loc s = S.loc t), P t = GeneralLinearGroup.map φ (T.shift s t e) * P s) →
    (∀ s t (e : S.loc s = S.loc t), g t = T.shift s t e * g s) →
    (∀ s, (M s).F = push (P s).val (std d)) →
    (∀ s i, (M s).W i =
      (LimitWeight.weight ((N (S.loc s)).map φ).mulVecLin i).map ((g s).val.map φ).mulVecLin) →
    (∀ s t, (M s).W = (M t).W) →
    ∃ Y : Panel 2 S n, Y.toArithmeticSystem = T ∧ Y.P = P ∧ Y.fiber = M

/-- The descended period, its two filtrations and agreement with the plane
limit on the kernel, all for the same system of section rays. -/
structure SectionPanel (C : Continuation F) (ι : Pass S D) (T : ArithmeticSystem 2 S n)
    {d : n → ℤ} (M : ∀ s, PlaneFiber C (ι.lift s) d) where
  Y : Panel 2 S n
  system : Y.toArithmeticSystem = T
  period : ∀ s, (Y.P s).val = (F (ι.lift s)).value * put ℂ n 1
  weight : ∀ s, (Y.fiber s).W = LimitWeight.weight (C.N.map φ).mulVecLin
  flag : ∀ s, (Y.fiber s).F = push (Y.P s).val (std d)
  central : ∀ s p, ((Y.fiber s).F p).comap (LinearMap.ker (C.N.map φ).mulVecLin).subtype =
    ((M s).M.F p).comap (LinearMap.ker (C.N.map φ).mulVecLin).subtype

variable (A : Family E X L F) (h : Strict E₀ E ι.toHom k)
    (J : Rays E₀ ((block X L).toArithmeticSystem.pull k) n)
    (hq : ∀ s, J.q s = (A.M (ι.lift s) (sectionRay h J.a s)).project.map ψ)

include hq in
/-- The plane limit, the calibrated column and the two residue identities
give the section panel with the transport required by the link. -/
theorem Family.sectionPanel (C : Continuation F) (Z : LocalFrames F)
    (law : SectionLaw n) (change : ProjectionLaw n)
    {d : n → ℤ} (M : ∀ s, PlaneFiber C (ι.lift s) d)
    {b c : ℂ} (hc : c ≠ 0) (hj : C.V.val *ᵥ (c • ![-b, 1]) = fun i => (C.j i : ℂ))
    (res : ∀ s, ∃ R b t, (F (ι.lift s)).Residues R b t)
    (hw : ∀ u i,
      (LimitWeight.weight (((F u).D.val - 1).map φ).mulVecLin i).map
        ((F u).g.val.map φ).mulVecLin = LimitWeight.weight (C.N.map φ).mulVecLin i)
    (assemble : PanelLaw J.system d) :
    Nonempty (SectionPanel C ι J.system M) := by
  have units (s : S.Mark) : ∃ P : GL n ℂ, P.val = (F (ι.lift s)).value * put ℂ n 1 := by
    obtain ⟨_, _, _, H⟩ := res s
    obtain ⟨P, he, -⟩ := H.period
    exact ⟨P, he⟩
  choose P hv using units
  choose B weight flag central using fun s => C.fiber change (M s) hc hj
  have hf (s) : (B s).F = push (P s).val (std d) := by rw [hv s, flag s]
  have eq := A.period_eq law (C.continuous change) h J hq Z P hv
  choose u hu using S.mark_properties.2.1
  let N (x : S.Pt) := (F (ι.lift (u x))).D.val - 1
  have hw' (s i) : (B s).W i =
      (LimitWeight.weight ((N (S.loc s)).map φ).mulVecLin i).map
        ((F (ι.lift s)).g.val.map φ).mulVecLin := by
    have he : D.loc (ι.lift (u (S.loc s))) = D.loc (ι.lift s) := by
      rw [ι.loc_lift, ι.loc_lift, hu]
    rw [weight s, ← hw (ι.lift s) i]
    unfold N
    rw [Z.turn _ _ he]
  obtain ⟨Y, hy, hp, hb⟩ := assemble P B N (fun s => (F (ι.lift s)).g)
    (fun s t e => (eq s t e).1) (fun s t e => (eq s t e).2) hf hw'
    (fun s t => (weight s).trans (weight t).symm)
  exact ⟨⟨Y, hy, by rw [hp]; exact hv, by rw [hb]; exact weight,
    by rw [hb, hp]; exact hf, by rw [hb]; exact central⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
