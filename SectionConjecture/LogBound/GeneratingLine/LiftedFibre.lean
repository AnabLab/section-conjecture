import SectionConjecture.LogBound.GeneratingLine.OrderedPoints
import SectionConjecture.LogBound.GeneratingLine.OrderedFormula

/-!
# The equation on every fibre of the descended chart

Extend the horizontal point over the prescribed constants. The coordinate
functions and the roots of the divisor are read through that one extension.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open MarkedCharts Polynomial
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

variable {k E R T : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing E] [CommRing R] [CommRing T] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E}
    {p : E[X] →+* R} {q : R →+* E} {z : E →+* ℂ}
    {j : R →+* T} {y : T →+* ℂ} {J ι : Type}
    (L : LiftedBase f p q z j y)
    (σ : k →+* ℂ) (hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x)
    {N : PuncturedLineData T} {w : J → E}
    (M : LineModel (L.base.comp f) L.param L.zero (N.map L.incl) 0 (L.base ∘ w))
    {F : IntermediateField ℚ ℂ} [Fintype ι] {c v : ι → F}

local notation "H" => M.D.orderedHall σ L.point (L.point_coeff σ hz)
local notation "A" => MvPolynomial ι F

/-- Put the polynomial parameters on the original moving base, with
the constants of the line embedded in its ground field. -/
def parameters (p : E[X] →+* R) (f : MvPolynomial (Fin g) k →+* E)
    (a : F →+* k) (b : ι → R) : A →+* R :=
  MvPolynomial.eval₂Hom (p.comp (C.comp (f.comp (MvPolynomial.C.comp a)))) b

omit [IsAlgClosed k] [CharZero k] [Fintype ι] in
theorem parameters_read (a : F →+* k) (ha : ∀ x, σ (a x) = x)
    (b : ι → R) (t : R →+* ℂ) (ht : ∀ x : k, t (p (C (f (MvPolynomial.C x)))) = σ x)
    (x : ι → ℂ) (hx : ∀ i, x i = t (b i)) :
    t.comp (parameters p f a b) = (MvPolynomial.aeval x).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [parameters, RingHom.comp_apply, MvPolynomial.eval₂Hom_C,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_C, ht, ha]
    rfl
  · intro i
    simp only [parameters, RingHom.comp_apply, MvPolynomial.eval₂Hom_X',
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_X]
    exact (hx i).symm

omit [IsAlgClosed k] [CharZero k] [Fintype ι] in
include hz in
theorem parameters_zero (a : F →+* k) (ha : ∀ x, σ (a x) = x)
    (hq : q.comp p = evalRingHom 0) (b : ι → R) :
    (z.comp q).comp (parameters p f a b) =
      (MvPolynomial.aeval (z ∘ q ∘ b)).toRingHom := by
  refine parameters_read σ a ha b _ (fun x => ?_) _ (fun _ => rfl)
  rw [RingHom.comp_apply, ← RingHom.comp_apply q p, hq, coe_evalRingHom, eval_C, hz]

omit [Fintype ι] in
/-- After restricting the horizontal chart through the reference point,
every descended fibre stays on the chosen open there as well. -/
theorem LiftedBase.horizontal (a : F →+* k) (ha : ∀ x, σ (a x) = x)
    (b : ι → R) (u : ι → M.D.R) (hu : ∀ i, M.D.incl (u i) = L.incl (j (b i)))
    (d : A) (unit : IsUnit (j (parameters p f a b d))) (s : (H).Pt) :
    MvPolynomial.aeval (s ∘ u) d ≠ 0 := by
  obtain ⟨t, hc, hv, -⟩ := L.read_point σ hz M b u hu s
  have hx : (t.comp j).comp (parameters p f a b) =
      (MvPolynomial.aeval (s ∘ u)).toRingHom :=
    parameters_read σ a ha b _ hc _ hv
  exact (RingHom.congr_fun hx d).symm.trans_ne (unit.map t).ne_zero

omit [Fintype ι] in
/-- The equation of the punctures persists at every complex point of the
descended base. The same coordinates therefore serve both detector maps. -/
theorem LiftedBase.fibre (a : F →+* k) (ha : ∀ x, σ (a x) = x)
    (b : ι → R) (u : ι → M.D.R) (hu : ∀ i, M.D.incl (u i) = L.incl (j (b i)))
    (l r : ι) (hl : u l = 0) (hr : u r = 0) (d : A) (P : Formula c v)
    (eq : ∀ (t : T →+* ℂ) (x : ι → ℂ),
      (t.comp j).comp (parameters p f a b) = (MvPolynomial.aeval x).toRingHom →
      ∀ w : ℂ, (∀ h ∈ N.holes, w ≠ t h) ↔
        w ≠ 0 ∧ aeval w P.D ≠ 0 ∧ chartOpen l r d (P.atPoint (Formula.onFace l r x) w))
    (s : (H).Pt) (w : ℂ) :
    (∀ h ∈ M.line.holes, w ≠ s h) ↔
      w ≠ 0 ∧ aeval w P.D ≠ 0 ∧ chartOpen l r d (P.atPoint (s ∘ u) w) := by
  obtain ⟨t, hc, hv, he⟩ := L.read_point σ hz M b u hu s
  have hx : (t.comp j).comp (parameters p f a b) =
      (MvPolynomial.aeval (s ∘ u)).toRingHom :=
    parameters_read σ a ha b _ hc _ hv
  have vl : (s ∘ u) l = 0 := (congrArg s hl).trans (map_zero s.toRingHom)
  have vr : (s ∘ u) r = 0 := (congrArg s hr).trans (map_zero s.toRingHom)
  rw [he, eq t _ hx, Formula.onFace_eq vl vr]

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
