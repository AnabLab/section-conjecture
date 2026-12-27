import SectionConjecture.LogBound.GeneratingLine.OrderedProjections

/-!
# The original affine maps on the ordered horizontal model

Trmark 155–174 and 187–220. Include the coefficients in the finite
descent data. Injectivity into the lifted base recovers the polynomial
identities on the chosen ordered chart. Every later evaluation reads
the same coefficients.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.OrderedPair

open MarkedCharts Polynomial
open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {k E R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing E] [CommRing R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* R}
    {q : R →+* E} {z : E →+* ℂ} {J ι : Type} [Fintype ι]
    {F₀ F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F₀] {B : BoundaryPair F₀ ι}
    {σ : k →+* ℂ} {hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x}
    {w : J → E} {c v : Option ι ⊕ Option ι → F} {b : Option ι ⊕ Option ι → R}
    {s : Set E} {t : Set R} {P : Formula c v}
    (d : OrderedPair (p := p) (q := q) B σ hz w b s t P)

theorem affine_at (i : Option ι ⊕ Option ι) {a m : E}
    (line : b i = p (C a + X * C m))
    {a' m' : d.M.A.R} (ha : d.M.A.incl a' = d.base.base a)
    (hm : d.M.A.incl m' = d.base.base m) :
    d.u i = algebraMap d.M.A.R[X] d.M.D.R (C a' + X * C m') := by
  apply d.M.D.inj
  refine (d.lifts i).trans ?_
  refine (congrArg (d.base.incl.comp (d.order.incl.comp d.incl)) line).trans ?_
  refine (RingHom.congr_fun d.base.moved (C a + X * C m)).trans ?_
  refine Eq.trans ?_ (d.M.D.comm (C a' + X * C m')).symm
  apply congrArg d.base.param
  simp only [coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul, map_C, map_X, ha, hm]

/-- Lifts for all the prescribed sections at once. Both coefficients
at the arithmetic point can be read before extending to a disk. -/
theorem affine_sections {A : Type} {I : A → Type}
    (index : ∀ j, I j → Option ι ⊕ Option ι) (a m : ∀ j, I j → E)
    (ha : ∀ j i, a j i ∈ s) (hm : ∀ j i, m j i ∈ s)
    (line : ∀ j i, b (index j i) = p (C (a j i) + X * C (m j i))) :
    ∃ a' m' : ∀ j, I j → d.M.A.R,
      (∀ j i, d.u (index j i) = algebraMap d.M.A.R[X] d.M.D.R (C (a' j i) + X * C (m' j i))) ∧
      (∀ j i, d.M.A.incl (a' j i) = d.base.base (a j i)) ∧
      (∀ j i, d.M.A.incl (m' j i) = d.base.base (m j i)) := by
  choose a' ha' using fun j i => d.extra (a j i) (ha j i)
  choose m' hm' using fun j i => d.extra (m j i) (hm j i)
  exact ⟨a', m', fun j i => d.affine_at _ (line j i) (ha' j i) (hm' j i), ha', hm'⟩

theorem read_affine {a : E} {a' : d.M.A.R} (ha : d.M.A.incl a' = d.base.base a)
    (φ : ℂ →+* ℂ) :
    (φ.comp (d.base.point.comp d.M.A.incl)) a' = φ (z a) := by
  rw [RingHom.comp_apply, RingHom.comp_apply, ha]
  exact congrArg φ (RingHom.congr_fun d.base.lies a)

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.OrderedPair
