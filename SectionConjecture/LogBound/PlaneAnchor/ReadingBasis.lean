import SectionConjecture.LogBound.PlaneAnchor.Joins

/-!
# Certifying a de Rham frame by its period readings

C2.4–7 in the curve construction (#2721). The cycle test identifies the
coordinate matrix before any basis is chosen for the lifted forms.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Regular

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open SectionConjecture.LogBound.PlaneTest

/-- The actual integrals certify a basis on each smooth fibre. The lifts can still be
dependent when setting up the integral formula (C2.4 and C2.7). -/
theorem reading_basis [Geo.Comparison]
    {H : Hall} {X U : Cell (SchFT H.A)} {n : Type} [Fintype n] [DecidableEq n]
    (j : U ⟶ X) (m : Marking H n X 1) (a : n → U.HN 1)
    (r : Readings j m a) (s : H.Mark)
    (hi : IsUnit (r.matrix j m a s)) :
    FormsBasis ℂ (X.periodN (H.eval s) 1 ∘ r.lift) := by
  obtain ⟨b, hb⟩ := cast_basis (m.b s)
  have coord (i : n) :
      (r.cycles.atCycle s i).comp (Cell.pullB (Sp.pt (H.eval s)) ℂ 1 j) = b.coord i := by
    apply b.ext
    intro k
    rw [Basis.coord_apply, Basis.repr_self_apply, congrFun hb k]
    exact r.cycles.dual s i k
  have hm : r.matrix j m a s = b.toMatrix (X.periodN (H.eval s) 1 ∘ r.lift) := by
    refine Matrix.ext fun i k => ?_
    rw [Basis.toMatrix_apply, ← Basis.coord_apply, ← coord i]
    exact (before_basis j m a r.cycles (r.fib s) (r.forms s k)
      (r.lift k) (r.restrict k) i).symm
  have he : Expresses hi.unit.val (X.periodN (H.eval s) 1 ∘ r.lift) b := by
    rw [IsUnit.unit_spec, hm]
    exact Expresses.basis b _
  exact he.formsBasis b.formsBasis

/-- Use the very same lifted representatives for the actual frame, with basis detection
applied after the fibre tests on the common open (C2.7). -/
theorem realizes_of_units [Geo.Comparison] [MarkedGeneratorLaws] [CohomologyFiberLaws]
    {H : Hall} {X U : Cell (SchFT H.A)} {n : Type} [Fintype n] [DecidableEq n]
    (j : U ⟶ X) (m : Marking H n X 1) (a : n → U.HN 1)
    (r : Readings j m a) (hX : Compatible X)
    (detect : ∀ [Module.Finite H.A (X.HN 1)] [Projective H.A (X.HN 1)]
      (v : n → X.HN 1) (V : H.Mark → Type) [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)]
      (f : ∀ s, X.HN 1 → V s), (∀ s, IsBC (H.eval s) (f s)) →
      (∀ s, FormsBasis ℂ (f s ∘ v)) → FormsBasis H.A v)
    (hi : ∀ s, IsUnit (r.matrix j m a s)) :
    ∃ P : Panel 2 H n, Nonempty (Realizes j m a r P) := by
  have bundle := hX.bundle 1
  let _ : Module.Finite H.A (X.HN 1) := bundle.finite
  let _ : Projective H.A (X.HN 1) := bundle.projective
  obtain ⟨d, hd⟩ := detect r.lift (fun s => X.HB (Sp.pt (H.eval s)) ℂ 1)
    (fun s => X.periodN (H.eval s) 1) (fun s => bundle.period_bc (H.eval s))
    (fun s => reading_basis j m a r s (hi s))
  have restrict (k : n) : Cell.pullN 1 j (d k) = a k := by
    rw [congrFun hd k, r.restrict]
  obtain ⟨P, hp, _⟩ := MarkedGeneratorLaws.panel 2 hX m d
  refine ⟨P, ⟨⟨d, congrFun hd, hp, ?_⟩⟩⟩
  intro s
  exact Matrix.ext fun i k => entry j m a r.cycles (r.fib s) (r.forms s k) d restrict P hp i

end SectionConjecture.LogBound.PlaneAnchor.Regular
