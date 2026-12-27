import SectionConjecture.LogBound.MovingGates.ThinSteps
import SectionConjecture.LogBound.TateSeeds.CuspPrices

/-!
# Elementary step bounds from a fitted marked Tate route

Trchoice §23.1, [S] 8502–8543 and Arithmetic estimates K.3.3.
The route determines a single set of offsets before the action
and the shears are chosen. In particular a change of label set
does not require changing the coefficient field or the rank bound.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink.Transport Adapter
open VolumeComparison Puiseux MarkedCharts MovingGates BoundaryCosts.Physical

variable {X : Type} (v : CuspRoute X) {w : Ink v.U.Var}

/-- A zero-order Taylor coefficient is the function on the vertex.
Its one-variable bill gives a price in the full pool. -/
theorem priced (lit : Lit w v.r v.γ) {P : Pool}
    (he : P.e = v.M.e) (hs : ∀ a, w.s a ≤ P.w.z a) (i : Fin (v.r.n + 1)) :
    Priced P (v.point i) := by
  let w' := TateSeeds.seedInk v.U w
  have a : Lights w' (fun _ : Unit => v.M.e) () v.fibre :=
    lit.subst (TateSeeds.fibre_fits v.M w)
  obtain ⟨t, ht, hb⟩ := (a i).2
  intro y
  obtain ⟨p, o, h⟩ := hb y
  have tag : Tag w' (fun _ => v.M.e) () (p, o) (box (v.fibre i y)) := by
    intro u
    have z := h u 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ht.center, zero_add,
      Nat.cast_zero, mul_zero, add_zero] at z
    exact z
  have zero : w'.tick 0 = 0 := Prod.ext rfl (zero_smul _ _)
  have tag' : Tag w' (fun _ => v.M.e) () ((p, o) + w'.tick 0) (box (v.fibre i y)) := by
    rwa [zero, add_zero]
  refine ⟨(p, o) + P.w.tick 0, ?_⟩
  rw [he]
  exact insert_tag tag' (W := P.w) hs le_rfl

/-- The two markings agree on every base function even after
restriction and insertion in the private variable. -/
theorem same (i j : Fin (v.r.n + 1)) (a : v.S.A) :
    v.point i (Jet.origin v.S.C v.M.F a) = v.point j (Jet.origin v.S.C v.M.F a) := by
  simp only [point, RingHom.comp_apply, fibre, substMarking_apply, Jet.origin,
    (v.γ i).2.base, (v.γ j).2.base]

/-- All three components of the pool condition follow at once.
The finite coefficient list and rank bound are uniform over labels,
the prescribed pool can subsequently be enlarged in the indicated ways. -/
theorem fresh (laws : v.M.frame.Laws) (lit : Lit w v.r v.γ) :
    ∃ o : Extras, ∀ (P : Pool),
      P.e = v.M.e → 10 * (v.C + 1) ≤ P.tax → (∀ a, w.s a ≤ P.w.z a) →
      ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (ρ : v.M.G →* Equiv.Perm Y)
        (D : ℕ) (i j : Fin (v.r.n + 1)),
        P.bits o D (step HahnSeries.C ρ D (v.C * D) (v.point i) (v.point j)) := by
  obtain ⟨f, t, ht⟩ := v.prices lit
  obtain ⟨L, clip⟩ := clip_steps laws
  refine ⟨(f, t, L), ?_⟩
  intro P he tax rate Y _ _ ρ D i j
  obtain ⟨tag, fixed⟩ := ht P he tax rate ρ D i j
  refine ⟨tag, fixed, fun σ γ an wet _ => ?_⟩
  exact clip (v.priced lit he rate i) (v.priced lit he rate j) (v.same i j)
    ρ D (v.C * D) σ γ an wet

end
end SectionConjecture.LogBound.SeedEstimates.CuspRoute
