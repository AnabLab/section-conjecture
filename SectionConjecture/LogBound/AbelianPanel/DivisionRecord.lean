import SectionConjecture.LogBound.AbelianPanel.DivisionColumns
import OAI.NumberTheory.Transcendence.MixedTate.AV.XDeRham
import OAI.NumberTheory.Transcendence.MixedTate.AV.Polar

/-!
# The integral record of a division path

For #2720, relativepaths 23–53. The difference L_Y − N L_D belongs to
the lattice of the extension. Its projection gives the integral coordinates
in the marked absolute cycle basis. Evaluating the lifted cycle on the
invariant forms gives the period identity used by division_columns.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Geo AGp Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {ι : Type} (E : G.VecExt)

/-- The discrepancy of the two logarithms in the extension, with the sign
used for the division point obtained by subtracting a torsion point. -/
def divisionCycle (N : ℕ) (D : E.total.pt (Sp.pt (algebraMap H.E H.A))) (v : H.Mark)
    (LY LD : E.total.Lie (base H))
    (hY : E.total.exp (base H) LY = atMark E.total ((N • 𝟙 E.total).pt _ D) v)
    (hD : E.total.exp (base H) LD = atMark E.total D v) : E.total.lattice (base H) :=
  ⟨LY - N • LD, by
    apply AGp.exp_eq_exp.mp
    rw [hY, map_nsmul, hD]
    change E.total.map (H.eval v) (map_eval v) (N • D) =
      N • E.total.map (H.eval v) (map_eval v) D
    exact map_nsmul _ _ _⟩

variable [ExpTheory] (m : G.Mark (base H) ι) (hm : m.Integral)

/-- Integral coordinates of a cycle of the extension in the absolute marking. -/
def divisionRecord (u : E.total.lattice (base H)) : ι → ℤ :=
  (m.int hm).symm (E.p.dZ (base H) u)

lemma int_divisionRecord (u : E.total.lattice (base H)) :
    m.int hm (divisionRecord E m hm u) = E.p.dZ (base H) u :=
  (m.int hm).apply_symm_apply _

lemma liftZ_divisionRecord (u : E.total.lattice (base H)) :
    E.liftZ (base H) (m.int hm (divisionRecord E m hm u)) = u := by
  rw [int_divisionRecord, VecExt.liftZ_dZ]

/-- The same coordinates recover the division point by subtracting the
marked torsion point from the root supplied by the target logarithm. -/
lemma divisionRecord_point (N : ℕ) (hN : N ≠ 0)
    (D : E.total.pt (Sp.pt (algebraMap H.E H.A))) (v : H.Mark)
    (LY LD : E.total.Lie (base H))
    (hY : E.total.exp (base H) LY = atMark E.total ((N • 𝟙 E.total).pt _ D) v)
    (hD : E.total.exp (base H) LD = atMark E.total D v) :
    G.exp (base H) ((N : ℂ)⁻¹ • E.p.d (base H) LY) -
      AGp.divide N (m.int hm (divisionRecord E m hm (divisionCycle E N D v LY LD hY hD))) =
        atMark G (E.p.pt _ D) v := by
  rw [AGp.divide, int_divisionRecord, dZ_val, ← map_sub, ← smul_sub]
  change G.exp (base H) ((N : ℂ)⁻¹ •
    (E.p.d (base H) LY - E.p.d (base H) (LY - N • LD))) = _
  rw [map_sub, map_nsmul, sub_sub_cancel, ← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr hN), ← AGp.pt_exp, hD]
  exact E.p.naturality (H.eval v) (map_eval v) D

variable [Fintype ι] [DecidableEq ι] [PreconnectedSpace (G.pt (base H))]
    {d : Basis ι H.E ((single G.alg).HN 1)} {Ω : GL ι ℂ}

set_option maxHeartbeats 400000 in
/-- Evaluate an entire integral cycle at once. The comparison identifies
the de Rham columns with the specified invariant forms. -/
lemma integral_lift_period (h : G.AbVar) (ho : FitsPeriod (base H) m.betti d Ω)
    (ℓ : ι → Dual H.E E.total.ratLie)
    (hd : ∀ j, (single G.alg).fromN 1 (d j) = E.deRham (ℓ j))
    (z : ι → ℤ) (j : ι) :
    ∑ i, Ω.val i j * (z i : ℂ) =
      extendDual (base H) (ℓ j) (E.liftZ (base H) (m.int hm z)) := by
  have := Geo.Comparison.assembled
  have := AGp.GeometryTheory.assembled
  have inc : G.incQ (base H) (m.int hm z) = m.rat (fun i => (z i : ℚ)) := by
    apply Subtype.ext
    rw [AGp.incQ_val, m.int_apply, m.rat_apply]
    simp
  have read (k : ι) :
      (G.bettiRule (base H)).Z ((single G.alg).castB (base H) 1 ℚ ℂ (m.betti k))
        (m.int hm z) = (z k : ℂ) := by
    rw [castB_apply, AGp.BettiRule.Z_post, ← AGp.BettiRule.Q_inc,
      AGp.Q_bettiRule, AGp.Mark.betti_eval, inc, Mark.basisRat_repr,
      LinearEquiv.symm_apply_apply]
    change algebraMap ℚ ℂ (z k : ℚ) = (z k : ℂ)
    simp
  have period := (FitsPeriod.expresses (s := algebraMap H.E ℂ) ho).eq j
  simp only [Function.comp_apply] at period
  have paired := E.Z_period_deRham (algebraMap H.E ℂ) h.toGood (ℓ j) (m.int hm z)
  rw [← hd j, ← periodN_field, period] at paired
  simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, read,
    smul_eq_mul] using paired

variable (N : ℕ) (D : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    (F : Framed (E.p.pt _ ((N • 𝟙 E.total).pt _ D)) m.betti d)
    (h : G.AbVar) (ho : FitsPeriod (base H) m.betti d Ω)
    (v : H.Mark) (LY LD : E.total.Lie (base H))
    (hY : E.total.exp (base H) LY = atMark E.total ((N • 𝟙 E.total).pt _ D) v)
    (hD : E.total.exp (base H) LD = atMark E.total D v)
    (ℓ : ι → Dual H.E E.total.ratLie)
    (hd : ∀ j, (single G.alg).fromN 1 (d j) = E.deRham (ℓ j))
    (hr : ∀ j, (F.P.P v).val (.inl ()) (.inr j) = extendDual (base H) (ℓ j) LY)

include h ho hd hr in
/-- The logarithms and the integral marking supply the record hypothesis
of `Framed.division_columns` at the given mark. -/
theorem Framed.division_record :
    let z := divisionRecord E m hm (divisionCycle E N D v LY LD hY hD)
    ∀ j, (F.P.P v).val (.inl ()) (.inr j) =
      N • extendDual (base H) (ℓ j) LD + ∑ i, Ω.val i j * (z i : ℂ) := by
  intro z j
  rw [hr, integral_lift_period E m hm h ho ℓ hd z j]
  unfold z
  rw [liftZ_divisionRecord]
  change _ = _ + extendDual (base H) (ℓ j) (LY - N • LD)
  rw [map_sub, map_nsmul]
  abel

include h ho hd hr in
/-- The boundary coefficient of each pulled-back column is the negative
of the integral record, computed from the two chosen logarithms. -/
theorem Framed.division_columns_of_logs (hb : E.total.Balanced (base H))
    (hc : ∀ j, pullN 1 (extensionMap E ((N • 𝟙 E.total).pt _ D)) (F.c (.inr j)) =
      relativeInvariant (ℓ j) ((N • 𝟙 E.total).pt _ D)) :
    let z := divisionRecord E m hm (divisionCycle E N D v LY LD hY hD)
    ∀ i, divisionRead E N D v LD hD ℚ (F.m.b v (.inr i)) = -(z i : ℚ) := by
  exact F.division_columns E N D h hb ho v LD hD ℓ hc _
    (F.division_record E m hm N D h ho v LY LD hY hD ℓ hd hr)

end SectionConjecture.LogBound.AbelianPanel
