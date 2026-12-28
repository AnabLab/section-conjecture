import SectionConjecture.LogBound.AbelianPanel.BettiTranslation
import SectionConjecture.LogBound.AbelianPanel.Logarithm
import OAI.NumberTheory.Transcendence.MixedTate.AV.XDeRham

/-!
# Subtract a fixed rational period from a logarithmic frame

Evaluate the absolute Betti basis on the projected rational cycle.
The identity on the relative cone gives the period comparison at
every mark and keeps all de Rham lifts fixed.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell AGp Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {ι : Type} [Fintype ι] [DecidableEq ι]
    (E : G.VecExt) (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))

/-- Absolute Betti coordinates of the fixed period, in the original basis. -/
def bettiOffset (h : G.AbVar) (a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1))
    (L₀ : E.total.Lie (base H)) (h₀ : L₀ ∈ E.total.latticeQ (base H)) : ι → ℚ :=
  letI := AGp.ExpTheory.assembled
  letI := h.toGood.connected (base H)
  fun i => (G.bettiRule (base H)).Q (a i) (E.p.dQ (base H) ⟨L₀, h₀⟩)

set_option maxHeartbeats 400000 in
/-- Clearing the denominator recovers the original integral record
with positive sign, in the same marking used for the division path. -/
theorem bettiOffset_nsmul [ExpTheory] [PreconnectedSpace (G.pt (base H))]
    (h : G.AbVar) (m : G.Mark (base H) ι) (hm : m.Integral)
    (L₀ : E.total.Lie (base H)) (h₀ : L₀ ∈ E.total.latticeQ (base H))
    (N : ℕ) (z : ι → ℤ)
    (hz : N • L₀ = (E.liftZ (base H) (m.int hm z)).val) :
    ∀ i, (N : ℚ) * bettiOffset E h m.betti L₀ h₀ i = (z i : ℚ) := by
  let v : E.total.latticeQ (base H) := ⟨L₀, h₀⟩
  have hv : N • v = E.total.incQ (base H) (E.liftZ (base H) (m.int hm z)) :=
    Subtype.ext hz
  have proj : N • E.p.dQ (base H) v = m.rat (fun i => (z i : ℚ)) := by
    rw [← map_nsmul, hv, ← VecExt.liftQ_incQ, VecExt.dQ_liftQ]
    apply Subtype.ext
    rw [AGp.incQ_val, m.int_apply, m.rat_apply]
    simp
  intro i
  change (N : ℚ) * (G.bettiRule (base H)).Q (m.betti i) (E.p.dQ (base H) v) = _
  rw [← nsmul_eq_mul, ← map_nsmul, proj, AGp.Q_bettiRule, AGp.Mark.betti_eval,
    Mark.basisRat_repr, LinearEquiv.symm_apply_apply]

variable {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)}
    {d : Basis ι H.E ((single G.alg).HN 1)}

set_option maxHeartbeats 400000 in
/-- Evaluate the rational cycle on a de Rham column without choosing an
integral multiple of the cycle or a new absolute frame. -/
theorem bettiOffset_period (h : G.AbVar) {Ω : GL ι ℂ} (ho : FitsPeriod (base H) a d Ω)
    (ℓ : ι → Dual H.E E.total.ratLie)
    (hd : ∀ j, (single G.alg).fromN 1 (d j) = E.deRham (ℓ j))
    (L₀ : E.total.Lie (base H)) (h₀ : L₀ ∈ E.total.latticeQ (base H)) (j : ι) :
    ∑ i, Ω.val i j * (bettiOffset E h a L₀ h₀ i : ℂ) =
      extendDual (base H) (ℓ j) L₀ := by
  letI := AGp.ExpTheory.assembled
  letI := h.toGood.connected (base H)
  have := Geo.Comparison.assembled
  have := AGp.GeometryTheory.assembled
  have read (i : ι) :
      (G.bettiRule (base H)).Q ((single G.alg).castB (base H) 1 ℚ ℂ (a i))
        (E.p.dQ (base H) ⟨L₀, h₀⟩) = (bettiOffset E h a L₀ h₀ i : ℂ) := by
    rw [castB_apply, AGp.BettiRule.Q_post] <;>
      exact eq_ratCast (algebraMap ℚ ℂ) (bettiOffset E h a L₀ h₀ i)
  have period := (FitsPeriod.expresses (s := algebraMap H.E ℂ) ho).eq j
  simp only [Function.comp_apply] at period
  have paired := E.Q_period_deRham (algebraMap H.E ℂ) h.toGood (ℓ j)
    (E.p.dQ (base H) ⟨L₀, h₀⟩)
  rw [← hd j, ← periodN_field, period, VecExt.liftQ_dQ] at paired
  simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, read,
    smul_eq_mul] using paired

set_option maxHeartbeats 400000 in
/-- Retain the comparison map from the translated frame to the given
one. Its arithmetic and period equations have the same Betti matrix. -/
theorem Framed.shifted_logarithm (F : Framed (E.p.pt _ Z) a d) (h : G.AbVar)
    (ℓ : ι → Dual H.E E.total.ratLie)
    (hd : ∀ j, (single G.alg).fromN 1 (d j) = E.deRham (ℓ j))
    (L : C(H.Mark, E.total.Lie (base H)))
    (hr : ∀ Ω : GL ι ℂ, FitsPeriod (base H) a d Ω → ∀ v,
      (F.P.P v).val = Matrix.fromBlocks 1
        (Matrix.of fun _ j => extendDual (base H) (ℓ j) (L v)) 0 Ω.val)
    (L₀ : E.total.Lie (base H)) (h₀ : L₀ ∈ E.total.latticeQ (base H)) :
    ∃ (F' : Framed (E.p.pt _ Z) a d) (u : F'.P.Map F.P),
      F'.c = F.c ∧ u.dR = 1 ∧ u.β = bettiTranslation (bettiOffset E h a L₀ h₀) ∧
      ∀ Ω : GL ι ℂ, FitsPeriod (base H) a d Ω → ∀ v,
        (F'.P.P v).val = Matrix.fromBlocks 1
          (Matrix.of fun _ j => extendDual (base H) (ℓ j) (L v - L₀)) 0 Ω.val := by
  obtain ⟨F', u, hc, hN, hB⟩ := F.shifted h (bettiOffset E h a L₀ h₀)
  refine ⟨F', u, hc, hN, hB, fun Ω ho v => (F'.period_matrix ho v).trans ?_⟩
  congr 1
  ext i j
  simp only [Matrix.of_apply, map_sub]
  have sq := u.comm v
  rw [hN, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, hB,
    hr Ω ho v, F'.period_matrix ho v] at sq
  have row := congrArg (fun A : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ =>
    A (.inl ()) (.inr j)) sq
  simp only [bettiTranslation, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
    Matrix.map_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.one_apply_eq, Rat.cast_one, one_mul,
    eq_ratCast] at row
  apply eq_sub_iff_add_eq.mpr
  rw [← bettiOffset_period E h ho ℓ hd L₀ h₀ j]
  simpa only [mul_comm] using row.symm

set_option maxHeartbeats 400000 in
/-- A continuous section logarithm with a fixed torsion logarithm removed.
The section and invariant forms in the relative cone are unchanged. -/
theorem shifted_logarithmic_frame (h : G.AbVar) (hu : E.Universal)
    (a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1))
    (d : Basis ι H.E ((single G.alg).HN 1)) (ℓ : ι → Dual H.E E.total.ratLie)
    (hd : ∀ j, (single G.alg).fromN 1 (d j) = E.deRham (ℓ j))
    (L : C(H.Mark, E.total.Lie (base H)))
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    (L₀ : E.total.Lie (base H)) (h₀ : L₀ ∈ E.total.latticeQ (base H)) :
    ∃ F : Framed (E.p.pt _ Z) a d,
      (∀ j, pullN 1 (extensionMap E Z) (F.c (.inr j)) = relativeInvariant (ℓ j) Z) ∧
      ∀ Ω : GL ι ℂ, FitsPeriod (base H) a d Ω → ∀ v,
        (F.P.P v).val = Matrix.fromBlocks 1
          (Matrix.of fun _ j => extendDual (base H) (ℓ j) (L v - L₀)) 0 Ω.val := by
  obtain ⟨F, hc, hr⟩ := logarithmic_frame E Z h hu a d ℓ hd L hL
  obtain ⟨F', _, he, _, _, row⟩ := F.shifted_logarithm E Z h ℓ hd L hr L₀ h₀
  exact ⟨F', by rw [he]; exact hc, row⟩

end SectionConjecture.LogBound.AbelianPanel
