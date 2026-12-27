import SectionConjecture.LogBound.SeedEstimates.IssuedDepth
import SectionConjecture.LogBound.SeedEstimates.Loss

/-!
# A common angular scale for the vertical comparisons

Trcal 260–311 and trchoice 6–9. The rank and the integral matrix
bound depend only on the fixed labels and the bound on the entries.
Allow all sufficiently large heights and sufficiently small positive
angular scales, so the same scale can be chosen by the balance tests.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShearCalibration AnnularComparison
open scoped Grid Alphabet Topology

/-- The depth and loss bounds required at the rim by
`Moving.Calibration.of_paths`. The choice of plan, wire and cusp
coefficient may vary over the entire range of admissible choices. -/
theorem rim_issued {B : Type} [Fintype B] (ι : B → Type) [∀ b, Finite (ι b)]
    (d C₀ N₀ : ℕ) (J' : ℝ) {A c P e : ℝ}
    (hA : 0 ≤ A) (hc : 0 < c) (hP : 0 ≤ P) (he : 0 < e) :
    ∀ᶠ q in (atTop : Filter ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      ∀ {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
        {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {D H t : ℝ} {m n₀ : ℕ}
        (z : B × Fin N) (w : Wire (band ι p z) ℓ σ),
        w.Issued q.1 D H c t P m n₀ C₀ → w.S.C.holes.card ≤ N₀ →
        let b := band ι p z
        ℓ.S false ≤ P * q.1 ∧
        allowance b.rank (Transit.glass b d) (6 * (100 * w.C)) A J'
          ((w.S.C.holes.card + 1 : ℝ) * (2 * P)) q.1 q.2 (ℓ.S false) ≤
            2 * (4 * (A + 1) * e) := by
  let F := (atTop : Filter ℝ) ×ˢ 𝓝[>] (0 : ℝ)
  have hk : Tendsto Prod.fst F atTop := tendsto_fst
  have hη : Tendsto Prod.snd F (𝓝 0) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have small : ∀ᶠ q in F ×ˢ (atTop : Filter ℝ), ∀ b : B,
      allowance (Nat.card (AllReal (fun _ : Unit => ι b)))
        (PeriodCalibration.rangeBound (Nat.card (ι b)) d) (6 * (100 * C₀)) A J'
        ((N₀ + 1 : ℝ) * (2 * P)) q.1.1 q.1.2 q.2 ≤ 2 * (4 * (A + 1) * e) := by
    refine eventually_all.mpr fun b => ?_
    exact (allowance_tendsto (hk.comp tendsto_fst) (hη.comp tendsto_fst)
      tendsto_snd _ _ _ _ _ _).eventually (ge_mem_nhds (by positivity))
  obtain ⟨_, good, _, large, bound⟩ := eventually_prod_iff.mp small
  obtain ⟨S, hS⟩ := eventually_atTop.mp large
  have pos : ∀ᶠ q in F, 0 < q.2 := tendsto_snd.eventually self_mem_nhdsWithin
  filter_upwards [good, pos, hk.eventually_ge_atTop 0,
    (hk.const_mul_atTop hc).eventually_ge_atTop S]
    with q hq hη' hk' hs N R p ℓ σ D H t m n₀ z w hw holes
  obtain ⟨b, hb, h⟩ := hw.cusp
  have hlow : S ≤ ℓ.S false := by
    rw [h]
    exact hs.trans (mul_le_mul_of_nonneg_right hb.1 hk')
  refine ⟨by rw [h]; exact mul_le_mul_of_nonneg_right hb.2 hk', ?_⟩
  refine le_trans ?_ (bound hq (hS _ hlow) z.1)
  let _ : Fintype (band ι p z).n := (band ι p z).I.fin
  rw [Transit.glass, ← Nat.card_eq_fintype_card]
  unfold allowance
  have jets := hw.jets
  gcongr

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
