import SectionConjecture.LogBound.SeedEstimates.RimLoss

set_option autoImplicit false
namespace SectionConjecture.LogBound.SeedEstimates

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShearCalibration AnnularComparison
open scoped Grid Alphabet Topology

/-- One angular allowance for all scalar wires at the issued pitch. -/
theorem tate_allowance {B : Type} [Fintype B] (ι : B → Type) [∀ b, Finite (ι b)]
    (d C₀ N₀ : ℕ) (J' : ℝ) {A P e : ℝ}
    (hA : 0 ≤ A) (hP : 0 < P) (he : 0 < e) :
    ∀ᶠ q in (atTop : Filter ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      ∀ {N : ℕ} {R : B → ℕ → Type} {p : Plan R N} (z : B × Fin N)
        (C : ℕ), C ≤ C₀ → ∀ holes : ℕ, holes ≤ N₀ →
        let b := band ι p z
        allowance b.rank (Transit.glass b d) (6 * (100 * C)) A J'
          ((holes + 1 : ℝ) * (2 * P)) q.1 q.2 (P * q.1) ≤
            2 * (4 * (A + 1) * e) := by
  let F := (atTop : Filter ℝ) ×ˢ 𝓝[>] (0 : ℝ)
  have hk : Tendsto Prod.fst F atTop := tendsto_fst
  have hη : Tendsto Prod.snd F (𝓝 0) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have hS : Tendsto (fun q : ℝ × ℝ => P * q.1) F atTop := tendsto_fst.const_mul_atTop hP
  have small : ∀ᶠ q in F, ∀ b : B,
      allowance (Nat.card (AllReal (fun _ : Unit => ι b)))
        (PeriodCalibration.rangeBound (Nat.card (ι b)) d) (6 * (100 * C₀)) A J'
        ((N₀ + 1 : ℝ) * (2 * P)) q.1 q.2 (P * q.1) ≤ 2 * (4 * (A + 1) * e) := by
    refine eventually_all.mpr fun b => ?_
    exact (allowance_tendsto hk hη hS _ _ _ _ _ _).eventually (ge_mem_nhds (by positivity))
  have pos : ∀ᶠ q in F, 0 < q.2 := tendsto_snd.eventually self_mem_nhdsWithin
  filter_upwards [small, pos] with q hq hη' N R p z C hC holes hholes
  refine le_trans ?_ (hq z.1)
  let _ : Fintype (band ι p z).n := (band ι p z).I.fin
  rw [Transit.glass, ← Nat.card_eq_fintype_card]
  unfold allowance
  gcongr

end SectionConjecture.LogBound.SeedEstimates
