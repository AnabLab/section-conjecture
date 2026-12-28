import SectionConjecture.LogBound.CatalogueLevels.PaidChartsField
import SectionConjecture.LogBound.SeedEstimates.ScalarDemands

/-!
# The measured table at the original order and depth

Trchoice 6–28, 89–104, 397–421. Fix both tables before selecting
the embedding or the wire. The field contains the route coefficients
as well as the transported inputs. The bound used for scalar cost is
the one attached to the ordered fibre of this format.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds Arith
open OAI.AlgebraicGeometry.ZilberPink Transport Adapter GridEstimates
open Construction SeedEstimates
open scoped Grid

variable {v : TourFormats} {h d : ℕ} {B : Scales.Band} {δ₀ Bc L₀ : ℝ}
    {hδ : 0 < δ₀} {hB : 0 ≤ Bc} {s : ScalarFormats}
    {R : v.Reservation h d B hδ hB L₀} (P : TourFormats.ScalarBills R s)
    (len : s.Z → ℕ) (width : s.Z → ℝ) (jets depth : s.Z → ℕ)
    {L : Type} [Finite L] {w : Regime} {D : ℝ}
    {k η : ℝ} {Y : ThermalData k} {δ : s.Z → ℝ}

local notation "M₀" => fun z => branchBound w.C (10 * (jets z + 1)) (depth z)

/-- Apply the two local bounds of the ordered pool. Both field
tests and the two cusp tests hold for the same table and branches. -/
theorem ScalarDay.ordered_charts (paid : ScalarDay w D (P.cost len width (M₀)) Y η δ) (hk : 1 ≤ k)
    (p : L → Pool) (o : L → Extras) (z : L → s.Z) (n : L → ℕ)
    {I : L → Type} [∀ l, Finite (I l)] (t : ∀ l, I l → ChartField)
    (D₀ : s.Z → ℝ) (le : ∀ j, D₀ j ≤ D)
    (ordered : ∀ l, branchBound w.C (p l).tax (n l) ≤ (M₀) (z l) ∧
      ∀ τ : qbar →+* ℂ, (p l).w.s (Emb.ofCompleted none τ) ≤ D₀ (z l)) :
    ∃ F : IntermediateField ℚ qbar, NumberField F ∧
    ∃ b : ∀ l, BranchData (p l) (o l) F.val.toRingHom, ∀ l,
      ChartField.Covers k (t l) (o l) F ∧
      ∀ β, β ∈ Set.Icc η w.βmax →
      ∀ σ : qbar →+* ℂ, (p l).TestedData (o l) (n l) k η σ F.val.toRingHom
        ((b l).branch (pitch k w.C β)) ((M₀) (z l)) ∧
      (p l).Aired σ (fun _ => w.C * k) := by
  obtain ⟨F, nf, b, all⟩ := paid.on_charts t hk p o
  refine ⟨F, nf, b, fun l => ⟨(all l).1, ?_⟩⟩
  intro β hβ σ
  have test := (all l).2 (z l) (n l) β σ (ordered l).1 hβ.2 hβ.1
    (((ordered l).2 σ).trans (le (z l)))
  exact ⟨test, fun _ => test.air false⟩

end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
