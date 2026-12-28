import SectionConjecture.LogBound.CatalogueLevels.PacketCharts
import SectionConjecture.LogBound.CatalogueLevels.ChartReserve
import SectionConjecture.LogBound.PriceChange.ResetEntry
import SectionConjecture.LogBound.PriceChange.HLayout

/-!
# Reserve the field of the programs before measuring a packet

Trchoice 6–28, 394–421 and trsync 1–20. The finite table contains
all the routes, series and scalar offsets used by the packet. After
fixing the field, each issued program can be read at any observation
with its own unchanged scalar depths and its original branch.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Transport Adapter GridEstimates
open Transport.Port (arch)
open Construction SeedEstimates SeedEstimates.ArchSlice
open scoped Grid

variable {v : TourFormats} {h d : ℕ} {B : Scales.Band} {δ₀ Bc L₀ : ℝ}
    {hδ : 0 < δ₀} {hB : 0 ≤ Bc} {s : ScalarFormats}
    {R : v.Reservation h d B hδ hB L₀} (P : TourFormats.ScalarBills R s)
    (len : s.Z → ℕ) (width : s.Z → ℝ) (jets depth : s.Z → ℕ)
    {L : Type} [Finite L] {D : ℝ} {δ : s.Z → ℝ} {w : Regime}

local notation "M₀" => fun z => branchBound w.C (10 * (jets z + 1)) (depth z)

/-- The same reservation works for all occurrences and all embeddings.
A scalar wire can use several seeds from the common pool. No local bound
on a newly chosen coefficient field is used. -/
theorem ChartField.packet {I : L → Type} [∀ l, Finite (I l)]
    (t : ∀ l, I l → ChartField) (p : L → Pool) (o : L → Extras) (z : L → s.Z)
    (tax : ∀ l, (p l).tax ≤ 10 * (jets (z l) + 1))
    (localBound : ∀ l σ, (p l).w.s (arch σ) ≤ D) :
    ∃ F : IntermediateField ℚ qbar, NumberField F ∧
      ∀ E : IntermediateField ℚ qbar, F ≤ E →
        ∃ _b : ∀ l, BranchData (p l) (o l) E.val.toRingHom,
        ∀ {k J ε : ℝ} (l : L) (x : EntryPrograms k J ε),
          (∀ j, ∃ i, (x.moving.r j).routeTest ⊆ (t l i).route ∧
            ∀ a ∈ (x.moving.r j).s.moved, ∀ e, ((x.moving.r j).s.U a).coeff e ∈ (t l i).E) →
          x.scalar.o = o l →
          x.Over E.val.toRingHom ∧
          (x.scalar.P = p l → x.scalar.d ≤ depth (z l) → x.scalar.ℓ.d = x.scalar.P.e →
          (E : Set qbar) ⊆ Set.range x.scalar.φ →
          ∀ {Y : ThermalData k}, ScalarDay w D (P.cost len width (M₀)) Y x.η' δ →
          1 ≤ k → ∀ β ∈ Set.Icc x.η' w.βmax, k ^ β ≤ x.scalar.ℓ.S true →
          x.scalar.ℓ.S true ≤ x.scalar.ℓ.S false → x.scalar.ℓ.S false ≤ w.C * k →
          ∀ a : HRead x.moving, let q := a.scalar x.scalar
            q.P.TestedData q.o q.d k x.η' q.σ q.φ q.ℓ ((M₀) (z l))) := by
  obtain ⟨F, nf, reserve⟩ := ChartField.reserve t p o
  refine ⟨F, nf, ?_⟩
  intro E he
  obtain ⟨⟨b⟩, fits⟩ := reserve E he
  refine ⟨b, ?_⟩
  intro k J ε l x wire offsets
  obtain ⟨route, cover, input⟩ := fits k l x.moving wire
  refine ⟨⟨route, by rw [offsets]; exact cover, input⟩, ?_⟩
  intro pool small ord incl Y paid hk β hβ lo order hi a
  refine ScalarDay.packet_charts P len width jets depth paid hk p o z tax localBound l
    (a.scalar x.scalar) pool offsets small ord ?_ β hβ lo order hi
  intro u hu
  obtain ⟨c, rfl⟩ := cover hu
  exact incl c.property

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
