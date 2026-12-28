import SectionConjecture.LogBound.SeedEstimates.PairedLine
import SectionConjecture.LogBound.PriceChange.ResetEntry
import SectionConjecture.LogBound.SeedEstimates.SlotDelivery
import SectionConjecture.LogBound.SeedEstimates.ReadingFormat

/-!
# The observed pair with its original programs and two charts

Trchoice 348–425, trmark 189–220 and trcal 114–189. Assemble the pair
on the paid moving disk and on the specified scalar paths. Keep both
maps on the band. The comparison of programs is the one used by
`IssuedRead` and includes both input preparations.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice HodgeState Transport.PeriodCalibration
open MarkedCharts MovingGates MumfordTate.Spec ArchSlice
open scoped Grid Alphabet

local instance ticketPairInterpolationSystem : InterpolationSystem := recovery.sky
local instance ticketPairOriginalSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance ticketPairArenaFacts : Arena.Facts := Arena.Facts.holds

section
variable {B : Type} [Fintype B] {ι : B → Type} [∀ b, Fintype (ι b)]
    [∀ b, DecidableEq (ι b)] {k J ε : ℝ} (v : Moving ι k J ε)
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {A : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ A} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    (I : a.c.fuel.SynchronizedShift a.c.fuel.A)
    (W : GridW (retained a) v.temp) (φ : ℂ → ℝ → HodgeState.Flags ι v.R)
    (arg : Spin → ℝ) (reg : Regime)

local notation "notes" => v.marks φ arg
local notation "bound" => wireBound ι v.N J

open Grid

set_option maxHeartbeats 400000 in
/-- The two chart maps and the ordered programs of the physical
marking survive assembly, before the comparison with the split. Use the same arithmetic
letters and embeddings for every visit of a repeated bin. -/
theorem pair_reading {e η G err ρ H D₁ : ℝ} {M rank N₀ h det L : ℕ}
    {D₀ H₀ u t₀ C₀ : ℝ} {m n₀ jets : ℕ}
    (ready : Ready k v.m v.p) (he : 0 < ε) (hJ : 0 ≤ J)
    (power : v.ℓ.S true = k ^ e) (exponent : e ≤ reg.βmax)
    (inner : ∀ β ≤ reg.βmax, ∀ s : ℂ, ‖s‖ ≤ Real.exp (-reg.C * k) → s ∈ specDom (k ^ β))
    (span : Lengths.span ((v.N : ℝ) * v.N) v.temp.width J (ε / 4) ≤ reg.L)
    (rate : 0 < ρ)
    (small : v.temp.width * (2 * bound + v.temp.width) * (2 * √bound * ρ) ≤
      ((v.bill L D₁ M).e / 2) ^ 2)
    (price : Paired.PricedEntry ι (v.bill L D₁ M) η G v.A
      (J + v.temp.width) err D₀ H₀ u t₀ C₀ m n₀ jets h
      (Wire.formatRows ι det) a.c.fuel)
    (grades : AllGrades ι W N₀ v.budget.η)
    (fits : ∀ θ b K q, let x := (notes) θ b K q
      x.Regular ∧ x.B.L < N₀)
    (card : ∀ b, Fintype.card (ι b) ≤ rank)
    (pair : ∀ b : TensorBand, Fintype.card b.n ≤ rank →
      ∀ A : Pairing b.n, A.L < N₀ → PairingBounds b A W D₁ (err * η) h)
    {Tag : B → Type} {T : (Σ b, Tag b) → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {β : ∀ j, MarkedBlock (P j) (ι j.1)}
    (E : ∀ j, ArchChart (β j)) (V : ∀ j, Set (T j)) (large : D₁ ≤ H)
    (grid : OnGrid ι v.N W J (v.bill L D₁ M).e ρ
      (Located (ι := ι) E V H k))
    (wires : ∀ b (g : Bin v.R b), Occupied v.p b g → Wire ⟨Groups.FI.of (ι b), g.r⟩ v.ℓ v.σ)
    (u₀ : ∀ b g h, (wires b g h).Letters)
    (write : v.r = rowFamily v.p wires u₀)
    (issue : ∀ b g h, (wires b g h).Issued k D₀ H₀ u t₀ C₀ m n₀ jets)
    (card₀ : ∀ b g occ, (wires b g occ).S.C.holes.card ≤ h)
    (deep : ∀ b g occ, Moving.firstJets ≤ (wires b g occ).C)
    (tours : SlotTours (ι := ι) v.p wires u₀ E V k v.temp.width D₁ L det N₀ (notes))
    (y : ℂ → a.c.fuel.A v.Y)
    {c : ℕ} {C' κ ξ : ℝ} (lower : ((c + 3 : ℕ) : ℝ) ≤ C') (upper : C' ≤ reg.C)
    (paid : SpecAt v.temp.width k (v.ℓ.S true) C' (ε / 16)
      (fun s u => v.m.sample v.temp.width (v.reads W φ s u)) y (Set.range arg))
    {X X' : Type} [AddCommGroup X] [AddCommGroup X']
    (pt : a.c.fuel.A X) (eM : X ≃+ v.Y)
    (root : dist (y 0) (run eM.toEquiv pt) ≤ κ * √(Real.log k))
    (cost : κ ≤ ξ / 512 * ScaleCap.width)
    (η' : ℝ) (scalar : Program k η' J ε)
    (paths : ∀ z, CuspPath.Family scalar.P scalar.o scalar.d (band scalar.ι scalar.p z))
    (cusp : scalar.mesh = tateMesh paths)
    [∀ b, Fintype (scalar.ι b)] [∀ b, DecidableEq (scalar.ι b)]
    (ω : ℤ → ComplexState a.c.fuel.A scalar.temp Unit)
    (x : Spin → HodgeState.Flags scalar.ι scalar.R) (f : HodgeState.Flags scalar.ι scalar.R)
    {δ : ℝ} (hd : 0 ≤ δ)
    (mark : ∀ θ b r g, (f b r g).m = (x θ b r g).m)
    (close : ∀ θ b r g, dist ((f b r g).roll ω) ((x θ b r g).roll ω) ≤ δ)
    (room : √(Nat.card scalar.m.src.J : ℝ) * δ ≤ ε / 16 * √(Real.log k))
    (height : 0 ≤ scalar.ℓ.S true)
    (still : ∀ θ, (HodgeState.states ω (x θ)).Still scalar.temp.width
      (scalar.budget.η * Real.log k))
    (fixed : scalar.Calibration (retained a) I (fun θ => HodgeState.states ω (x θ)))
    (movingWidth : v.temp.width ≤ ScaleCap.width)
    (scalarWidth : scalar.temp.width ≤ ScaleCap.width)
    (eA : X' ≃+ scalar.Y)
    (original : EntryPrograms k J ε)
    (read : entryPrograms v scalar = original)
    {B' : Type} [Fintype B'] {ι' : B' → Type} [∀ b, Finite (ι' b)]
    (blocks : B = B') (columns : HEq ι ι') :
    ∃ q : ArchSlice.Paired a ι' I reg η J ε e G M,
      entryPrograms q.moving q.scalar = original ∧
      (∃ p : ArchSlice.Paired a ι I reg η J ε e G M, HEq q p ∧
        p.move.L = L ∧ p.move.D = D₁ ∧ p.move.δ = err) ∧
      ∃ (j : X ≃+ q.moving.Y) (j' : X' ≃+ q.scalar.Y),
        HEq j eM ∧ HEq j' eA ∧
        q.moving.temp.width ≤ ScaleCap.width ∧ q.scalar.temp.width ≤ ScaleCap.width ∧
        dist (q.y 0) (run j.toEquiv pt) ≤ ξ / 512 * (ScaleCap.width * √(Real.log k)) := by
  obtain ⟨⟨issued⟩, holes, depth, letters, walk⟩ :=
    rowFamily.deliver (ι := ι) (D₁ := D₁) (L := L) (det := det) (N := N₀)
      v.p wires u₀ E V v.r write issue card₀ deep
  obtain ⟨_, geom, defect, cal, hL, hD, herr, _, _⟩ :=
    paired_on_line v I W φ arg reg ready he hJ power exponent inner span rate small price
      grades fits card pair E V large grid issued holes letters (fun z _ => depth z)
      (walk _ _ tours) y lower upper paid
      (run eM.toEquiv pt) root cost η' scalar paths cusp ω x f hd mark close room height still fixed
  let p := ArchSlice.Paired.assemble (a := a) (I := I) (w := reg)
    v η' scalar power exponent span (v.reads W φ) arg y geom defect cal
    paths cusp ω x f hd mark close room height still fixed
  have pin : dist (p.y 0) (run eM.toEquiv pt) ≤ ξ / 512 * (ScaleCap.width * √(Real.log k)) := by
    refine root.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right cost (Real.sqrt_nonneg _)
  obtain ⟨q, same, program, maps⟩ :=
    ArchSlice.Paired.at_format a p blocks columns pt eM eA movingWidth scalarWidth pin
  exact ⟨q, program.trans read, ⟨p, same, hL, hD, herr⟩, maps⟩

end
end SectionConjecture.LogBound.SeedEstimates.M5
