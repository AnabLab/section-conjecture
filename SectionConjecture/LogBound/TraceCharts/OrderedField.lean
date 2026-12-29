import SectionConjecture.LogBound.FullRows.PointRows
import SectionConjecture.LogBound.TraceCharts.FieldFamily
import SectionConjecture.LogBound.TraceCharts.OrderedSheets
import SectionConjecture.LogBound.LocalSplitting.ReceiverArguments

/-!
# One coefficient field for both orders on the issued grid

Trchoice 22–28 and trmark 465–483. Use the same coefficient embedding
for all labels and both substitutions. The number field contains
the seed coefficients and the prescribed Fourier root before any
choice of window letters.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)
open PriceRows RowLaws FullRows SignedSamples
open Schanuel.ThermalPrice Groups FourierGates Arith

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

variable [DecidableEq J]


open LocalSplitting Receiver
local notation "N₁" => C.P.Cover B.ring
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))

variable {Label : Type} [Finite Label]
  {Γ : Label → Type} [∀ a, Fintype (Γ a)] [∀ a, Nonempty (Γ a)]
  {X₁ Y₁ : Type} [Fintype X₁] [Fintype Y₁]
  {A₁ : Type} [CommRing A₁] [Algebra (MvPolynomial (X₁ ⊕ Y₁) k) A₁]
  [Algebra.Etale (MvPolynomial (X₁ ⊕ Y₁) k) A₁]

/-- The two coefficient inclusions required by the moving prices, at every
issued mark and at any later enlargement of the ground number field. -/
theorem ordered_field [Finite Λ₀] [Finite J]
    {b₀ N₀ d₀ : ℕ} {Port : Type} (h₀ : 1 ≤ b₀)
    (π : N₁ →+* A₁) (χ : Label → k →+* qbar)
    (b₂ : Label → Localization.Away C.P.d →+* k)
    (ra : ∀ a, MarkingOrder (Γ a) (fun x : Sol C.P.zeroPoint N₁ => Sol x.toRingHom Towers))
    (rb : ∀ a, MarkingOrder (Γ a) (fun x : Sol (b₂ a) N₁ => Sol x.toRingHom Towers))
    {qa qb : ∀ a, Γ a → A₁ →+* qbar}
    (la : ∀ a i, Lift k (qa a i) (some : X₁ ⊕ Y₁ → Option (X₁ ⊕ Y₁)))
    (lb : ∀ a i, Lift k (qb a i) (freeze (X := X₁) (I := Y₁)))
    {L₁ L₂ : Type} [Fintype L₁] [Fintype L₂] {d₁ : Axes L₁} {d₂ : Axes L₂}
    {Ea Eb : Label → IntermediateField ℚ qbar}
    [∀ a, FiniteDimensional ℚ (Ea a)] [∀ a, FiniteDimensional ℚ (Eb a)]
    (ua : ∀ a, Axes.Inputs d₁ (Ea a) (X₁ ⊕ Y₁)) (ub : ∀ a, Axes.Inputs d₂ (Eb a) Y₁)
    (seed : IntermediateField ℚ qbar) [FiniteDimensional ℚ seed]
    [NeZero d₀] {ζ : qbar} (hζ : IsPrimitiveRoot ζ d₀) :
    ∃ V : IntermediateField ℚ qbar, FiniteDimensional ℚ V ∧ seed ≤ V ∧
      (∃ z : V, (z : qbar) = ζ ∧ IsPrimitiveRoot z d₀) ∧
      ∀ {K₁ : Type} [Field K₁] (ι₁ : K₁ →+* qbar), (V : Set qbar) ⊆ Set.range ι₁ →
      ∀ a, (∀ j, ∀ x : R.SheetLeaf paths frames levels b₀ N₀ d₀ Port,
        x.InField (orderedSheet C.P.zeroPoint (χ a) (ra a) j) h₀
          (la a ((ra a).lift j)) π (ua a) (Set.range ι₁)) ∧
        (∀ j, ∀ x : R.SheetLeaf paths frames levels b₀ N₀ d₀ Port,
        x.InField (orderedSheet (b₂ a) (χ a) (rb a) j) h₀
          (lb a ((rb a).lift j)) π (ub a) (Set.range ι₁)) := by
  have hi : IsIntegral ℚ ζ := (hζ.isIntegral (NeZero.pos d₀)).tower_top
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ}) :=
    IntermediateField.adjoin.finiteDimensional hi
  obtain ⟨F, hF, hs, ha⟩ := SheetLeaf.field_family (N₀ := N₀) (d₀ := d₀) (Port := Port)
    (R := R) (paths := paths) (frames := frames) (levels := levels)
    (fun z : Σ a, Fin (ra a).marks => orderedSheet C.P.zeroPoint (χ z.1) (ra z.1) z.2) h₀
    (fun z => la z.1 ((ra z.1).lift z.2)) π (fun z => ua z.1) (seed ⊔ IntermediateField.adjoin ℚ {ζ})
  obtain ⟨V, hV, hFV, hb⟩ := SheetLeaf.field_family (N₀ := N₀) (d₀ := d₀) (Port := Port)
    (R := R) (paths := paths) (frames := frames) (levels := levels)
    (fun z : Σ a, Fin (rb a).marks => orderedSheet (b₂ z.1) (χ z.1) (rb z.1) z.2) h₀
    (fun z => lb z.1 ((rb z.1).lift z.2)) π (fun z => ub z.1) F
  have hz : ζ ∈ V := ((le_sup_right.trans hs).trans hFV)
    (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  refine ⟨V, hV, (le_sup_left.trans hs).trans hFV,
    ⟨⟨ζ, hz⟩, rfl, FullRows.isPrimitiveRoot_mk hz hζ⟩, ?_⟩
  intro K₁ _ ι₁ h a
  exact ⟨fun j => ha _ (fun _ hy => h (hFV hy)) ⟨a, j⟩, fun j => hb _ h ⟨a, j⟩⟩

end BlockModel
end SectionConjecture.LogBound.TraceCharts
