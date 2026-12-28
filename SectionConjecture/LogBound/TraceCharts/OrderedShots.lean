import SectionConjecture.LogBound.TraceCharts.ListedShot
import SectionConjecture.LogBound.PriceChange.IssuedRoles

/-!
# Price both complete marked lists in the H layout

Trchoice 34–60, 89–97 and trmean 190–268. After fixing the two menus
one can choose a single pair of lifts for each label and use it for every
occurrence. The arc substitution uses the original time and error variables.
The order supplied to each shot is the pullback along its actual placement.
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

open LocalSplitting Receiver Pullback Radial Ground OperandSheets HSlots

variable [DecidableEq J] [Finite J]
  {A₁ : Type} [CommRing A₁] [Algebra k A₁]
  (m : Localization.Away C.P.d →+* A₁) {X₁ Y₁ : Type} [Fintype X₁] [Fintype Y₁]
  (a₁ : X₁ ⊕ Y₁ → A₁) (he : (MvPolynomial.aeval (R := k) a₁).toRingHom.Etale)
  (p₀ : A₁ →ₐ[k] k) (hm : p₀.toRingHom.comp m = C.P.zeroPoint)
  {p₁ : Nat.Primes} {b₀ : ℕ}

local notation "N₁" => C.P.Cover B.ring
local notation "ringC" => Pullback.Cover m N₁
local notation "π" => fromCover m N₁
local notation "Towers" ls =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (ls (Prod.fst t)) (Prod.snd t))


open Schanuel.Presentation Schanuel.Circuit DiagramBounds Seating Arena
open SeedCompilation Transport Adapter Construction BoundaryCosts LeafGates
open PriceChange.RoleSlots
open scoped Grid Alphabet

set_option maxHeartbeats 400000 in
/-- Choose one lift per base index before the layout is read. Both
lists are priced over the entire labelled fibre, including labels
that will later fail the acceptance test. -/
theorem ordered_shots (h₀ : 1 ≤ b₀) (ls : Λ₀ → ℕ)
    {Label : Type} (χ : Label → k →+* qbar) (b₂ : Label → Localization.Away C.P.d →+* k)
    {Γ : Label → Type} [∀ a, Fintype (Γ a)] [∀ a, Nonempty (Γ a)]
    (ra : ∀ a, MarkingOrder (Γ a) (fun x : Sol C.P.zeroPoint N₁ => Sol x.toRingHom (Towers ls)))
    (rb : ∀ a, MarkingOrder (Γ a) (fun x : Sol (b₂ a) N₁ => Sol x.toRingHom (Towers ls)))
    (qb : ∀ a, Γ a → ringC →+* qbar)
    {Δ : Type} [Fintype Δ] [DecidableEq Δ] {Ea Eb : IntermediateField ℚ qbar}
    (uA : Axes.Inputs ((wireAxes (Δ := Δ)).right (Option Δ)) Ea (X₁ ⊕ Y₁))
    (uB : Axes.Inputs (wireAxes (Δ := Δ)) Eb Y₁) (ord : Orders)
    (p' : Nat.Primes) (c₂ n₂ : ℕ) (rate : CompositeHeights.Airy qbar)
    {ι' : Type} (seed : ι' → SeedBase) (c₀ l₀ κ : ℕ) (C₀ : ℝ)
    (support : R.OrderedMenus paths frames m a₁ he p₀ hm h₀ ls χ b₂ ra rb qb uA uB
      ord.extra (ord.common ∘ wire) none p' c₂ n₂ rate seed c₀ l₀ κ C₀) :
  let := Pullback.coordinates (k := k) m N₁ a₁
  have := C.P.etale B.ring
  have := cover_etale m N₁ a₁ he
  let qa := fun a j => Pullback.origin m p₀ (χ a) ((Pullback.fibre m p₀ hm).symm ((ra a).base j))
  let ma := fun o : Σ a, Fin (ra a).marks => orderedSheet C.P.zeroPoint (χ o.1) (ra o.1) o.2
  let mb := fun o : Σ a, Fin (rb a).marks => orderedSheet (b₂ o.1) (χ o.1) (rb o.1) o.2
  ∃ (la : ∀ a j, Receiver.Lift k (qa a j) (some : X₁ ⊕ Y₁ → Option (X₁ ⊕ Y₁)))
    (lb : ∀ a j, Receiver.Lift k (qb a j) (freeze (X := X₁) (I := Y₁))),
  ∀ (a : Label) {Ω : Type} {band : Ω → TensorBand}
    (f : ∀ j, R.BeltSource paths frames ls b₀ (band j)),
    (∀ j, ord.em.val = Nat.card (GL (Ix × Ix) (ZMod (2 ^ ls (f j).i)))) →
    ∀ (ℓA ℓB : PrescribedBranch ℂ), ord.em = ℓA.d → ord.em = ℓB.d →
    (∀ i : Fin (ra a).marks, ∃ pay : ∀ j, R.ShotPrice paths frames ls (ma ⟨a, i⟩)
      (f j).i h₀ (f j).hi (la a ((ra a).lift i)) π uA (ord.arc ∘ arcWire) ℓA,
      ∀ j, (pay j).slots = SheetLeaf.timeOnly p' none ∧
        (pay j).lifts = rate ∧ (pay j).degree = n₂ ∧
        ∀ v : Emb qbar, v.base = some p' →
          (pay j).change v + (pay j).ink.s v ≤ c₂ * Real.log p'.val) ∧
    ∀ i : Fin (rb a).marks, ∃ pay : ∀ j, R.ShotPrice paths frames ls (mb ⟨a, i⟩)
      (f j).i h₀ (f j).hi (lb a ((rb a).lift i)) π uB (ord.common ∘ wire) ℓB,
      ∀ j, (pay j).slots = (fun _ => ∅) ∧
        (pay j).lifts = CompositeHeights.Airy.arch 0 le_rfl ∧ (pay j).degree = n₂ := by
  intro alg het he' qa ma mb
  obtain ⟨la, lb, menuA, menuB, FA, FB, left, right, _⟩ := support
  refine ⟨la, lb, ?_⟩
  intro a Ω band f hc ℓA ℓB hA hB
  constructor
  · intro i
    choose pay hpay using fun j =>
      listed_shot (f j) left ⟨a, i⟩ (ord.arc ∘ arcWire) ord.wire_orders (hc j) hA
    exact ⟨pay, fun j => ⟨(hpay j).1, (hpay j).2.1, (hpay j).2.2.1, (hpay j).2.2.2.2⟩⟩
  · intro i
    choose pay hpay using fun j =>
      listed_shot (f j) right ⟨a, i⟩ (ord.common ∘ wire) rfl (hc j) hB
    exact ⟨pay, fun j => ⟨(hpay j).1, (hpay j).2.1, (hpay j).2.2.1⟩⟩

end BlockModel
end SectionConjecture.LogBound.TraceCharts
end
