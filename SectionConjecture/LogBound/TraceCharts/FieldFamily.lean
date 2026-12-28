import SectionConjecture.LogBound.TraceCharts.LetterPrice

/-!
# A coefficient field for all window letters

Trchoice 22–28 and trmark 465–483. At one position the level copy and
the vertex belong to finite sets. The length of the walk and the type
of letters need no bound to make this choice of field.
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

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
variable {b₀ N₀ d₀ : ℕ} {Port : Type}

open Arith LocalSplitting FullRows Specialize EndpointBase Receiver

local notation "xb" => R.coverReading allPaths allFrames allLevels Prod.snd

namespace SheetLeaf

section One

variable {R paths frames levels} (x : R.SheetLeaf paths frames levels b₀ N₀ d₀ Port)
  (u : (⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
  (h₀ : 1 ≤ b₀)

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

/-- Fix a single field before choosing the walk, the shear, the
translation of each marked frame or the complex embedding. -/
theorem field_all [Finite Λ₀] [Finite J]
    [Algebra.Etale (MvPolynomial X₁ k₁) A₁] [FiniteDimensional ℚ E₁] :
    ∃ V : IntermediateField ℚ qbar, FiniteDimensional ℚ V ∧
      ∀ x : R.SheetLeaf paths frames levels b₀ N₀ d₀ Port, x.InField u h₀ L₁ π u₁ V := by
  let key := {i // b₀ ≤ levels i} × J
  let frame (t : key) := BlockFrames.level (frames t.1.val) b₀
  let W (t : key) := R.M.D.coords R.M.line R.M.cusp (frame t)
  let M (t : key) := R.marked (frames t.1.val) h₀ t.1.property ((xb u).comp R.coverBase)
  let r (t : key) := (R.spread (frame t)).route (l := 0) (fun _ => t.2)
    (fun _ => Equiv.refl Unit)
  choose V hV hγ hU using fun t : key =>
    L₁.formal_field (W t) (π.comp R.coverBase) u₁ (M t) (r t)
  have : ∀ t, FiniteDimensional ℚ (V t) := hV
  refine ⟨⨆ t, V t, IntermediateField.finiteDimensional_iSup_of_finite, fun x => ?_⟩
  let t (j : Fin (x.moving.l + 1)) : key := (⟨x.moving.i, x.moving.hi⟩, x.moving.pr j)
  constructor
  · intro j y a
    let γ : (r (t j)).Markings (M (t j)) (W (t j)) := fun _ =>
      R.sampledRoute paths frames levels u x.moving.i h₀ x.moving.hi
        x.moving.pr x.moving.g x.moving.shear j
    exact le_iSup V (t j) (hγ (t j) γ 0 y a)
  · exact fun j hj a => le_iSup V (t 0) (hU (t 0) j hj a)

end One

variable {R paths frames levels} {Ω : Type} [Finite Ω]
  (u : Ω → (⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
  (h₀ : 1 ≤ b₀)
  {k₁ A₁ X₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Algebra.Etale (MvPolynomial X₁ k₁) A₁] {p₁ : Ω → A₁ →+* qbar}
  {I₁ J₁ : Ω → Type} [∀ i, Fintype (I₁ i)] [∀ i, Fintype (J₁ i)]
  {η : ∀ i, X₁ → Option (I₁ i)} (L₁ : ∀ i, Receiver.Lift k₁ (p₁ i) (η i))
  (π : C.P.Cover B.ring →+* A₁)
  {E₁ : Ω → IntermediateField ℚ qbar} [∀ i, FiniteDimensional ℚ (E₁ i)]
  {d₁ : ∀ i, Axes (J₁ i)} (u₁ : ∀ i, Axes.Inputs (d₁ i) (E₁ i) (I₁ i))

/-- Include the seed field and simultaneously cover both orders of all
labels. The indices can be the disjoint union of the two marking sets
over the labels. A later enlargement of the field is harmless. -/
theorem field_family [Finite Λ₀] [Finite J] (seed : IntermediateField ℚ qbar)
    [FiniteDimensional ℚ seed] :
    ∃ V : IntermediateField ℚ qbar, FiniteDimensional ℚ V ∧ seed ≤ V ∧
      ∀ U : Set qbar, (V : Set qbar) ⊆ U → ∀ i,
        ∀ x : R.SheetLeaf paths frames levels b₀ N₀ d₀ Port, x.InField (u i) h₀ (L₁ i) π (u₁ i) U := by
  choose F hF h using fun i => field_all (N₀ := N₀) (d₀ := d₀) (Port := Port)
    (u i) h₀ (L₁ i) π (u₁ i)
  have : ∀ i, FiniteDimensional ℚ (F i) := hF
  refine ⟨seed ⊔ ⨆ i, F i, inferInstance, le_sup_left, fun U hu i x => ?_⟩
  have hmem : (F i : Set qbar) ⊆ U := fun _ hv =>
    hu (((le_iSup F i).trans (le_sup_right (a := seed))) hv)
  exact ⟨fun j y a => hmem ((h i x).1 j y a), fun j hj a => hmem ((h i x).2 j hj a)⟩

end SheetLeaf
end BlockModel
end SectionConjecture.LogBound.TraceCharts
