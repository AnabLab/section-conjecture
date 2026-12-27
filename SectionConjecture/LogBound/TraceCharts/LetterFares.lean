import SectionConjecture.LogBound.TraceCharts.MovingLeaf
import SectionConjecture.LogBound.TraceCharts.LetterPrice
import SectionConjecture.LogBound.TorusLevels.CuspFare
import SectionConjecture.LogBound.TraceCharts.ArcTransport
import SectionConjecture.LogBound.TraceCharts.DiagramPrice
import SectionConjecture.LogBound.LocalSplitting.ReceiverPrice

/-!
# Storage of a moving letter and its Tate seed before the observation

The known lift, its coefficients, and its substitution fix the gate.
The observation-dependent RayPrice is not needed for this step.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux Arith MarkedCharts MovingGates FullRows OperandSheets
open CompositeHeights (Airy)
open scoped Classical

/-- Both summands of the local cost are visible in the main slope. -/
theorem MovingGates.add_le_newRate {A : Type} (I : Type) [Fintype I] (w : Ink A)
    (C B : Airy qbar) (n : ℕ) (v : Emb qbar) :
    C v + w.s v ≤ newRate I w C B n v := by
  have hn : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  change _ ≤ B v + (C v + infinity v.base + (v.arch _ + w.s v) + v.arch _)
  exact (add_le_add (le_add_of_nonneg_right (infinity_nonneg v.base))
    (le_add_of_nonneg_left (v.arch_nonneg (geo_nonneg _ (fun _ => one_pos))))).trans
      ((le_add_of_nonneg_right (v.arch_nonneg hn)).trans (le_add_of_nonneg_left (B.nonneg v)))

namespace OperandSheets.MovingLeaf.Seed

open TateSeeds HSlots

variable {S : Bottom} {M : MarkedChart S} {W : Coords S} (v : Seed M W)

/-- Use the seed markings at the reference centre. The fare is the one for the
route with the shear erased. Reinstate the original action and permutations. -/
theorem fare [DecidableEq S.A] (fit : v.r.Fit M) (r : ℕ) (hm : v.m = r * v.D) :
    ∃ x : CuspFare Unit, (∀ p, x.zeros p = ∅) ∧
      (∃ (K : ℝ) (T : Finset S.A), 1 ≤ K ∧ ∀ o, x.ink.s o = K * (start T M.q o +
        ∑ i, chord S.C (v.r.centre i) M.q o + fee o ((Nat.card M.G : qbar)⁻¹) +
        wild o.base M.e + CompositeHeights.arcSlope v.r.arc o)) ∧
      ∀ {F : Type} [Field F] [NumberField F] (φ : F →+* qbar) (e : Unit → ℕ+),
        e () = M.e → (∀ i y j, ((v.γ i).1 y).coeff j ∈ Set.range φ) →
        Stored φ (x.budget φ e () v.r.n r v.D) v.series := by
  let u := v.r.withShear (fun _ => Equiv.refl Unit)
  have hu : u.Fit M := ⟨fit.clear, fit.pitch, fit.zero, fit.one⟩
  obtain ⟨K, T, hK, charts⟩ := stored_seed_allLabels W u
  obtain ⟨w, hs, _, h⟩ := charts M hu
  obtain ⟨_, f, store⟩ := h v.γ r
  let x : CuspFare Unit := ⟨w, f, fun _ => ∅⟩
  refine ⟨x, fun _ => rfl, ⟨K, T, hK, hs⟩, fun {F} _ _ φ e he hc => ?_⟩
  have ee : e = fun _ => M.e := by funext i; cases i; exact he
  rw [x.no_zeros φ e () v.r.n r v.D (fun _ => rfl), ee, series, hm]
  exact store v.ρ v.r.shear v.D φ hc _ f.2.envelope.choose_spec.1
    f.2.envelope.choose_spec.2.1 f.2.envelope.choose_spec.2.2

end OperandSheets.MovingLeaf.Seed
end SectionConjecture.LogBound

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

local notation "N₁" => C.P.Cover B.ring

variable [DecidableEq J]

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
variable {b₀ N₀ d₀ : ℕ} {Port : Type}

open Arith LocalSplitting FullRows Specialize EndpointBase Receiver

local notation "xb" => R.coverReading allPaths allFrames allLevels Prod.snd

namespace SheetLeaf

variable {R paths frames levels} (x : R.SheetLeaf paths frames levels b₀ N₀ d₀ Port)
  (u : (⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
  (h₀ : 1 ≤ b₀)

local notation "blk" => x.moving.i
local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames blk) b₀)
local notation "M₀" => R.marked (frames blk) h₀ x.moving.hi (RingHom.comp (xb u) R.coverBase)
local notation "marks" => R.sampledRoute paths frames levels u blk h₀ x.moving.hi
  x.moving.pr x.moving.g x.moving.shear

variable {k₁ A₁ X₁ I₁ : Type} [Field k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

local notation "s₁" => u₁.plug (L₁.increments U₀ (π.comp R.coverBase))

open OperandSheets HSlots
open CompositeHeights (Airy)

variable [Algebra.Etale (MvPolynomial X₁ k₁) A₁]

/-- The algebraic price condition. No condition on a complex embedding. -/
def Fitted (w : Ink (U₀).Var) (e : J₁ → ℕ+) (B₁ : Airy qbar)
    (n₁ : ℕ) (T₁ : Option Nat.Primes → Finset J₁) : Prop :=
  (s₁).Fits (rootOrders M₀ U₀) e none w
    ((s₁).after I₁ w (L₁.feasible U₀ (π.comp R.coverBase)).lowest B₁ n₁ T₁)

/-- The same substituted chart stores the moving series before any complex
embedding is selected. Keep its exact slope and the reserved zero set. -/
theorem moving_fare {w : Ink (U₀).Var} (hl : x.LitAt u h₀ w)
    {e : J₁ → ℕ+} {B₁ : Airy qbar} {n₁ : ℕ} {T₁ : Option Nat.Primes → Finset J₁}
    (fit : x.Fitted u h₀ L₁ π u₁ w e B₁ n₁ T₁)
    (hT : ∀ p, T₁ p ⊆ d₁.free) (r : ℕ) (hm : x.moving.m = r * x.moving.d) :
    ∃ m : CuspFare J₁, m.zeros = T₁ ∧
      m.ink = (s₁).after I₁ w (L₁.feasible U₀ (π.comp R.coverBase)).lowest B₁ n₁ T₁ ∧
      ∀ {F : Type} [Field F] [NumberField F] (φ : F →+* qbar),
        x.InField u h₀ L₁ π u₁ (Set.range φ) →
        Stored φ (m.budget φ e d₁.cusp x.moving.l r x.moving.d)
          (x.formal u h₀ L₁ π u₁ hl) := by
  let v := (L₁.feasible U₀ (π.comp R.coverBase)).lowest
  have z := u₁.plug_zero (L₁.increments U₀ (π.comp R.coverBase)) w v B₁ n₁ T₁ hT
  obtain ⟨f, store⟩ := stored_gate_subst_zero_allLabels
    (hl x.moving.pr x.moving.shear marks) fit r T₁ z.1 z.2
  let m : CuspFare J₁ := ⟨(s₁).after I₁ w v B₁ n₁ T₁, f, T₁⟩
  refine ⟨m, rfl, rfl, fun {F} _ _ φ hc => ?_⟩
  unfold formal
  rw [hm]
  exact store x.moving.act x.moving.shear x.moving.d φ hc.1 hc.2 _
    f.2.envelope.choose_spec.1 f.2.envelope.choose_spec.2.1 f.2.envelope.choose_spec.2.2

end SheetLeaf
end BlockModel
end SectionConjecture.LogBound.TraceCharts
end
