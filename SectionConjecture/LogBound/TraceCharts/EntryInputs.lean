import SectionConjecture.LogBound.TraceCharts.IssuedObservation
import SectionConjecture.LogBound.TraceCharts.LetterFares
import SectionConjecture.LogBound.TraceCharts.ArcScale
import SectionConjecture.LogBound.TraceCharts.OrderedField

/-!
# Inputs to the issued prices before accepting an observation

At the translated point the algebraic marking exists even when no
complex reading lands in the prescribed compact. At the origin one
uniform scale pays for the receiver and marking over the reserved prime.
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

variable {Λ₀ : Type}
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

local notation "N₁" => C.P.Cover B.ring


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
local notation "X₀" => R.spread (BlockFrames.level (frames blk) b₀)
open CompositeHeights (Airy)

section Common

/-- Price the whole diagram over the algebraic marked centre.
This needs neither a compact witness nor any particular embedding. -/
theorem lit_before_draw [Finite J] [Nonempty J] :
    ∃ w : Ink (U₀).Var, x.LitAt u h₀ w := by
  let := Fintype.ofFinite J
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := J)).ne'
  let j := (Fintype.equivFinOfCardEq hd).symm
  let r := (X₀).route j (fun _ => Equiv.refl Unit)
  have fit {l : ℕ} {Y₀ : Type} (pr : Fin (l + 1) → J)
      (sh : Fin (l + 1) → Equiv.Perm Y₀) :=
    (X₀).route_fit (M := M₀) (qbar.subtype.comp (xb u)) qbar.subtype rfl pr sh
  have hr : r.Fit M₀ := fit _ _
  obtain ⟨_, _, _, H⟩ := lit_route_budget U₀ r
  obtain ⟨w, _, _, hw⟩ := H M₀ hr
  exact ⟨w, fun pr sh => (X₀).lit_of_surjective j j.surjective hr hw pr sh (fit pr sh)⟩

variable {k₁ A₁ X₁ I₁ : Type} [Field k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Algebra.Etale (MvPolynomial X₁ k₁) A₁] [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] (E₁ : IntermediateField ℚ qbar) {d₁ : Axes J₁}

/-- Any choice of n works on the common side. Use n = 0 if a minimal
slope is wanted. There are no slots of zero slope here. -/
theorem common_fitted (e : J₁ → ℕ+) (δ : I₁ → J₁) (hd : ∀ i, δ i ∈ d₁.free)
    (hc : (e d₁.cusp).val = Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels x.moving.i))))
    (hs : e d₁.sigma = 1) (w : Ink (U₀).Var) (n₁ : ℕ) :
    x.Fitted u h₀ L₁ π (Axes.common E₁ e δ hd) w e (Airy.arch 0 le_rfl) n₁ (fun _ => ∅) :=
  Axes.common_fits E₁ e δ hd (L₁.increments U₀ (π.comp R.coverBase)) M₀ w
    (Subtype.ext hc) hs (L₁.feasible U₀ (π.comp R.coverBase)).lowest _ n₁ _
    (by simp) (L₁.feasible U₀ (π.comp R.coverBase)).bound

end Common

section Arc

open Radial Ground

variable {k₁ A₁ X₁ X₂ Y₂ : Type} [Field k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Algebra.Etale (MvPolynomial X₁ k₁) A₁] [Fintype X₂] [Fintype Y₂] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option (X₂ ⊕ Y₂)} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {F V₁ D₂ : Type} [Field F] {φ : F →+* qbar} {v : Emb qbar} {p₂ : Nat.Primes}
  {b₂ : ℕ} (U₂ : Rule φ v p₂ b₂)
  [Fintype D₂] {a₂ : ℕ} {H₂ L₂ : ℝ}
  (ww : V₁ → ℕ) (c₂ : ℕ) (P₂ : Ground.Chart φ V₁ D₂ a₂ H₂ L₂)
  (y₂ : D₂ → Small φ v U₂.t b₂)
  {A₂ B₂ : Type} [Fintype A₂] [Fintype B₂] {d₂ : Axes B₂}
  (E₁ : IntermediateField ℚ qbar) (hE : ∀ x, φ x ∈ E₁)
  (eA : A₂ → ℕ+) (e : B₂ → ℕ+) (t : A₂) (r : X₂ → A₂)
  (n₁ : ℕ) (slot : X₂ → V₁) (δ : Y₂ → B₂) (hd : ∀ i, δ i ∈ d₂.free)

/-- Give the time variable zero slope above the reserved prime only. -/
def timeOnly (p' : Nat.Primes) (t' : A₂) (l : Option Nat.Primes) : Finset (A₂ ⊕ B₂) :=
  if l = some p' then {.inl t'} else ∅

theorem timeOnly_free (d : Axes B₂) (l : Option Nat.Primes) :
    timeOnly p₂ t l ⊆ (d.right A₂).free := by
  unfold timeOnly
  split
  · exact Finset.singleton_subset_iff.mpr (d.inl_free t)
  · exact Finset.empty_subset _

/-- Move the arc to the actual scalar embedding, with the same time price
at every extension of the reserved prime. -/
theorem arc_fitted (g : qbar →+* qbar)
    (hc : (e d₂.cusp).val = Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels x.moving.i))))
    (hs : e d₂.sigma = 1) (w : Ink (U₀).Var) (hL : 0 ≤ L₂) (hr : ∀ i, r i ≠ t)
    (hsmall : ∀ o : Emb qbar, o.base = some p₂ →
      (L₁.feasible U₀ (π.comp R.coverBase)).lowest o + w.s o ≤ c₂ * Real.log p₂.val) :
    x.Fitted u h₀ L₁ π
      ((Axes.arc U₂ ww c₂ P₂ y₂ E₁ eA e t r n₁ slot δ hE hd).transport g)
      w (Sum.elim eA e) (Radial.slope p₂ c₂ (U₂.rate_nonneg D₂ hL) n₁) n₁ (timeOnly p₂ t) := by
  refine Axes.transported_arc_fits U₂ ww c₂ P₂ y₂ E₁ hE eA e t r n₁ slot δ hd g
    (L₁.increments U₀ (π.comp R.coverBase)) M₀ w (Subtype.ext hc) hs
    (L₁.feasible U₀ (π.comp R.coverBase)).lowest (timeOnly p₂ t) ?_ ?_ ?_ hL hsmall
    (L₁.feasible U₀ (π.comp R.coverBase)).bound
  · intro l i
    unfold timeOnly
    split <;> simp [hr i]
  · intro l
    by_cases hl : l = some p₂ <;> simp [timeOnly, hl]
  · intro l i
    unfold timeOnly
    split <;> simp

end Arc
end SheetLeaf

open OperandSheets

/-- The auxiliary seed field to pass into ordered_field. -/
theorem seed_field {ι' : Type} [Finite ι'] (h₀ : 1 ≤ b₀)
    (t : ι' → R.WindowLetter paths frames levels h₀ N₀ d₀ Port) :
    ∃ V₁ : IntermediateField ℚ qbar, FiniteDimensional ℚ V₁ ∧
      ∀ {F : Type} [Field F] (φ : F →+* qbar), (V₁ : Set qbar) ⊆ Set.range φ →
        ∀ a i y j, (((t a).seed.γ i).1 y).coeff j ∈ Set.range φ := by
  let M (a) := R.marked (frames (t a).atom.i) h₀ (t a).atom.hi (t a).atom.v
  let W (a) := R.M.D.coords R.M.line R.M.cusp ((frames (t a).atom.i).level b₀)
  choose V hV h using fun a => exists_field_route (M := M a) (U := W a) (t a).seed.r
  have : ∀ a, FiniteDimensional ℚ (V a) := hV
  refine ⟨⨆ a, V a, IntermediateField.finiteDimensional_iSup_of_finite,
    fun {F} _ φ hc a i y j => hc ?_⟩
  exact (le_iSup V a) (h a (t a).seed.γ i y j)

end BlockModel
end SectionConjecture.LogBound.TraceCharts
end
