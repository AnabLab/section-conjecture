import SectionConjecture.LogBound.TraceCharts.SeedLetters
import SectionConjecture.LogBound.TraceCharts.EntryInputs

/-!
# Inputs of the entries on the joint graph of the seeds

This is the per-seed form of `BlockModel.SheetLeaf.lit_before_draw`,
`common_fitted`, `arc_fitted` and `BlockModel.seed_field`. Every leaf is
priced on the line of its own seed. The route of an atom visits at least
one named vertex of its seed, so no separate nonemptiness hypothesis is
needed. All charts use the root order `e₀`, so the cusp conditions read
`(e d.cusp).val = e₀.val`. The time-only zero sets are the ones of the
block form, `BlockModel.SheetLeaf.timeOnly`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open PriceRows RowLaws FullRows SignedSamples
open Schanuel.ThermalPrice Groups FourierGates Arith
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

open Arith LocalSplitting FullRows Specialize EndpointBase Receiver

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} {a : SeedLines C}
  {F : ∀ t, SeedFrames (a.line t).cage.W} {levels : S → ℕ}
  [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)
  {b₀ N₀ d₀ : ℕ} {Port : Type}

namespace SheetLeaf

variable (x : a.SheetLeaf F levels b₀ N₀ d₀ Port)
  (u : AtOrder.joint a F levels e₀ he₀ →+* qbar) (h₀ : 1 ≤ b₀)

set_option quotPrecheck false in
local notation "U₀" => (a.line x.moving.i).seedCoords (F x.moving.i) b₀
set_option quotPrecheck false in
local notation "M₀" => (a.line x.moving.i).seedMarked (he₀ x.moving.i) h₀ x.moving.hi
  ((AtOrder.base a F levels e₀ he₀ u).comp (a.coverBase x.moving.i))
set_option quotPrecheck false in
local notation "X₀" => (a.line x.moving.i).spread ((F x.moving.i).level b₀)

open CompositeHeights (Airy)

section Common

omit [Fintype S] [DecidableEq S] [∀ i, DecidableEq (J i)] in
/-- Price the whole diagram of the seed over the algebraic marked centre.
This needs neither a compact witness nor any particular embedding. -/
theorem lit_before_draw : ∃ w : Ink (U₀).Var, x.LitAt e₀ he₀ u h₀ w := by
  have : Nonempty (J x.moving.i) := ⟨x.moving.pr 0⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := J x.moving.i)).ne'
  let j := (Fintype.equivFinOfCardEq hd).symm
  let r := (X₀).route j (fun _ => Equiv.refl Unit)
  have fit {l : ℕ} {Y₀ : Type} (pr : Fin (l + 1) → J x.moving.i)
      (sh : Fin (l + 1) → Equiv.Perm Y₀) :=
    (X₀).route_fit (M := M₀) (qbar.subtype.comp (AtOrder.base a F levels e₀ he₀ u))
      qbar.subtype rfl pr sh
  have hr : r.Fit M₀ := fit _ _
  obtain ⟨_, _, _, H⟩ := lit_route_budget U₀ r
  obtain ⟨w, _, _, hw⟩ := H M₀ hr
  exact ⟨w, fun pr sh => (X₀).lit_of_surjective j j.surjective hr hw pr sh (fit pr sh)⟩

variable {k₁ A₁ X₁ I₁ : Type} [Field k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Algebra.Etale (MvPolynomial X₁ k₁) A₁] [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] (E₁ : IntermediateField ℚ qbar) {d₁ : Axes J₁}

omit [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] in
/-- Any choice of n works on the common side. Use n = 0 if a minimal
slope is wanted. There are no slots of zero slope here. -/
theorem common_fitted (e : J₁ → ℕ+) (δ : I₁ → J₁) (hd : ∀ i, δ i ∈ d₁.free)
    (hc : (e d₁.cusp).val = e₀.val) (hs : e d₁.sigma = 1) (w : Ink (U₀).Var) (n₁ : ℕ) :
    x.Fitted e₀ he₀ u h₀ L₁ π (Axes.common E₁ e δ hd) w e (Airy.arch 0 le_rfl) n₁
      (fun _ => ∅) :=
  Axes.common_fits E₁ e δ hd (L₁.increments U₀ (π.comp (a.coverBase x.moving.i))) M₀ w
    (Subtype.ext hc) hs (L₁.feasible U₀ (π.comp (a.coverBase x.moving.i))).lowest _ n₁ _
    (by simp) (L₁.feasible U₀ (π.comp (a.coverBase x.moving.i))).bound

end Common

section Arc

open Radial Ground BlockModel.SheetLeaf

variable {k₁ A₁ X₁ X₂ Y₂ : Type} [Field k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Algebra.Etale (MvPolynomial X₁ k₁) A₁] [Fintype X₂] [Fintype Y₂] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option (X₂ ⊕ Y₂)} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {F' V₁ D₂ : Type} [Field F'] {φ : F' →+* qbar} {v : Emb qbar} {p₂ : Nat.Primes}
  {b₂ : ℕ} (U₂ : Rule φ v p₂ b₂)
  [Fintype D₂] {a₂ : ℕ} {H₂ L₂ : ℝ}
  (ww : V₁ → ℕ) (c₂ : ℕ) (P₂ : Ground.Chart φ V₁ D₂ a₂ H₂ L₂)
  (y₂ : D₂ → Small φ v U₂.t b₂)
  {A₂ B₂ : Type} [Fintype A₂] [Fintype B₂] {d₂ : Axes B₂}
  (E₁ : IntermediateField ℚ qbar) (hE : ∀ x, φ x ∈ E₁)
  (eA : A₂ → ℕ+) (e : B₂ → ℕ+) (t : A₂) (r : X₂ → A₂)
  (n₁ : ℕ) (slot : X₂ → V₁) (δ : Y₂ → B₂) (hd : ∀ i, δ i ∈ d₂.free)

omit [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] in
/-- Move the arc to the actual scalar embedding, with the same time price
at every extension of the reserved prime. -/
theorem arc_fitted (g : qbar →+* qbar)
    (hc : (e d₂.cusp).val = e₀.val)
    (hs : e d₂.sigma = 1) (w : Ink (U₀).Var) (hL : 0 ≤ L₂) (hr : ∀ i, r i ≠ t)
    (hsmall : ∀ o : Emb qbar, o.base = some p₂ →
      (L₁.feasible U₀ (π.comp (a.coverBase x.moving.i))).lowest o + w.s o ≤ c₂ * Real.log p₂.val) :
    x.Fitted e₀ he₀ u h₀ L₁ π
      ((Axes.arc U₂ ww c₂ P₂ y₂ E₁ eA e t r n₁ slot δ hE hd).transport g)
      w (Sum.elim eA e) (Radial.slope p₂ c₂ (U₂.rate_nonneg D₂ hL) n₁) n₁
      (timeOnly p₂ t) := by
  refine Axes.transported_arc_fits U₂ ww c₂ P₂ y₂ E₁ hE eA e t r n₁ slot δ hd g
    (L₁.increments U₀ (π.comp (a.coverBase x.moving.i))) M₀ w (Subtype.ext hc) hs
    (L₁.feasible U₀ (π.comp (a.coverBase x.moving.i))).lowest (timeOnly p₂ t) ?_ ?_ ?_ hL hsmall
    (L₁.feasible U₀ (π.comp (a.coverBase x.moving.i))).bound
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

omit [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] in
/-- The auxiliary seed field to pass into the ordered field. -/
theorem seed_field {ι' : Type} [Finite ι'] (h₀ : 1 ≤ b₀)
    (t : ι' → a.WindowLetter F levels e₀ he₀ h₀ N₀ d₀ Port) :
    ∃ V₁ : IntermediateField ℚ qbar, FiniteDimensional ℚ V₁ ∧
      ∀ {F' : Type} [Field F'] (φ : F' →+* qbar), (V₁ : Set qbar) ⊆ Set.range φ →
        ∀ a i y j, (((t a).seed.γ i).1 y).coeff j ∈ Set.range φ := by
  let M (y) := (a.line (t y).atom.i).seedMarked (he₀ (t y).atom.i) h₀ (t y).atom.hi (t y).atom.v
  let W (y) := (a.line (t y).atom.i).seedCoords (F (t y).atom.i) b₀
  obtain ⟨V, hV, h, -, -⟩ := FullRows.exists_field_points (T := ι') M W
    (fun y => (t y).seed.r) (fun y => TateSeeds.fibre (W y))
    (fun _ => ⟨⊥, inferInstance, fun _ _ _ => by simp [TateSeeds.fibre]⟩) 1
  exact ⟨V, hV, fun {F'} _ φ hc y i w j => hc (h y (t y).seed.γ i w j)⟩

end SeedLines
end SectionConjecture.LogBound.TraceCharts
