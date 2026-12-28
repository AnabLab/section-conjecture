import SectionConjecture.LogBound.SeedEstimates.FiniteDiagram
import SectionConjecture.LogBound.SeedEstimates.GeometricTree

/-!
# Finite instructions on the ordinary plan

Trperiod 1145–1155, trmark 298–318. Keep the Betti numerator of
each arrow fixed independently of the chosen band and embedding.
Compile the relation in the same order as the ordinary source recipe,
including both copies of a repeated input.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Grid DigitWindows M5
open scoped LaurentSeries Grid Alphabet

universe v

variable {R P : Type} [CommRing R] {φ : P → R →+* ℂ} {i j : FI}

/-- The integral representative used to write a Betti arrow on every band. -/
def Arrow.cleared (f : Arrow R i j) :
    {C : Matrix j i ℤ // ∃ d : ℕ, d ≠ 0 ∧ C.map (Int.castRingHom ℚ) = d • f.betti} := by
  let q (p : j.α × i.α) := f.betti p.1 p.2
  let d := ∏ p, (q p).den
  have hd : 0 < d := Finset.prod_pos (fun _ _ => Rat.den_pos _)
  have h (p : j.α × i.α) : ∃ m : ℤ, (m : ℚ) = d • q p := by
    obtain ⟨n, hn⟩ := Finset.dvd_prod_of_mem (fun k => (q k).den) (Finset.mem_univ p)
    refine ⟨n * (q p).num, ?_⟩
    rw [nsmul_eq_mul, show d = _ from hn, Nat.cast_mul, mul_comm _ (n : ℚ),
      mul_assoc, Rat.den_mul_eq_num]
    push_cast
    rfl
  exact ⟨Matrix.of (fun a b => (h (a,b)).choose), d, hd.ne', Matrix.ext fun a b =>
    (h (a,b)).choose_spec⟩

/-- The merge in the ordered sum frame, using both standard inclusions. -/
def joinBands (K : Region) (i j : FI) :
    (Band.regionWire K i).W × (Band.regionWire K j).W →+
      (Band.regionWire K (FI.of (i.α ⊕ j.α))).W :=
  (copZ K (matInl i.α j.α ℤ)).coprod (copZ K (matInr i.α j.α ℤ))

theorem joinBands_onto (K : Region) (i j : FI) : Function.Surjective (joinBands K i j) := by
  have h := congrArg (copZ K) (matInl_mul_matFst_add (n := i.α) (m := j.α) (R := ℤ))
  rw [Band.copZ_add, Band.copZ_mul, Band.copZ_mul, Band.copZ_one] at h
  intro z
  exact ⟨(copZ K (matFst i.α j.α ℤ) z, copZ K (matSnd i.α j.α ℤ) z),
    DFunLike.congr_fun h z⟩

variable [Tangent.Current] {X : P → PointComparison i}
    {F : ∀ (L : Type) [Field L], (R →+* L) → ModuleFlag L⸨X⸩ i}

/-- The finite code of a plan, allowing the numerator on each arrow to
depend on its two adjacent plans. Both are fixed before the observation. -/
def Plan.graphWith
    (num : ∀ {i j : FI} {U V F G}, Plan φ i U F → Plan φ j V G → Arrow R i j → Matrix j i ℤ)
    (p : Plan φ i X F) (K : Region) {Λ : Type v} (data : Λ → PairedData) :
    ∀ (node : p.tree.Code → Λ),
      (∀ l, FiniteDiagram (data (node l)) (Band.regionWire K (p.tree.input l).1)) →
      FiniteDiagram ((p.tree.compile node).stdWire K data) (Band.regionWire K i) := by
  induction p with
  | fuel s => exact fun _ leaf => leaf ()
  | @plus i j _ _ _ _ a b left right =>
    intro node leaf
    exact (left (node ∘ Sum.inl) (fun l => leaf (.inl l))).sum
      (right (node ∘ Sum.inr) (fun l => leaf (.inr l))) (joinBands K i j) (joinBands_onto K i j)
  | @map i j _ _ _ a f hf rank child =>
    intro node leaf
    exact (child node leaf).row (C := Band.regionWire K j) (copZ K (num a (a.map f hf rank) f))
  | @comap i j _ _ _ a f hf rank child =>
    intro node leaf
    exact (child node leaf).col (C := Band.regionWire K i) (copZ K (num (a.comap f hf rank) a f))

/-- Each named occurrence supplies its own relation. The internal maps are
determined by the plan, with a cold summand for a quotient and the argument
as a hot summand for a pullback. -/
def Plan.graph (p : Plan φ i X F) (K : Region) {Λ : Type v} (data : Λ → PairedData) :
    ∀ (node : p.tree.Code → Λ),
      (∀ l, FiniteDiagram (data (node l)) (Band.regionWire K (p.tree.input l).1)) →
      FiniteDiagram ((p.tree.compile node).stdWire K data) (Band.regionWire K i) :=
  p.graphWith (fun _ _ f => f.cleared.val) K data

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
