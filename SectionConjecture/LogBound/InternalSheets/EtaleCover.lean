import OAI.NumberTheory.Transcendence.Curves.Cover.Splitting
import SectionConjecture.LogBound.InternalSheets.Etale
import SectionConjecture.LogBound.InternalSheets.Fibre

/-!
# Local étale presentations give the full marked cover

Lemma 22.4(a), addendum Prop. 42(a), trmark 119–145 and 271–316.
Use the finite étale algebra of the joint marking, with a separate index
for the window. Local coordinates on this algebra read all occurrences
of the moving point together. Reading two equal matrices at two distinct
marked points does not identify them.

Only the base coordinates in the period space are complex coordinates.
The real torus projection is used to name the fibre, never differentiated.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InternalSheets

noncomputable section

open Filter Topology Trace TraceRows
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Scored Stack Pivot

variable {α X : Type} [Fintype X] [DecidableEq X] {B : Bank X} {t : ℝ} {A C : Branch α}
  {Y : Type} [TopologicalSpace Y] {n g : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)}
  {π : Y → UnitAddTorus (Fin (2 * g))} {W : Y → Window B t A C} {x : Space g}

/-- Holomorphic substitution in the marked chart preserves the two fixed scores as
well as entrywise holomorphy. Differentiability within the chart suffices. -/
theorem Regular.comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {V : Set E} {T : Set F}
    {w : E → Window B t A C} {f : F → E} (hw : Regular w V)
    (hf : DifferentiableOn ℂ f T) (hm : Set.MapsTo f T V) : Regular (w ∘ f) T where
  gates l i j := (hw.gates l i j).comp hf hm
  proj b i j := (hw.proj b i j).comp hf hm
  floor _ hz _ hz' := hw.floor _ (hm hz) _ (hm hz')

/-- Local coordinates at a period point. Over the centre the points with their
window indices label the *whole* marked fibre bijectively. Nearby it suffices
that the displayed coordinates land in the chart over the right base point.
A different presentation can be used at every centre. -/
structure EtalePatch (π : Y → UnitAddTorus (Fin (2 * g))) (W : Y → Window B t A C)
    (n : ℕ) (Λ : Trace.Basis g) (x : Space g) where
  R : Type
  [base : CommRing R]
  D : Type
  [ring : CommRing D]
  [alg : Algebra R D]
  [etale : Algebra.Etale R D]
  [finite : Module.Finite R D]
  [free : Module.Free R D]
  /-- Number of windows over each joint marking. -/
  w : ℕ
  count : Module.finrank R D * w = n
  V : Set (Space g)
  openSet : IsOpen V
  centre : x ∈ V
  /-- Evaluation of regular functions downstairs in period coordinates. -/
  ρ : Space g → (R →+* ℂ)
  holo : ∀ r, ContDiffOn ℂ 1 (fun z => ρ z r) V
  m : ℕ
  coord : Fin m → D
  /-- The domain can be the graph of the equations in these coordinates. -/
  T : Set (Space g × (Fin m → ℂ))
  inside : ∀ z ∈ V, ∀ q : Sol (ρ z) D, (z, fun j => q (coord j)) ∈ T
  read : Fin w → Space g × (Fin m → ℂ) → Y
  overBase : ∀ i, ∀ p ∈ T, π (read i p) = project Λ p.1
  covers : ∀ y, π y = project Λ x → ∃! a : Sol (ρ x) D × Fin w,
    read a.2 (x, fun j => a.1 (coord j)) = y
  cont : ∀ i, ContinuousOn (read i) T
  /-- Holomorphy of the gates and projections and local constancy of the two
  scores are needed only on the chart, including for repeated leaves. -/
  regular : ∀ i, ∀ p ∈ T, ∃ N ∈ 𝓝 p, Regular (W ∘ read i) (T ∩ N)

attribute [instance] EtalePatch.base EtalePatch.ring EtalePatch.alg EtalePatch.etale
  EtalePatch.finite EtalePatch.free

namespace EtalePatch

variable (P : EtalePatch π W n Λ x)
include P

/-- Count the geometric points using the étale rank, retaining every window. -/
theorem degree : Nonempty (Fin n ≃ {y // π y = project Λ x}) := by
  have : Finite (Sol (P.ρ x) P.D) := Sol.finite _
  let := Fintype.ofFinite (Sol (P.ρ x) P.D)
  let l : Sol (P.ρ x) P.D × Fin P.w → {y // π y = project Λ x} :=
    fun a => ⟨P.read a.2 (x, fun j => a.1 (P.coord j)),
      P.overBase a.2 _ (P.inside x P.centre a.1)⟩
  have hl : Function.Bijective l := by
    constructor
    · intro a b h
      exact (P.covers (l b) (l b).property).unique (congrArg Subtype.val h) rfl
    · intro y
      obtain ⟨a, ha, _⟩ := P.covers y y.property
      exact ⟨a, Subtype.ext ha⟩
  have hc : Fintype.card (Sol (P.ρ x) P.D × Fin P.w) = n := by
    rw [Fintype.card_prod, Sol.card, Fintype.card_fin, P.count]
  exact ⟨(Fintype.equivFinOfCardEq hc).symm.trans (Equiv.ofBijective l hl)⟩

/-- Continue a marked point in these coordinates and keep its window index.
The neighbourhood may depend on both. -/
theorem through (y : Y) (hy : π y = project Λ x) :
    ∃ V ∈ 𝓝 x, ∃ s : Space g → Y, s x = y ∧ ContinuousAt s x ∧
      (∀ z ∈ V, π (s z) = project Λ z) ∧ Regular (W ∘ s) V := by
  obtain ⟨⟨q, i⟩, hqi, _⟩ := P.covers y hy
  obtain ⟨L, hL, hLV, s, hs, hρ, hd⟩ :=
    lift_etale P.openSet P.centre P.ρ P.holo q.toRingHom (RingHom.ext q.commutes)
  let f (z : Space g) := (z, fun j => s z (P.coord j))
  have hm : Set.MapsTo f L P.T := by
    intro z hz
    exact P.inside z (hLV hz) ⟨s z, fun r => DFunLike.congr_fun (hρ z hz) r⟩
  have hf : DifferentiableOn ℂ f L := differentiableOn_id.prodMk
    (differentiableOn_pi.mpr fun j => (hd (P.coord j)).differentiableOn one_ne_zero)
  have hc : ContinuousAt f x := hf.continuousOn.continuousAt hL
  have hx := hm (mem_of_mem_nhds hL)
  obtain ⟨N, hN, hr⟩ := P.regular i _ hx
  refine ⟨L ∩ f ⁻¹' N, inter_mem hL (hc.preimage_mem_nhds hN), P.read i ∘ f, ?_,
    ((P.cont i _ hx).comp hc.continuousWithinAt hm).continuousAt hL,
    fun z hz => P.overBase i _ (hm hz.1), ?_⟩
  · simp only [Function.comp_apply, f, hs]
    exact hqi
  · exact hr.comp (hf.mono Set.inter_subset_left) (fun _ h => ⟨hm h.1, h.2⟩)

end EtalePatch

/-- Build the marked cover from local algebraic data. On a Hausdorff space
`Cover.trivialize` now gives simultaneous branches on one common neighbourhood,
and `Cover.charts` compares any two lists by permuting the full fibre.
Lemma 22.4(a), addendum Prop. 42(a). -/
def Cover.of_etale (π : Y → UnitAddTorus (Fin (2 * g))) (W : Y → Window B t A C)
    (hS : IsOpen S) (patch : ∀ x ∈ S, EtalePatch π W n Λ x) :
    Cover Y n Λ S B t A C where
  π := π
  W := W
  openSet := hS
  degree x hx := (patch x hx).degree
  through x hx := (patch x hx).through

end

end SectionConjecture.LogBound.InternalSheets
