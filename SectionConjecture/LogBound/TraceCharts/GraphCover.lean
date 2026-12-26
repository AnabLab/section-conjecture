import SectionConjecture.LogBound.InternalSheets.EtaleCover
import SectionConjecture.LogBound.TraceRows.Grid
import SectionConjecture.LogBound.TraceCharts.LocalFree

/-!
# The marked cover from one presentation in period coordinates

Lemma 22.4(a), addendum Prop. 42(a), trmark 119–145 and 271–316, for `Cover.of_etale`. One
finite étale algebra `D` over a ring `R` of regular functions downstairs, an evaluation `ρ` of
`R` in period coordinates that is periodic and holomorphic on an open `S`, coordinates on `D`
that separate the points of every fibre, and a number `w` of windows (`GraphData`) give a marked
cover over `S` (`GraphData.cover`).

The points of the cover are the triples of a point of the torus, the coordinates of a marking
over it, and a window index (`GraphData.Point`). The coordinate of the torus point is named by
the period basis; it is never differentiated. Since `ρ` is periodic, the marking over a torus
point does not depend on the lift used to read it, so every fibre is listed once
(`GraphData.covers`, from `TraceRows.differs`). `D` need not be free over `R`; only the number
of markings in each fibre over `S` is fixed (`GraphData.count`). The local presentation at each
point (`GraphData.patchAt`) inverts a regular function `GraphData.unit x` that does not vanish at
`x` and after whose inversion `D` is free (`LocalFree.exists_free`); its chart is the graph of the
coordinates (`GraphData.graph`) over the neighbourhood `GraphData.nbhd x` where it does not
vanish. The
window is given on the graph, periodically (`GraphData.window`); its regularity on the graph is
the only analytic input besides `ρ`. For it, `GraphData.differentiableOn_value`: if the
coordinates generate the markings over `R`, the value of every element of `D` at the marking is
holomorphic on the graph over `S`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open Filter Topology Trace TraceRows
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Scored Stack Pivot InternalSheets
open scoped Classical

variable {α X : Type} [Fintype X] [DecidableEq X] {B : Bank X} {t : ℝ} {A C : Branch α}

/-- Regularity depends only on the values on the set. -/
theorem regular_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Set E}
    {f h : E → Window B t A C} (hf : Regular f V) (he : ∀ z ∈ V, h z = f z) : Regular h V where
  gates l := (hf.gates l).congr fun z hz => by rw [he z hz]
  proj b := (hf.proj b).congr fun z hz => by rw [he z hz]
  floor z hz z' hz' := by rw [he z hz, he z' hz']; exact hf.floor z hz z' hz'

/-- Regular window data stay regular on smaller sets. -/
theorem regular_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : E → Window B t A C} {V V' : Set E} (h : Regular W V) (hV : V' ⊆ V) : Regular W V' where
  gates l a b := (h.gates l a b).mono hV
  proj b a c := (h.proj b a c).mono hV
  floor _ hz _ hz' := h.floor _ (hV hz) _ (hV hz')

variable {g : ℕ}

theorem continuous_project (Λ : Trace.Basis g) : Continuous (project Λ) :=
  continuous_pi fun j => (AddCircle.continuous_mk' (1 : ℝ)).comp
    ((continuous_apply j).comp Λ.symm.continuous)

/-- **One presentation of the marked cover in period coordinates**: a finite étale algebra of
markings over a ring of regular functions downstairs, a periodic evaluation in period coordinates
that is holomorphic on `S`, separating coordinates on the markings and the number of windows. -/
structure GraphData (g : ℕ) (Λ : Trace.Basis g) (S : Set (Space g)) (n : ℕ) where
  R : Type
  [base : CommRing R]
  D : Type
  [ring : CommRing D]
  [alg : Algebra R D]
  [etale : Algebra.Etale R D]
  [finite : Module.Finite R D]
  /-- Number of windows over each joint marking. -/
  w : ℕ
  /-- Evaluation of regular functions downstairs in period coordinates. -/
  ρ : Space g → (R →+* ℂ)
  /-- Every fibre over `S` has the same number of markings; `D` need not be free over `R`. -/
  count : ∀ x ∈ S, Nat.card (Sol (ρ x) D) * w = n
  periodic : ∀ k z, ρ (z + period Λ k) = ρ z
  holo : ∀ r, ContDiffOn ℂ 1 (fun z => ρ z r) S
  m : ℕ
  coord : Fin m → D
  separates : ∀ z, Function.Injective fun q : Sol (ρ z) D => fun j => q (coord j)

namespace GraphData

attribute [instance] base ring alg etale finite

variable {Λ : Trace.Basis g} {S : Set (Space g)} {n : ℕ} (G : GraphData g Λ S n)

/-- The coordinates of a marking. -/
def coords {u : G.R →+* ℂ} (q : Sol u G.D) : Fin G.m → ℂ := fun j => q (G.coord j)

/-- The graph of the coordinates: a point downstairs with the coordinates of a marking over it. -/
def graph : Set (Space g × (Fin G.m → ℂ)) := {p | ∃ q : Sol (G.ρ p.1) G.D, G.coords q = p.2}

theorem mem_graph_add (k : Fin (2 * g) → ℤ) {z : Space g} {c : Fin G.m → ℂ} :
    (z + period Λ k, c) ∈ G.graph ↔ (z, c) ∈ G.graph := by
  change (∃ q : Sol (G.ρ (z + period Λ k)) G.D, G.coords q = c) ↔
    ∃ q : Sol (G.ρ z) G.D, G.coords q = c
  rw [G.periodic]

/-- The value of an element of `D` at the marking with the given coordinates, `0` off the graph. -/
def value (d : G.D) (p : Space g × (Fin G.m → ℂ)) : ℂ :=
  if hp : p ∈ G.graph then hp.choose d else 0

theorem value_eq {p : Space g × (Fin G.m → ℂ)} (q : Sol (G.ρ p.1) G.D) (hq : G.coords q = p.2)
    (d : G.D) : G.value d p = q d := by
  have hp : p ∈ G.graph := ⟨q, hq⟩
  have hc : hp.choose = q := G.separates p.1 (hp.choose_spec.trans hq.symm)
  simp only [value, hp, dite_true, hc]

/-- **The markings vary holomorphically on the graph**: if the coordinates generate the markings
over the regular functions downstairs, the value of every element at the marking is holomorphic
on the graph over `S`. -/
theorem differentiableOn_value (hgen : Algebra.adjoin G.R (Set.range G.coord) = ⊤) (d : G.D) :
    DifferentiableOn ℂ (G.value d) (G.graph ∩ S ×ˢ Set.univ) := by
  have hd : d ∈ Algebra.adjoin G.R (Set.range G.coord) := hgen ▸ Algebra.mem_top
  induction hd using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    refine ((differentiable_apply j).comp differentiable_snd).differentiableOn.congr ?_
    rintro p ⟨⟨q, hq⟩, -⟩
    rw [G.value_eq q hq]
    exact congrFun hq j
  | algebraMap r =>
    refine (((G.holo r).differentiableOn one_ne_zero).comp differentiableOn_fst
      fun p hp => (Set.mem_prod.mp hp.2).1).congr ?_
    rintro p ⟨⟨q, hq⟩, -⟩
    rw [G.value_eq q hq, Function.comp_apply]
    exact q.commutes r
  | add x y _ _ hx hy =>
    refine (hx.add hy).congr ?_
    rintro p ⟨⟨q, hq⟩, -⟩
    rw [Pi.add_apply, G.value_eq q hq, G.value_eq q hq, G.value_eq q hq, map_add]
  | mul x y _ _ hx hy =>
    refine (hx.mul hy).congr ?_
    rintro p ⟨⟨q, hq⟩, -⟩
    rw [Pi.mul_apply, G.value_eq q hq, G.value_eq q hq, G.value_eq q hq, map_mul]

/-- **The points of the cover**: a point of the torus, the coordinates of a marking over it, and
a window index. -/
def Point : Type :=
  {y : UnitAddTorus (Fin (2 * g)) × (Fin G.m → ℂ) × Fin G.w //
    ∃ z, project Λ z = y.1 ∧ (z, y.2.1) ∈ G.graph}

instance : TopologicalSpace G.Point := instTopologicalSpaceSubtype

instance : T2Space G.Point :=
  inferInstanceAs (T2Space {y : UnitAddTorus (Fin (2 * g)) × (Fin G.m → ℂ) × Fin G.w //
    ∃ z, project Λ z = y.1 ∧ (z, y.2.1) ∈ G.graph})

/-- The base point on the torus. -/
def proj (y : G.Point) : UnitAddTorus (Fin (2 * g)) := y.1.1

/-- The point of the cover read at a point of the graph, in a given window. -/
def mkPoint (i : Fin G.w) (p : Space g × (Fin G.m → ℂ)) (hp : p ∈ G.graph) : G.Point :=
  ⟨(project Λ p.1, p.2, i), p.1, rfl, hp⟩

/-- The window at a point of the cover, read through any lift of its base point. -/
def window (Wc : Space g × (Fin G.m → ℂ) → Fin G.w → Window B t A C) (y : G.Point) :
    Window B t A C :=
  Wc (y.2.choose, y.1.2.1) y.1.2.2

/-- A window function on the graph is periodic if it does not see the lift. -/
def Periodic (Wc : Space g × (Fin G.m → ℂ) → Fin G.w → Window B t A C) : Prop :=
  ∀ k p, p ∈ G.graph → ∀ i, Wc (p.1 + period Λ k, p.2) i = Wc p i

theorem window_mk {Wc : Space g × (Fin G.m → ℂ) → Fin G.w → Window B t A C}
    (hper : G.Periodic Wc) (i : Fin G.w) (p : Space g × (Fin G.m → ℂ)) (hp : p ∈ G.graph) :
    G.window Wc (G.mkPoint i p hp) = Wc p i := by
  have h := (G.mkPoint i p hp).2.choose_spec
  obtain ⟨k, hk⟩ := differs Λ h.1.symm
  change Wc ((G.mkPoint i p hp).2.choose, p.2) i = Wc p i
  rw [← hk]
  exact hper k p hp i

/-- Every fibre over `S` is nonempty if the degree is positive. -/
theorem nonempty (hn : n ≠ 0) {x : Space g} (hx : x ∈ S) : Nonempty G.Point := by
  have hc := G.count x hx
  obtain ⟨⟨q⟩, -⟩ := Nat.card_ne_zero.mp (left_ne_zero_of_mul (hc ▸ hn))
  exact ⟨G.mkPoint ⟨0, Nat.pos_of_ne_zero (right_ne_zero_of_mul (hc ▸ hn))⟩ (x, G.coords q)
    ⟨q, rfl⟩⟩

/-- The point of the cover at a point of the graph, anything elsewhere. -/
def read [Nonempty G.Point] (i : Fin G.w) (p : Space g × (Fin G.m → ℂ)) : G.Point :=
  if hp : p ∈ G.graph then G.mkPoint i p hp else Classical.arbitrary _

theorem read_of_mem [Nonempty G.Point] (i : Fin G.w) {p : Space g × (Fin G.m → ℂ)}
    (hp : p ∈ G.graph) : G.read i p = G.mkPoint i p hp := by
  simp [read, hp]

theorem continuousOn_read [Nonempty G.Point] (i : Fin G.w) : ContinuousOn (G.read i) G.graph := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : G.graph.domRestrict (G.read i) = fun p => G.mkPoint i p.1 p.2 := by
    funext p
    exact G.read_of_mem i p.2
  rw [he]
  exact Continuous.subtype_mk
    (((continuous_project Λ).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_snd.comp continuous_subtype_val).prodMk continuous_const)) _

/-- **Every fibre is listed once**: a point of the cover over the base point of `x` is read at
`x` from exactly one marking over `x` and one window. -/
theorem covers [Nonempty G.Point] (x : Space g) (y : G.Point) (hy : G.proj y = project Λ x) :
    ∃! a : Sol (G.ρ x) G.D × Fin G.w, G.read a.2 (x, G.coords a.1) = y := by
  obtain ⟨⟨τ, c, i⟩, z, hz, hzc⟩ := y
  change τ = project Λ x at hy
  subst hy
  obtain ⟨k, hk⟩ := differs Λ hz
  have hx : (x, c) ∈ G.graph := by rw [← hk]; exact (G.mem_graph_add k).mpr hzc
  obtain ⟨q, hq⟩ := hx
  have hm (q' : Sol (G.ρ x) G.D) : (x, G.coords q') ∈ G.graph := ⟨q', rfl⟩
  refine ⟨(q, i), ?_, ?_⟩
  · dsimp only
    rw [G.read_of_mem i (hm q)]
    exact Subtype.ext (by simp only [mkPoint, hq])
  · rintro ⟨q', i'⟩ h
    rw [G.read_of_mem i' (hm q')] at h
    have h1 := congrArg (fun y : G.Point => y.1.2) h
    simp only [mkPoint, Prod.mk.injEq] at h1
    have hq' : q' = q := G.separates x (h1.1.trans hq.symm)
    rw [hq', h1.2]

/-! ### A free presentation near each point

`D` is free over `R` after inverting a regular function `unit x` that does not vanish at `x`
(`LocalFree.exists_free`). Over the open set `nbhd x` where it does not vanish, the points of
`D_f` over `R_f` are the points of `D` over `R` (`LocalFree.solEquiv`). -/

/-- A regular function that does not vanish at `x`, after whose inversion `D` is free. -/
def unit (x : Space g) : G.R := (LocalFree.exists_free (D := G.D) (G.ρ x)).choose

theorem unit_ne (x : Space g) : G.ρ x (G.unit x) ≠ 0 :=
  (LocalFree.exists_free (D := G.D) (G.ρ x)).choose_spec.1

instance free_unit (x : Space g) :
    Module.Free (Localization.Away (G.unit x)) (LocalFree.Away G.D (G.unit x)) :=
  (LocalFree.exists_free (D := G.D) (G.ρ x)).choose_spec.2

/-- The points of `S` where `unit x` does not vanish. -/
def nbhd (x : Space g) : Set (Space g) := S ∩ {z | G.ρ z (G.unit x) ≠ 0}

theorem isOpen_nbhd (hS : IsOpen S) (x : Space g) : IsOpen (G.nbhd x) :=
  ((G.holo (G.unit x)).continuousOn).isOpen_inter_preimage hS isOpen_compl_singleton

/-- The evaluation of `R_f` in period coordinates, for `f = unit x`. -/
def evalAt (x : Space g) : Space g → (Localization.Away (G.unit x) →+* ℂ) :=
  LocalFree.evalAway G.ρ (G.unit_ne x)

/-- The points of `D_f` over `evalAt x z` are the points of `D` over `ρ z`, near `x`. -/
def solAt (x : Space g) {z : Space g} (hz : z ∈ G.nbhd x) :
    Sol (G.evalAt x z) (LocalFree.Away G.D (G.unit x)) ≃ Sol (G.ρ z) G.D :=
  LocalFree.solEquiv (LocalFree.evalAway_algebraMap G.ρ (G.unit_ne x) hz.2)

variable {Wc : Space g × (Fin G.m → ℂ) → Fin G.w → Window B t A C}

/-- **The local presentation at a point**, with the graph over a neighbourhood of `x` in `S` as
the chart and the free presentation `D_f` over `R_f` near `x`. -/
def patchAt [NeZero n] (hS : IsOpen S) (x : Space g) (hx : x ∈ S) (hper : G.Periodic Wc)
    (hreg : ∀ i, ∀ p ∈ G.graph ∩ S ×ˢ Set.univ, ∃ N ∈ 𝓝 p,
      Regular (fun p => Wc p i) (G.graph ∩ S ×ˢ Set.univ ∩ N)) :
    EtalePatch G.proj (G.window Wc) n Λ x :=
  haveI := G.nonempty (NeZero.ne n) hx
  have hxV : x ∈ G.nbhd x := ⟨hx, G.unit_ne x⟩
  { R := Localization.Away (G.unit x)
    D := LocalFree.Away G.D (G.unit x)
    w := G.w
    count := by
      have := Sol.finite (A := LocalFree.Away G.D (G.unit x)) (G.evalAt x x)
      let := Fintype.ofFinite (Sol (G.evalAt x x) (LocalFree.Away G.D (G.unit x)))
      rw [← Sol.card (G.evalAt x x), ← Nat.card_eq_fintype_card, Nat.card_congr (G.solAt x hxV)]
      exact G.count x hx
    V := G.nbhd x
    openSet := G.isOpen_nbhd hS x
    centre := hxV
    ρ := G.evalAt x
    holo := LocalFree.contDiffOn_evalAway (G.unit_ne x)
      (fun r => (G.holo r).mono Set.inter_subset_left) fun _ hz => hz.2
    m := G.m
    coord := fun j => algebraMap G.D _ (G.coord j)
    T := G.graph ∩ G.nbhd x ×ˢ Set.univ
    inside := fun _ hz q => ⟨⟨G.solAt x hz q, rfl⟩, hz, trivial⟩
    read := G.read
    overBase := fun i p hp => by rw [G.read_of_mem i hp.1]; rfl
    covers := fun y hy =>
      ((G.solAt x hxV).prodCongr (Equiv.refl _)).existsUnique_congr_right.mpr (G.covers x y hy)
    cont := fun i => (G.continuousOn_read i).mono Set.inter_subset_left
    regular := fun i p hp => by
      obtain ⟨N, hN, h⟩ := hreg i p ⟨hp.1, hp.2.1.1, trivial⟩
      refine ⟨N, hN, regular_congr (regular_mono h ?_) fun p' hp' => ?_⟩
      · exact fun p' hp' => ⟨⟨hp'.1.1, hp'.1.2.1.1, trivial⟩, hp'.2⟩
      · change G.window Wc (G.read i p') = Wc p' i
        rw [G.read_of_mem i hp'.1.1, G.window_mk hper] }

/-- **The local presentation at a point**, with regularity on the graph. -/
def patch [NeZero n] (hS : IsOpen S) (x : Space g) (hx : x ∈ S) (hper : G.Periodic Wc)
    (hreg : ∀ i, ∀ p ∈ G.graph, ∃ N ∈ 𝓝 p, Regular (fun p => Wc p i) (G.graph ∩ N)) :
    EtalePatch G.proj (G.window Wc) n Λ x :=
  G.patchAt hS x hx hper fun i p hp => by
    obtain ⟨N, hN, h⟩ := hreg i p hp.1
    exact ⟨N, hN, regular_mono h fun p' hp' => ⟨hp'.1.1, hp'.2⟩⟩

/-- **The marked cover** from one presentation in period coordinates. -/
def cover [NeZero n] (hS : IsOpen S) (hper : G.Periodic Wc)
    (hreg : ∀ i, ∀ p ∈ G.graph, ∃ N ∈ 𝓝 p, Regular (fun p => Wc p i) (G.graph ∩ N)) :
    Cover G.Point n Λ S B t A C :=
  Cover.of_etale G.proj (G.window Wc) hS fun x hx => G.patch hS x hx hper hreg

theorem cover_π [NeZero n] (hS : IsOpen S) (hper : G.Periodic Wc)
    (hreg : ∀ i, ∀ p ∈ G.graph, ∃ N ∈ 𝓝 p, Regular (fun p => Wc p i) (G.graph ∩ N)) :
    (G.cover hS hper hreg).π = G.proj :=
  rfl

theorem cover_W [NeZero n] (hS : IsOpen S) (hper : G.Periodic Wc)
    (hreg : ∀ i, ∀ p ∈ G.graph, ∃ N ∈ 𝓝 p, Regular (fun p => Wc p i) (G.graph ∩ N)) :
    (G.cover hS hper hreg).W = G.window Wc :=
  rfl

end GraphData

end

end SectionConjecture.LogBound.TraceCharts
