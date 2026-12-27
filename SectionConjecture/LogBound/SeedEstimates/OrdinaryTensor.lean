import SectionConjecture.LogBound.SeedEstimates.TensorArrows
import SectionConjecture.LogBound.SeedEstimates.RealizesOn
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.TensorFlagLaws
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Convolution

/-!
# Tensor closure of ordinary realizations

Step 4 of #2721, trperiod 1129–1155. We use the two successive inductions
of OAI, Availability/GenerationRules/Tensor.lean, on a shared ordinary
desk. Each instance here constructs a strict Laurent plan with fixed
Betti and de Rham matrices. Pullback of a tensor flag is calculated at
the generic point of the desk.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport MatrixApprox Function Filter
open scoped LaurentSeries Kronecker

variable [Tangent.Current] {K : IntermediateField ℚ ℂ}
  {i j k : FI} {D : Desk K}

/-- The product of two actual fuel occurrences at a single desk. -/
def Input.tensor {R P : Type} [CommRing R] (s t : Input R P) : Input R P :=
  ⟨FI.of (s.n.α × t.n.α), fun p => (s.shot p).tensor (t.shot p),
    fun L _ ψ => (s.flag L ψ).tensor (t.flag L ψ), s.seed.tensor t.seed⟩

variable {X : EmbeddingReturn D → PointComparison i}
    {Y : EmbeddingReturn D → PointComparison j}
    {Z : EmbeddingReturn D → PointComparison k}
    {F : ∀ (L : Type) [Field L], (D.A →+* L) → ModuleFlag L⸨X⸩ i}
    {U : ModuleFlag ℚ i} {V : ModuleFlag ℚ j} {W : ModuleFlag ℚ k}
    {ok : Input D.A (EmbeddingReturn D) → Prop}

abbrev Plan.evaluations (D : Desk K) := fun p : EmbeddingReturn D => D.eval p.y

private theorem root_weight {d : Plan (Plan.evaluations D) i X F} (h : d.Strict U) :
    WeightAt X U := by
  cases d with
  | fuel => exact h
  | plus | map | comap => exact h.1

/-- Every intermediate flag is good at the generic point. The inverse
image step uses the period square of the same arrow at the zero mark. -/
theorem Plan.good_at_generic (d : Plan (Plan.evaluations D) i X F)
    (hs : ∀ s ∈ d.inputs, (s.flag K D.val).Good) : (F K D.val).Good := by
  induction d with
  | fuel s => exact hs s (by exact List.mem_singleton_self _)
  | plus a b ha hb =>
    change ∀ s ∈ a.inputs ++ b.inputs, _ at hs
    exact (ha (fun s t => hs s (List.mem_append_left _ t))).plus
      (hb (fun s t => hs s (List.mem_append_right _ t)))
  | map _ _ h epi ha => exact (ha hs).map (h.generic_epi epi)
  | comap _ _ h mono ha => exact (ha hs).comap (h.generic_mono mono)

/-- A strict plan with the specified generic value and rational weights.
The root here is allowed to carry a nonzero logarithm. -/
def TensorWitness (D : Desk K) (ok : Input D.A (EmbeddingReturn D) → Prop)
    {i : FI} (X : EmbeddingReturn D → PointComparison i)
    (F : ModuleFlag K⸨X⸩ i) (W : ModuleFlag ℚ i) : Prop :=
  ∃ (Y : ∀ (L : Type) [Field L], (D.A →+* L) → ModuleFlag L⸨X⸩ i)
    (d : Plan (Plan.evaluations D) i X Y),
    Y K D.val = F ∧ d.Strict W ∧ ∀ s ∈ d.inputs, ok s

namespace TensorWitness

variable {A : ModuleFlag K⸨X⸩ i} {B : ModuleFlag K⸨X⸩ j}

theorem reindex (h : TensorWitness D ok X A U) {e : i.α ≃ j.α}
    (r : TensorPermutation X Y e) :
    TensorWitness D ok Y (A.map (basisMap K⸨X⸩ e)) (U.map (basisMap ℚ e)) := by
  obtain ⟨G, d, rfl, hd, hp⟩ := h
  let f : Arrow D.A i j := ⟨basisMap _ e, basisMap _ e⟩
  refine ⟨_, d.map f (r.agrees _) (mbij_basisMap _).2, ?_,
    ⟨r.weight (root_weight hd), U, hd, rfl⟩, hp⟩
  simp only [f, castL, basisMap_map]

theorem swap (h : TensorWitness D ok (i := FI.of (i.α × j.α))
    (fun z => (X z).tensor (Y z)) (A.tensor B) (U.tensor V)) :
    TensorWitness D ok (i := FI.of (j.α × i.α))
      (fun z => (Y z).tensor (X z)) (B.tensor A) (V.tensor U) := by
  have q := h.reindex (TensorPermutation.swap X Y)
  rwa [ModuleFlag.tensor_swap, ModuleFlag.tensor_swap] at q

end TensorWitness

private theorem tensor_step (d : Plan (Plan.evaluations D) i X F) (hd : d.Strict U)
    (allowed : ∀ s ∈ d.inputs, ok s)
    (good : ∀ s, ok s → (s.flag K D.val).Good)
    (G : ModuleFlag K⸨X⸩ k) (hw : WeightAt Z W)
    (seed : ∀ (s : Input D.A (EmbeddingReturn D)) (T : ModuleFlag ℚ s.n),
      ok s → WeightAt s.shot T →
      TensorWitness D ok (i := FI.of (s.n.α × k.α))
        (fun z => (s.shot z).tensor (Z z)) ((s.flag K D.val).tensor G) (T.tensor W)) :
    TensorWitness D ok (i := FI.of (i.α × k.α)) (fun z => (X z).tensor (Z z))
      ((F K D.val).tensor G) (U.tensor W) := by
  induction d with
  | fuel s => exact seed s U (allowed s (List.mem_singleton_self _)) hd
  | @plus p q A B _ _ a b ha hb =>
    obtain ⟨ht, S, T, hs, ht', rfl⟩ := hd
    change ∀ s ∈ a.inputs ++ b.inputs, ok s at allowed
    obtain ⟨M, m, em, hm, om⟩ := ha hs (fun s h => allowed s (List.mem_append_left _ h))
    obtain ⟨N, n, en, hn, on'⟩ := hb ht' (fun s h => allowed s (List.mem_append_right _ h))
    have r := TensorPermutation.distribute A B Z
    have wa := r.weight (ht.tensor hw)
    rw [ModuleFlag.tensor_plus] at wa
    have a' : TensorWitness D ok (i := FI.of ((p.α × k.α) ⊕ (q.α × k.α)))
        (fun z => ((A z).tensor (Z z)).sum ((B z).tensor (Z z)))
        ((M K D.val).plus (N K D.val)) ((S.tensor W).plus (T.tensor W)) := by
      refine ⟨_, m.plus n, rfl, ⟨wa, S.tensor W, T.tensor W, hm, hn, rfl⟩, ?_⟩
      change ∀ s ∈ m.inputs ++ n.inputs, ok s
      exact fun s h => (List.mem_append.mp h).elim (om s) (on' s)
    have res := a'.reindex r.symm
    rw [em, en, ← ModuleFlag.tensor_plus, ← ModuleFlag.tensor_plus,
      ← ModuleFlag.map_mul_mat, ← ModuleFlag.map_mul_mat, basisMap_symm_mul,
      basisMap_symm_mul, ModuleFlag.map_one_mat, ModuleFlag.map_one_mat] at res
    exact res
  | map a f h epi ha =>
    obtain ⟨wt, T, ht, rfl⟩ := hd
    obtain ⟨M, m, em, hm, om⟩ := ha ht allowed
    refine ⟨_, m.map (f.tensorRight k) (h.tensorRight Z) (msurj_kronecker epi msurj_one),
      ?_, ⟨wt.tensor hw, T.tensor W, hm, ?_⟩, om⟩
    · simp only [em, Arrow.tensorRight, castL, map_kron,
        Matrix.map_one _ (map_zero _) (map_one _), ModuleFlag.map_tensor, ModuleFlag.map_one_mat]
    · rw [Arrow.tensorRight, ModuleFlag.map_tensor, ModuleFlag.map_one_mat]
  | comap a f h mono ha =>
    obtain ⟨wt, T, ht, rfl⟩ := hd
    obtain ⟨M, m, em, hm, om⟩ := ha ht allowed
    have gf := a.good_at_generic (fun s hs => good s (allowed s hs))
    have gt := (root_weight ht).good ⟨D.zero, D.zero, RingHom.id _, rfl⟩
    refine ⟨_, m.comap (f.tensorRight k) (h.tensorRight Z) (minj_kronecker mono minj_one),
      ?_, ⟨wt.tensor hw, T.tensor W, hm, ?_⟩, om⟩
    · simp only [Arrow.tensorRight, castL, map_kron, Matrix.map_one _ (map_zero _) (map_one _)]
      rw [em]
      exact ModuleFlag.comap_tensor_left gf G (h.generic_mono mono)
    · exact (ModuleFlag.comap_tensor_left gt W mono).symm

/-- A strict product plan on one desk. Each tensor fuel occurrence
combines one original occurrence of the left and one of the right plan. -/
theorem Plan.Strict.tensor
    {G : ∀ (L : Type) [Field L], (D.A →+* L) → ModuleFlag L⸨X⸩ j}
    {a : Plan (Plan.evaluations D) i X F} {b : Plan (Plan.evaluations D) j Y G}
    (ha : a.Strict U) (hb : b.Strict V)
    (sa : ∀ s ∈ a.inputs, ok s) (sb : ∀ s ∈ b.inputs, ok s)
    (good : ∀ s, ok s → (s.flag K D.val).Good)
    (mul : ∀ s t, ok s → ok t → ok (s.tensor t)) :
    TensorWitness D ok (i := FI.of (i.α × j.α)) (fun z => (X z).tensor (Y z))
      ((F K D.val).tensor (G K D.val)) (U.tensor V) := by
  apply tensor_step a ha sa good _ (root_weight hb)
  intro s S hs ws
  apply TensorWitness.swap
  apply tensor_step b hb sb good _ ws
  intro t T ht wt
  exact ⟨_, .fuel (t.tensor s), rfl, wt.tensor ws, by
    change ∀ u ∈ [t.tensor s], ok u
    simpa using mul t s ht hs⟩

namespace Ordinary

/-- The tensor field of the ordinary Laurent laws, with input conditions
only at the common refinement and goodness only at its generic point. -/
theorem Realizes.tensor {P : Desk K → Prop} [IsDirectedOrder (Subtype P)] {ok : Inputs P}
    (stable : ok.Stable)
    (good : ∀ D s, ok D s → (s.flag K D.1.val).Good)
    (mul : ∀ D s t, ok D s → ok D t → ok D (s.tensor t))
    {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
    {X : Object P I} {Y : Object P J} {F G}
    (a : Realizes ok X F) (b : Realizes ok Y G) : Realizes ok (X.tensor Y) (F.tensor G) := by
  apply realizes_of_eventually
  filter_upwards [a.eventually stable, b.eventually stable, eventually_ge_atTop (X.tensor Y).D]
    with D h g q
  obtain ⟨ga, i, A, d, U, rfl, hd, sd⟩ := h
  obtain ⟨gb, j, B, e, V, rfl, he, se⟩ := g
  refine ⟨ga.tensor gb, q, ?_⟩
  rw [X.atDesk_tensor Y i j q]
  have eq : (fun p : EmbeddingReturn D.1 => p.shot ((X.atDesk i).tensor (Y.atDesk j))) =
      fun p => (p.shot (X.atDesk i)).tensor (p.shot (Y.atDesk j)) :=
    funext fun p => p.shot_tensor _ _
  rw [eq]
  obtain ⟨C, c, hc, hw, hs⟩ := Plan.Strict.tensor (D := D.1) hd he sd se (good D) (mul D)
  exact ⟨C, c, U.tensor V, hc, hw, hs⟩

end Ordinary

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
