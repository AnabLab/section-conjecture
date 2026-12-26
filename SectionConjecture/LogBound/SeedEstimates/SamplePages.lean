import SectionConjecture.LogBound.SeedEstimates.SeedBudgets
import SectionConjecture.LogBound.SeedEstimates.SampledFlags
import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Wire

/-!
# Sampling the columns of a marked page

trmark 7–64. Each input is a block in its specified grade and band,
or an added cold or hot block. First collect the original columns.
For a Laurent construction a pair of charts may take a subquotient
before specialization. The later central maps are kept out of this
sample. For a direct sum on a single band only the columns are renamed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.SamplePages

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open OAI.AlgebraicGeometry.ZilberPink Grid
open HodgeBounds Arena DigitWindows Circuit
open scoped Alphabet

variable {B : Type}

/-- A whole block on the indicated band. The relabelling of a seed
acts on the original pair of copies, before taking the product. -/
inductive Block (I : B → Type) (R : B → ℕ → Type) (C : Type) (r : Region)
  | anchor (hot : Bool)
  | seed (b : B) (g : R b r.len) (e : panel (I b) r ≃+ panel C r)

variable {I : B → Type} {R : B → ℕ → Type} {C : Type} {r : Region}

/-- The arithmetic source for this block. -/
def Block.feed : Block I R C r → Feed I R (panel C r)
  | .anchor h => .anchor h
  | .seed b g e => .seed b r g e

variable {J : Type} [Finite J] {W : J → Type} [∀ j, Finite (W j)] {K : J → Region}
  (v : ∀ j, Block I R (W j) (K j))

/-- Fix the seats before choosing the specialization or its marking. -/
abbrev sources : Sources I R where
  J := J
  X := fun j => panel (W j) (K j)
  feed j := (v j).feed

/-- The price format is uniform in the grades, the bands and the
particular blocks. It only uses the column counts and the coefficient
of the logarithmic upper bound on the band lengths. -/
theorem format (W : J → Type) [∀ j, Finite (W j)] (L : ℝ) :
    ∃ N : ℕ, ∀ {K : J → Region} {k : ℝ}, 1 ≤ k →
      (∀ j, (K j).len ≤ L * Real.log k) →
      ∀ {B : Type} {I : B → Type} {R : B → ℕ → Type}
        (v : ∀ j, Block I R (W j) (K j)), (sources v).Fits N k := by
  classical
  let n (j : J) := Nat.card (W j × Bool)
  let weight (j : J) := max (n j : ℝ) (n j * L * Real.log Digit.val)
  obtain ⟨U, hU⟩ := (Set.finite_range weight).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_ge (max (Nat.card J : ℝ) (max L U))
  obtain ⟨hJ, hL, h⟩ := (show (Nat.card J : ℝ) ≤ N ∧ L ≤ N ∧ U ≤ N by
    simpa only [max_le_iff] using hN)
  have size (j : J) := max_le_iff.mp ((hU (Set.mem_range_self j)).trans h)
  refine ⟨N, fun {K k} hk len {B I R} v => ?_⟩
  have hl := Real.log_nonneg hk
  have hd : 0 ≤ Real.log Digit.val := Real.log_nonneg (by exact_mod_cast Digit.prime.one_le)
  refine ⟨⟨?_, fun j => ?_, fun j => ?_⟩, fun j => ?_⟩
  · change Nat.card J ≤ N
    exact_mod_cast hJ
  · refine ((K j).width_columns (W j × Bool)).trans_le ?_
    calc
      _ ≤ n j * (L * Real.log k) * Real.log Digit.val :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (len j) (by positivity)) hd
      _ = n j * L * Real.log Digit.val * Real.log k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (size j).2 hl
  · change (v j).feed.Fits N k
    cases v j with
    | anchor => trivial
    | seed => exact (len j).trans (mul_le_mul_of_nonneg_right hL hl)
  · let := Fintype.ofFinite (W j × Bool)
    let d : CyclicCoordinates (panel (W j) (K j)) :=
      ⟨W j × Bool, fun _ => (K j).len, .refl _⟩
    have hj : n j ≤ N := by exact_mod_cast (size j).1
    exact d.rank_le_size.trans (by
      simpa only [CyclicCoordinates.size, d, n, Nat.card_eq_fintype_card]
        using hj)

variable {Y : Type} [AddCommGroup Y] {a : Arena} (T : ℝ) (song : BlockStates I R a)

/-- A subquotient on the full product of sources, on its original
bands. Its target may be any of the marked registers. -/
def sample (p : Pattern (∀ j, panel (W j) (K j)) Y) : SampleProduct I R Y :=
  ⟨sources v, p⟩

/-- The ungraded sample reads every specified seed, including repetitions. -/
def direct [PeriodBounds.Alphabet Y] (e : (∀ j, panel (W j) (K j)) ≃+ Y) :
    SampleProduct I R Y :=
  sample v ((Pattern.quotient (GoodChart.allQ (X := Y))).pre e)

theorem direct_sample [Arena.Facts] [PeriodBounds.Alphabet Y]
    (e : (∀ j, panel (W j) (K j)) ≃+ Y) :
    (direct v e).sample T song = run e.toEquiv ((sources v).emit T song) := by
  change ((Pattern.quotient (GoodChart.allQ (X := Y))).pre e).eval ((sources v).emit T song) = _
  rw [Pattern.eval_pre, Pattern.eval_quotient, gradeQ_allQ]

section Layout

variable (r : Region) (D : Groups.FI) (σ : (Σ j, W j) ≃ D.α)

/-- Place each column in both real copies of the given band. -/
def layout :
    (∀ j, panel (W j) r) ≃+ (Band.regionWire r D).X where
  toFun x c := x (σ.symm c.1).1 ((σ.symm c.1).2, c.2)
  invFun y j c := y (σ ⟨j, c.1⟩, c.2)
  left_inv x := funext fun j => funext fun c =>
    congrArg (fun z : Σ j, W j => x z.1 (z.2, c.2)) (σ.symm_apply_apply ⟨j, c.1⟩)
  right_inv y := funext fun c =>
    congrArg (fun z => y (z, c.2)) (σ.apply_symm_apply c.1)
  map_add' _ _ := rfl

/-- The placements before and after passing to characters are inverse
to one another. In particular the imaginary signs are unchanged. -/
theorem tr_layout [∀ j, Fintype (W j)] [Fintype J] :
    PairedData.tr (PairedData.pi (fun j => PairedData.stereo (W j) r))
      (Band.regionWire r D) (layout r D σ).toAddMonoidHom =
      (layout r D σ).symm.toAddMonoidHom := by
  refine (PairedData.tr_eq_iff ..).mpr fun x w => ?_
  rw [PairedData.char_pi, PairedData.char_pi,
    ← Equiv.sum_comp (σ.prodCongr (Equiv.refl Bool)),
    Fintype.sum_prod_type, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PairedData.char_pi, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  symm
  change (PairedData.wordSigned b r).char (x (σ ⟨j, i⟩, b))
    (w (σ.symm (σ ⟨j, i⟩)).1 ((σ.symm (σ ⟨j, i⟩)).2, b)) = _
  rw [Equiv.symm_apply_apply]
  rfl

variable (u : ∀ j, Block I R (W j) r)

/-- Both page types are obtained by substituting the corresponding
list of columns for D. This layout does not impose the diagonal. -/
def page : SampleProduct I R (Band.regionWire r D).X :=
  direct u (layout r D σ)

/-- The state on the marked page before any central restriction. -/
theorem page_sample [Arena.Facts] :
    (page r D σ u).sample T song =
      run (layout r D σ).toEquiv (packPi fun j => (u j).feed.emit T song) :=
  direct_sample u T song _

end Layout

section Error

variable (x y : BlockStates I R a)

/-- Only the selected grades contribute. An anchor in either copy
is constant across the comparison. -/
def Block.error : Block I R C r → ℝ
  | .anchor _ => 0
  | .seed b g _ => dist (x b r g) (y b r g)

theorem Block.dist_emit [Finite C] (z : Block I R C r) :
    dist (z.feed.emit T x) (z.feed.emit T y) = z.error x y := by
  cases z with
  | anchor => exact dist_self _
  | seed => exact dist_run _ _ _

theorem dist_sources [Fintype J] :
    dist ((sources v).emit T x) ((sources v).emit T y) ^ 2 =
      ∑ j, (v j).error x y ^ 2 := by
  unfold Sources.emit
  rw [sq_packPi]
  exact Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) ((v j).dist_emit T x y)

/-- A graded sample only needs control on the actual selected
sources, even if there are many other possible grades. -/
theorem dist_sample [Arena.Facts] [Fintype J] (p : Pattern (∀ j, panel (W j) (K j)) Y) :
    dist ((sample v p).sample T x) ((sample v p).sample T y) ^ 2 ≤
      ∑ j, (v j).error x y ^ 2 := by
  rw [← dist_sources v T x y, sq_le_sq₀ dist_nonneg dist_nonneg]
  exact (Arena.dist_gradeQ ..).trans (Arena.dist_gradeK ..)

theorem dist_page [Arena.Facts] [Fintype J] (r : Region) (D : Groups.FI)
    (σ : (Σ j, W j) ≃ D.α) (u : ∀ j, Block I R (W j) r) :
    dist ((page r D σ u).sample T x) ((page r D σ u).sample T y) ^ 2 =
      ∑ j, (u j).error x y ^ 2 := by
  rw [page_sample, page_sample, dist_run]
  exact dist_sources u T x y

variable [Arena.Facts] [Fintype J] {k ε δ S C' : ℝ}

/-- Change the selected feeds on the boundary while retaining the
entire original disk, in particular the very same centre. -/
theorem transfer (p : Pattern (∀ j, panel (W j) (K j)) Y)
    {x y : ℂ → ℝ → BlockStates I R a} {f : ℂ → a Y} {sector : Set ℝ}
    (h : SpecAt T k S C' δ (fun z t => (sample v p).sample T (x z t)) f sector)
    (le : δ ≤ ε)
    (close : ∀ z, ‖z‖ = Real.exp (-S) → ∀ t ∈ sector,
      ∑ j, (v j).error (x z t) (y z t) ^ 2 ≤ ((ε - δ) * √(Real.log k)) ^ 2) :
    SpecAt T k S C' ε (fun z t => (sample v p).sample T (y z t)) f sector := by
  refine ⟨h.holo, h.caps, fun z hz t ht => ?_, (h.weaken le_rfl le (Set.Subset.refl _)).center⟩
  have hxy := (sq_le_sq₀ dist_nonneg
    (mul_nonneg (sub_nonneg.mpr le) (Real.sqrt_nonneg _))).mp
      ((dist_sample v T (x z t) (y z t) p).trans (close z hz t ht))
  exact (dist_triangle _ _ _).trans ((add_le_add (h.circle z hz t ht) hxy).trans_eq (by ring))

/-- On a direct page the squared-error condition at all phases
is also necessary. This tests just the selected block assignments. -/
theorem circle_iff (r : Region) (D : Groups.FI)
    (σ : (Σ j, W j) ≃ D.α) (u : ∀ j, Block I R (W j) r)
    {Θ : Type} (state : Θ → BlockStates I R a) (he : 0 ≤ ε) :
    (∀ t, dist ((page r D σ u).sample T x) ((page r D σ u).sample T (state t)) ≤
      ε * √(Real.log k)) ↔
    ∀ t, ∑ j, (u j).error x (state t) ^ 2 ≤ (ε * √(Real.log k)) ^ 2 := by
  refine forall_congr' fun t => ?_
  rw [← dist_page T x (state t) r D σ u, sq_le_sq₀ dist_nonneg (by positivity)]

end Error

end
end SectionConjecture.LogBound.SeedEstimates.SamplePages
