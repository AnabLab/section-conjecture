import SectionConjecture.LogBound.Variation.Energy

/-!
# Uniform speed bounds in bounded rank

[A, Theorem G.12] and erratum A-1, step 1. Pass from
the pairwise hypotheses of LineBudget to the varying
finite products in any Hodge-orthonormal frame.
-/

namespace SectionConjecture.LogBound.Variation

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds Vec Schanuel Schanuel.MovingFlags Schanuel.CAT LimitStates
open SurfaceMetric MumfordTate.Spec MumfordTate.H.VHS
open Filter Topology
open scoped UpperHalfPlane

variable [Digit] {α : Type} {B : Batch α} {t : Therm} {P : PairGauge}
  {K : LogScale B.U} {N : ℕ} {W : Square B t} {T : Filter α}

attribute [local instance] node_finite
local instance : Vec.Speed := Vec.Speed.holds
local instance : Vec.MoreSpeed := Vec.MoreSpeed.holds
variable [∀ i, (B.arena i).FlagInterpolation] [∀ i, (B.arena i).Fold]

/-- One speed bound at every pair of sites. Repetition of
sites is allowed, in particular on the diagonal. -/
structure AtIndex (N : ℕ) (W : Square B t) (k : α) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  Maxwell : ∀ i : Node N, (W.raw i k).Maxwell
  rate : ∀ i j : Node N, OrbitBound (pair (W.raw i k) (W.raw j k)) R

/-- A single exponent for all pairs, valid for the given
filter, including the pointwise version with the top filter. -/
theorem pairs (h : LineBudget P K N W T) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in T, AtIndex N W k (Real.exp (c * K.height k)) := by
  choose c hc using fun x : Node N × Node N =>
    h.rate _ _ x.1.property x.2.property
  obtain ⟨b, hb⟩ := (Set.finite_range c).bddAbove
  refine ⟨max b 1, lt_max_of_lt_right zero_lt_one, ?_⟩
  have hn : ∀ᶠ k in T, ∀ i : Node N, (W.raw i k).Maxwell :=
    eventually_all.mpr fun i => h.node _ i.property
  filter_upwards [h.height, hn, eventually_all.mpr hc] with k hk hm hr
  refine ⟨(Real.exp_pos _).le, hm, fun i j => ?_⟩
  apply Vec.MoreSpeed.atA.orbitMono (hr (i, j))
  exact Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_right
    ((hb (Set.mem_range_self (i, j))).trans (le_max_left _ _)) (zero_le_one.trans hk)

variable {k : α} {R : ℝ} {d : ℕ}

/-- Pass from pair estimates to any product of size at most
the rank bound. The estimate is independent of the indexing
type, and the list can be chosen after k. -/
theorem product (a : AtIndex N W k R)
    {I : Type} [Fintype I] [DecidableEq I] (hd : Fintype.card I ≤ d)
    (f : I → ℤ × ℤ) (hf : ∀ i, Grid.In N (f i)) :
    OrbitBound (StateSpace.cfamily fun i => W.raw (f i) k) ((d : ℝ) ^ 2 * R) := by
  let s : I → Node N := fun i => ⟨_, hf i⟩
  have h := Vec.Speed.atA.family_of (fun i => W.raw (f i) k) a.nonneg
    (fun i => a.Maxwell (s i))
    (fun i => Vec.Speed.atA.pair_dial (a.rate (s i) (s i)))
    (fun i j _ => Vec.MoreSpeed.atA.pair_shear (a.rate (s i) (s j)))
  apply Vec.MoreSpeed.atA.orbitMono h
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hd) _) a.nonneg

end
end SectionConjecture.LogBound.Variation
