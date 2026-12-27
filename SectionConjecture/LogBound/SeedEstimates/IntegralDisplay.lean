import SectionConjecture.LogBound.JointPlan.Centres.IntegralFlagBasis
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.IntegralFrames
import SectionConjecture.LogBound.SeedEstimates.LivePlan
import SectionConjecture.LogBound.SeedEstimates.TensorArrows

/-!
# The integral display of an ordinary weight filtration

For #2721 and #3672, trmark 7–31. Intersect the weight cuts with the
original integer lattice, split these saturated sublattices together,
and transport the result back to the original rational coordinates.
This changes the measured display only. The original digit wires stay
in their given marking (trperiod 1330–1334).
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation

variable {I : Type}

private def embed : (I → ℤ) →ₗ[ℤ] (I → ℚ) :=
  LinearMap.pi fun i => (algebraMap ℤ ℚ).toIntLinearMap.comp (LinearMap.proj i)

private def lattice (V : Submodule ℚ (I → ℚ)) : Submodule ℤ (I → ℤ) :=
  (V.restrictScalars ℤ).comap embed

private theorem lattice_pure (V : Submodule ℚ (I → ℚ)) :
    Module.IsTorsionFree ℤ ((I → ℤ) ⧸ lattice V) := by
  let f := (V.mkQ.restrictScalars ℤ).comp (embed (I := I))
  have eq : lattice V = LinearMap.ker f := by
    ext x
    exact (Submodule.Quotient.mk_eq_zero V).symm
  let L := (lattice V).liftQ f eq.le
  have inj : Function.Injective L :=
    LinearMap.ker_eq_bot.mp ((lattice V).ker_liftQ_eq_bot' f eq)
  let : Module.IsTorsionFree ℤ ((I → ℚ) ⧸ V) := Module.IsTorsionFree.trans ℚ
  exact Function.Injective.moduleIsTorsionFree _ inj (map_smul L)

variable [Fintype I] [DecidableEq I]

/-- Put the decreasing filtration on the increasing scale of the integral cuts.
A rational frame suffices here to locate the finitely many possible jumps. -/
private theorem split_lattice {W : ModuleFlag ℚ I} (h : W.Good) :
    ∃ (b : Module.Basis I ℤ (I → ℤ)) (wt : I → ℤ),
      ∀ (k : ℤ) (x : I → ℤ), embed x ∈ W k ↔ ∀ i, (-wt) i < k → b.repr x i = 0 := by
  obtain ⟨M, d, frame⟩ := h.exists_framed
  let μ : I → ℝ := fun i => -(d i : ℝ)
  let F : ℝ → Submodule ℤ (I → ℤ) := fun t => lattice (W ⌈-t⌉)
  have cuts (t u : ℝ) (inc : ∀ i, μ i ≤ t → μ i ≤ u) : F t ≤ F u := by
    intro x hx
    change embed x ∈ W ⌈-t⌉ at hx
    change embed x ∈ W ⌈-u⌉
    rw [frame, mem_framed] at hx ⊢
    obtain ⟨v, hv, eq⟩ := hx
    refine ⟨v, fun i hi => hv i ?_, eq⟩
    rw [Int.lt_ceil] at hi ⊢
    exact lt_of_not_ge fun e => (not_le.mpr hi) (neg_le.mp (inc i (neg_le.mp e)))
  have top (t : ℝ) (ht : ∀ i, μ i ≤ t) : F t = ⊤ := by
    obtain ⟨k, hk⟩ := h.top
    refine top_unique (le_trans ?_ (cuts (-(k : ℝ)) t fun i _ => ht i))
    intro x _
    change embed x ∈ W ⌈- -(k : ℝ)⌉
    simp [hk]
  have bot (t : ℝ) (ht : ∀ i, t < μ i) : F t = ⊥ := by
    obtain ⟨k, hk⟩ := h.bot
    refine bot_unique ((cuts t (-(k : ℝ)) fun i hi => False.elim ((ht i).not_ge hi)).trans ?_)
    intro x hx
    change embed x ∈ W ⌈- -(k : ℝ)⌉ at hx
    simp only [neg_neg, Int.ceil_intCast, hk, Submodule.mem_bot] at hx
    exact funext fun i => Int.cast_injective (α := ℚ) ((congrFun hx i).trans (Int.cast_zero.symm))
  obtain ⟨b, w, range, cut⟩ := JointPlan.Centres.exists_integral_flag_basis μ F
    (fun _ => lattice_pure _) top bot cuts
  let e : I ≃ Fin (Module.finrank ℤ (I → ℤ)) := Fintype.equivOfCardEq (by simp)
  choose j hj using range
  refine ⟨b.reindex e.symm, fun i => -d (j (e i)), fun k x => ?_⟩
  have hcut := cut (-(k : ℝ)) x
  change embed x ∈ W ⌈- -(k : ℝ)⌉ ↔ _ at hcut
  rw [neg_neg, Int.ceil_intCast] at hcut
  rw [hcut, ← e.forall_congr_right]
  simp only [← hj, μ, neg_lt_neg_iff, Int.cast_lt, Pi.neg_apply, neg_neg,
    Module.Basis.repr_reindex_apply, Equiv.symm_symm]

open scoped nonZeroDivisors in
/-- An integral coordinate test extends to every rational vector after
clearing a common denominator. -/
private theorem rational_test {W : ModuleFlag ℚ I} (g : GL I ℤ) (wt : I → ℤ)
    (cut : ∀ (k : ℤ) (x : I → ℤ), embed x ∈ W k ↔
      ∀ i, (-wt) i < k → (g.val *ᵥ x) i = 0) (k : ℤ) (x : I → ℚ) :
    x ∈ W k ↔ (g.val.map (Int.castRingHom ℚ)) *ᵥ x ∈ std (-wt) k := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose y hy using hb
  have eq : embed y = (b.val : ℚ) • x := by
    funext i
    exact (hy i).trans (Algebra.smul_def _ _)
  have nz : (b.val : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero b.property
  rw [← (W k).smul_mem_iff nz, ← (std (-wt) k).smul_mem_iff nz, ← mulVec_smul,
    ← eq, cut, mem_std]
  have mapped := RingHom.map_mulVec (Int.castRingHom ℚ) g.val y
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  change _ ↔ (g.val.map (Int.castRingHom ℚ) *ᵥ (Int.castRingHom ℚ ∘ y)) i = 0
  rw [← mapped i]
  exact (Int.cast_eq_zero (α := ℚ)).symm

/-- Choose a unimodular change on the original lattice. Its direction is
from the given Betti coordinates to the graded display coordinates. -/
theorem integral_display {W : ModuleFlag ℚ I} (h : W.Good) :
    ∃ (g : GL I ℤ) (wt : I → ℤ),
      W.map (g.val.map (Int.castRingHom ℚ)) = std (-wt) := by
  obtain ⟨b, wt, cut⟩ := split_lattice h
  let L := LinearMap.GeneralLinearGroup.ofLinearEquiv b.equivFun
  let g := GeneralLinearGroup.toLin.symm L
  have coords (x : I → ℤ) (i : I) : (g.val *ᵥ x) i = b.repr x i := by
    change ((GeneralLinearGroup.toLin g).val x) i = _
    rw [show GeneralLinearGroup.toLin g = L from GeneralLinearGroup.toLin.apply_symm_apply L]
    rfl
  have test := rational_test (W := W) g wt (by simpa only [coords] using cut)
  refine ⟨g, wt, ?_⟩
  let M := GeneralLinearGroup.map (Int.castRingHom ℚ) g
  ext k x
  rw [ModuleFlag.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (test k y).mp hy
  · intro hx
    have e : M.val *ᵥ (M⁻¹.val *ᵥ x) = x := by
      rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
    refine ⟨_, (test k _).mpr ?_, e⟩
    exact e.symm ▸ hx

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {E : Subtype P} {ok : Inputs P}

/-- The weight-adapted basis and its complex realization can both be
fixed from the live plan before choosing the compact landing set. -/
theorem LivePlan.integral_display (s : LivePlan ok E) :
    ∃ (g : GL s.root.n.α ℤ) (b : GL s.root.n.α ℂ),
      g.val.map (Int.castRingHom ℂ) = b.val ∧
      ∃ wt : s.root.n.α → ℤ,
        s.root.weight.map (g.val.map (Int.castRingHom ℚ)) = std (-wt) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (EmbeddingReturn E.1))
  obtain ⟨g, wt, eq⟩ := Ordinary.integral_display ((root_weight s.strict).good p)
  exact ⟨g, GeneralLinearGroup.map (Int.castRingHom ℂ) g, rfl, wt, eq⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
