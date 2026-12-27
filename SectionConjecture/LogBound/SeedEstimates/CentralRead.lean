import SectionConjecture.LogBound.SeedEstimates.CentralPlan
import SectionConjecture.LogBound.SeedEstimates.RationalRead

/-!
# One restriction and rational output for the specialized diagram

For #2721, trmark 7–31. Use the actual Betti matrices of the central arrows.
The input is the ordered list of all the Laurent outputs, retaining repetitions.
No new choice of representatives is made at a translated centre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Function
namespace RationalRead

variable {W Z I J : Type} [Fintype W] [Fintype Z] [Fintype I] [Fintype J]
  [DecidableEq W] [DecidableEq I] [DecidableEq J] {L : Type} [Field L] [CharZero L]
  {a : RationalRead W I} {A : ModuleFlag L W} {T : ModuleFlag L I}

/-- Restrict every step to the same kernel, then read its image. -/
def Carries (a : RationalRead W I) (A : ModuleFlag L W) (T : ModuleFlag L I) : Prop :=
  ∀ j y, y ∈ T j ↔ ∃ x ∈ A j, a.Reads x y

theorem carries_start (V : ModuleFlag L W) : (start W).Carries V V := by
  intro j y
  simp only [reads_start, exists_eq_right]

omit [DecidableEq W] [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] in
theorem Carries.join {b : RationalRead Z J} {B : ModuleFlag L Z} {U : ModuleFlag L J}
    (l : a.Carries A T) (r : b.Carries B U) :
    (a.join b).Carries (A.plus B) (T.plus U) := by
  intro j y
  simp only [ModuleFlag.mem_plus, reads_join, l j, r j]
  constructor
  · rintro ⟨⟨x, hx, ex⟩, ⟨z, hz, ez⟩⟩
    exact ⟨Sum.elim x z, ⟨hx, hz⟩, ex, ez⟩
  · rintro ⟨x, ⟨hx, hz⟩, ex, ez⟩
    exact ⟨⟨_, hx, ex⟩, ⟨_, hz, ez⟩⟩

omit [DecidableEq W] [DecidableEq I] [DecidableEq J] [Fintype J] in
theorem Carries.after (f : Matrix J I ℚ) (h : a.Carries A T) :
    (a.after f).Carries A (T.map (f.map (algebraMap ℚ L))) := by
  intro j y
  simp only [ModuleFlag.mem_map, h j, reads_after]
  constructor
  · rintro ⟨z, ⟨x, hx, e⟩, rfl⟩
    exact ⟨x, hx, z, e, rfl⟩
  · rintro ⟨x, hx, z, e, rfl⟩
    exact ⟨z, ⟨x, hx, e⟩, rfl⟩

omit [DecidableEq W] in
theorem Carries.before (f : Matrix I J ℚ) (g : Matrix J I ℚ) (hg : g * f = 1)
    (h : a.Carries A T) :
    (a.before f g).Carries A (T.comap (f.map (algebraMap ℚ L))) := by
  intro j y
  simp only [ModuleFlag.mem_comap, h j, reads_before _ _ _ hg]

/-- The rational restriction inside the original wires. -/
def space (a : RationalRead W I) : Submodule ℚ (W → ℚ) := a.test.mulVecLin.ker

/-- The remaining output map after the restriction. -/
def value (a : RationalRead W I) : a.space →ₗ[ℚ] (I → ℚ) :=
  a.out.mulVecLin.comp a.space.subtype

omit [DecidableEq W] [DecidableEq I] [Fintype I] in
theorem rational (x : W → ℚ) (y : I → ℚ) :
    a.Reads x y ↔ ∃ e : x ∈ a.space, a.value ⟨x, e⟩ = y := by
  have test : a.test.map (algebraMap ℚ ℚ) = a.test := by ext; simp
  have out : a.out.map (algebraMap ℚ ℚ) = a.out := by ext; simp
  rw [Reads, test, out]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun ⟨h, e⟩ => ⟨h, e⟩⟩

omit [DecidableEq W] [DecidableEq I] [Fintype I] in
theorem Carries.strict {U : ModuleFlag ℚ W} {V : ModuleFlag ℚ I}
    (h : a.Carries U V) (j : ℤ) :
    ((U j).comap a.space.subtype).map a.value = V j := by
  ext y
  rw [h j]
  constructor
  · rintro ⟨x, hx, e⟩
    exact ⟨x, hx, rational (a := a) _ _ |>.mpr ⟨x.property, e⟩⟩
  · rintro ⟨x, hx, e⟩
    obtain ⟨l, r⟩ := (rational (a := a) _ _).mp e
    exact ⟨⟨x, l⟩, hx, r⟩

end RationalRead

attribute [local instance] Clarity.holds


namespace CentralPlan

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {I : Type} [DecidableEq I] [Fintype I]
    {X : Panel 2 D.1 I} {F : ModuleFlag K I} {s : LivePlan ok D}

/-- The input of the rational restriction is itself a single panel on the desk.
Only specialization leaves and their ordered sums enter this panel. -/
theorem input_panel (h : CentralPlan ok D X F s) :
    ∃ Z : Panel 2 D.1 s.root.n, ∀ p, s.root.shot p = p.shot Z := by
  induction h with
  | sp X => exact ⟨X, fun _ => rfl⟩
  | plus _ _ l r =>
    obtain ⟨A, ha⟩ := l
    obtain ⟨B, hb⟩ := r
    refine ⟨A.sum B, fun p => ?_⟩
    exact (congrArg₂ PointComparison.sum (ha p) (hb p)).trans (p.shot_sum A B).symm
  | map _ _ _ ih | comap _ _ _ ih => exact ih

/-- A left inverse is only used on inputs satisfying the image equation. -/
def read (h : CentralPlan ok D X F s) : RationalRead s.root.n I := by
  induction h with
  | sp X => exact .start _
  | plus _ _ l r => exact l.join r
  | map u _ _ a => exact a.after u.β
  | comap u mono _ a =>
    exact a.before u.β (minj_iff_leftInverse.mp ((u.dR_inj D.1.val).mpr mono)).choose

omit [Tangent.Current] in
private theorem rat_map {I J : Type} (f : Matrix I J ℚ) :
    f.map (algebraMap ℚ ℚ) = f := by
  ext
  simp

/-- On the whole ordered diagram, the restriction and its output are strict
for the actual weight step at every embedding and return. -/
theorem weights (h : CentralPlan ok D X F s) :
    ∃ T : ModuleFlag ℚ I, WeightAt (n := FI.of I) (fun p : EmbeddingReturn D.1 => p.shot X) T ∧
      h.read.Carries s.root.weight T := by
  induction h with
  | sp X t W strict =>
    exact ⟨W, root_weight strict, RationalRead.carries_start W⟩
  | @plus I J _ _ _ _ X Y _ _ _ _ _ _ l r =>
    obtain ⟨U, hu, cu⟩ := l
    obtain ⟨V, hv, cv⟩ := r
    refine ⟨U.plus V, ?_, cu.join cv⟩
    have hsum := WeightAt.OrderedSum (i := FI.of I) (j := FI.of J) _ _ U V hu hv
    have e : (fun p : EmbeddingReturn D.1 => p.shot (X.sum Y)) =
        (fun p => (p.shot X).sum (p.shot Y)) := funext fun p => p.shot_sum X Y
    exact e.symm ▸ hsum
  | @map I J _ _ _ _ X Y _ _ u epi _ ih =>
    obtain ⟨T, ht, ct⟩ := ih
    let b : Arrow D.1.A (FI.of I) (FI.of J) := ⟨u.dR, u.β⟩
    obtain ⟨_, hw⟩ := Arrow.StrictEpi (i := FI.of I) (j := FI.of J)
      (U := .plain X) (V := .plain Y) b D.1.val id T (plain_map u) epi ht
    refine ⟨T.map u.β, hw, ?_⟩
    have h := ct.after u.β
    rw [rat_map] at h
    exact h
  | @comap I J _ _ _ _ X Y _ _ u mono _ ih =>
    obtain ⟨T, ht, ct⟩ := ih
    let b : Arrow D.1.A (FI.of I) (FI.of J) := ⟨u.dR, u.β⟩
    obtain ⟨inj, hw⟩ := Arrow.StrictMono (i := FI.of I) (j := FI.of J)
      (U := .plain X) (V := .plain Y) b D.1.val id T (plain_map u) mono ht
    refine ⟨T.comap u.β, hw, ?_⟩
    have h := ct.before u.β _ (minj_iff_leftInverse.mp inj).choose_spec
    rw [rat_map] at h
    exact h



/-- The quotient remains onto before adjoining the cold integral target.
This statement concerns the rational vector spaces. -/
theorem lifts (h : CentralPlan ok D X F s) :
    ∀ y : I → ℚ, ∃ x, h.read.Reads x y := by
  induction h with
  | sp =>
    exact fun y => ⟨y, (RationalRead.reads_start y y).mpr rfl⟩
  | plus _ _ l r =>
    intro y
    obtain ⟨x, hx⟩ := l (y ∘ Sum.inl)
    obtain ⟨z, hz⟩ := r (y ∘ Sum.inr)
    exact ⟨Sum.elim x z, (RationalRead.reads_join _ _ _ _).mpr ⟨hx, hz⟩⟩
  | map u epi child ih =>
    intro y
    obtain ⟨z, hz⟩ := (u.dR_surj D.1.val).mpr epi y
    obtain ⟨x, hx⟩ := ih z
    refine ⟨x, (child.read.reads_after u.β x y).mpr ⟨z, hx, ?_⟩⟩
    rwa [rat_map]
  | comap u mono child ih =>
    intro y
    obtain ⟨x, hx⟩ := ih (u.β *ᵥ y)
    have inj : Injective u.β.mulVec := (u.dR_inj D.1.val).mpr mono
    refine ⟨x, (child.read.reads_before u.β _
      (minj_iff_leftInverse.mp inj).choose_spec x y).mpr ?_⟩
    rwa [rat_map]

/-- The unadjusted arithmetic system in the original ordered coordinates.
It gives the 'before' field of a lattice adjustment at every return. -/
theorem original (h : CentralPlan ok D X F s) :
    ∃ Z : ArithmeticSystem 2 D.1 s.root.n, ∀ p, (s.root.shot p).tr = p.move Z := by
  obtain ⟨Y, e⟩ := h.input_panel
  exact ⟨Y.toArithmeticSystem, fun p => congrArg (·.tr) (e p)⟩


/-- The strict rational map on the kernel, in the form used to clear
denominators before the level is chosen. -/
theorem restriction (h : CentralPlan ok D X F s) :
    Surjective h.read.value ∧ ∃ T : ModuleFlag ℚ I,
      WeightAt (n := FI.of I) (fun p : EmbeddingReturn D.1 => p.shot X) T ∧
      ∀ j, ((s.root.weight j).comap h.read.space.subtype).map h.read.value = T j := by
  obtain ⟨T, ht, e⟩ := h.weights
  refine ⟨?_, T, ht, e.strict⟩
  intro y
  obtain ⟨x, hx⟩ := h.lifts y
  obtain ⟨l, r⟩ := (RationalRead.rational (a := h.read) _ _).mp hx
  exact ⟨⟨x, l⟩, r⟩

end CentralPlan
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
