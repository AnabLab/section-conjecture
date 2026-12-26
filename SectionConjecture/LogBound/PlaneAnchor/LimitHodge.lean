import OAI.NumberTheory.Transcendence.Groups.Hodge.Action

/-!
# A complex shear of the Hodge filtration

In the plane quotient the Legendre limiting line changes the Hodge flag
by `1 + s • A`. Although the scalar can be complex, each induced flag on a
weight grade is unchanged. The conjugate flag has the same property because
the weight filtration is defined over the rationals.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LimitHodge

open OAI.NumberTheory.Transcendence.Groups

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {A : Module.End ℂ V} (sq : A ^ 2 = 0) (s : ℂ)

private theorem shear_apply (A : Module.End ℂ V) (s : ℂ) (x : V) :
    (1 + s • A) x = x + s • A x := rfl

include sq

private theorem square_apply (x : V) : A (A x) = 0 := by
  simpa [pow_two] using DFunLike.congr_fun sq x

private theorem apply_shear (x : V) : A ((1 + s • A) x) = A x := by
  simp [square_apply sq]

theorem shear_surjective : Function.Surjective (1 + s • A : Module.End ℂ V) := by
  intro x
  exact ⟨x - s • A x, by simp [square_apply sq]⟩

/-- A flag step before and after the shear has the same image in
`W i / W (i - 1)`, expressed in the lattice of submodules. -/
theorem graded_eq {W : ℤ → Submodule ℂ V} (mono : Monotone W)
    (lower : ∀ i, (W i).map A ≤ W (i - 1)) (i : ℤ) (F : Submodule ℂ V) :
    W (i - 1) ⊔ W i ⊓ F.map (1 + s • A) = W (i - 1) ⊔ W i ⊓ F := by
  have step : W (i - 1) ≤ W i := mono (by omega)
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rintro _ ⟨hx, y, hy, rfl⟩
    have e : s • A y ∈ W (i - 1) := by
      rw [← apply_shear sq s y]
      exact (W _).smul_mem _ (lower i ⟨_, hx, rfl⟩)
    have h : y ∈ W i := by
      simpa [shear_apply] using (W i).sub_mem hx (step e)
    rw [shear_apply, add_comm]
    exact Submodule.add_mem_sup e ⟨h, hy⟩
  · refine sup_le le_sup_left ?_
    rintro x ⟨hx, hf⟩
    have e : s • A x ∈ W (i - 1) := (W _).smul_mem _ (lower i ⟨x, hx, rfl⟩)
    have h : x + s • A x ∈ W i ⊓ F.map (1 + s • A) :=
      ⟨(W i).add_mem hx (step e), x, hf, rfl⟩
    rw [sup_comm]
    simpa using Submodule.sub_mem_sup h e

/-- On the invariant subspace the flag itself is unchanged. -/
theorem mem_map_iff_of_ker (F : Submodule ℂ V) {x : V} (hx : x ∈ LinearMap.ker A) :
    x ∈ F.map (1 + s • A) ↔ x ∈ F := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have e : A y = 0 := (apply_shear sq s y).symm.trans (LinearMap.mem_ker.mp hx)
    simpa [shear_apply, e] using hy
  · exact fun h => ⟨x, h, by simp [LinearMap.mem_ker.mp hx]⟩

theorem ker_inf_map (F : Submodule ℂ V) :
    LinearMap.ker A ⊓ F.map (1 + s • A) = LinearMap.ker A ⊓ F := by
  ext x
  exact ⟨fun h => ⟨h.1, (mem_map_iff_of_ker sq s F h.1).mp h.2⟩,
    fun h => ⟨h.1, (mem_map_iff_of_ker sq s F h.1).mpr h.2⟩⟩

end Linear

variable {n : Type} [DecidableEq n] [Fintype n]
  (M : MHS n) {A : Module.End ℂ (n → ℂ)} (sq : A ^ 2 = 0)
  (lower : ∀ i, (M.W i).map A ≤ M.W (i - 1)) (s : ℂ)

include sq lower

theorem conjugate_graded_eq (i : ℤ) (F : Submodule ℂ (n → ℂ)) :
    M.W (i - 1) ⊔ M.W i ⊓ conjSub (F.map (1 + s • A)) =
      M.W (i - 1) ⊔ M.W i ⊓ conjSub F := by
  simpa only [map_sup, map_inf, M.conjSub_W] using
    congrArg conjSub (graded_eq sq s M.opposed.monoW lower i F)

/-- Both opposed flags on each weight grade are unchanged. -/
theorem opposed :
    IsOpposed M.W (fun p => (M.F p).map (1 + s • A))
      (fun q => conjSub ((M.F q).map (1 + s • A))) := by
  have anti : Antitone (fun p => (M.F p).map (1 + s • A)) :=
    fun _ _ h => Submodule.map_mono (M.opposed.antiF h)
  obtain ⟨b, hb⟩ := M.opposed.botF
  obtain ⟨t, ht⟩ := M.opposed.topF
  have bot : (M.F b).map (1 + s • A) = ⊥ := by rw [hb, Submodule.map_bot]
  have top : (M.F t).map (1 + s • A) = ⊤ := by
    rw [ht, Submodule.map_top, LinearMap.range_eq_top.mpr (shear_surjective sq s)]
  refine ⟨M.opposed.monoW, anti, fun _ _ h => conjSub.monotone (anti h),
    M.opposed.botW, M.opposed.topW, ⟨b, bot⟩, ⟨t, top⟩,
    ⟨b, by rw [bot, map_bot]⟩, ⟨t, by rw [top, map_top]⟩, ?_, ?_⟩
  · intro i p q e
    rw [graded_eq sq s M.opposed.monoW lower, conjugate_graded_eq M sq lower s]
    exact M.opposed.disjoint i p q e
  · intro i p q e
    rw [sup_assoc, sup_sup_distrib_left, graded_eq sq s M.opposed.monoW lower,
      conjugate_graded_eq M sq lower s, ← sup_sup_distrib_left, ← sup_assoc]
    exact M.opposed.spanning i p q e

/-- Shear the Hodge flag while keeping the rational weight filtration. -/
def shear : MHS n where
  W := M.W
  F p := (M.F p).map (1 + s • A)
  defined_W := M.defined_W
  opposed := opposed M sq lower s

@[simp] theorem shear_W : (shear M sq lower s).W = M.W := rfl

theorem shear_F (p : ℤ) :
    (shear M sq lower s).F p = (M.F p).map (1 + s • A) := rfl

/-- Equality of the restricted filtrations on the kernel, in subtype coordinates. -/
theorem shear_F_ker (p : ℤ) :
    ((shear M sq lower s).F p).comap (LinearMap.ker A).subtype =
      (M.F p).comap (LinearMap.ker A).subtype := by
  ext x
  exact mem_map_iff_of_ker sq s (M.F p) x.property

end SectionConjecture.LogBound.PlaneAnchor.LimitHodge
