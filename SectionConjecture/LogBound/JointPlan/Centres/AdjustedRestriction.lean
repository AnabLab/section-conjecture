import SectionConjecture.LogBound.JointPlan.Centres.ClearedLattice
import SectionConjecture.LogBound.JointPlan.Centres.IntegralFlagBasis
import SectionConjecture.LogBound.JointPlan.Centres.MarkedRestriction
import SectionConjecture.LogBound.JointPlan.Centres.StrictRead

/-!
# The marked restriction from the specialized rational weight filtration

For #2720, doubt 5 of #3672, trmark 7–31 and the two integral lifting
steps in Proof-RankTable. Assume strictness for the specialized read
map. Take the intersection with the original lattice, clear the two
indices uniformly, and mark the entire adjusted lattice once. The
output coordinates stay in the prescribed monomial basis.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.ClearedLattice

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet
open MarkedWires Restriction.Basis

private theorem finite_cuts {I Y : Type} [Finite I] [PartialOrder Y] [Nonempty Y]
    (μ : I → ℝ) (A : ℝ → Y)
    (cuts : ∀ t u, (∀ i, μ i ≤ t → μ i ≤ u) → A t ≤ A u) :
    (Set.range A).Finite := by
  let s (t : ℝ) := {i | μ i ≤ t}
  have h : Function.FactorsThrough A s := by
    intro t u e
    exact le_antisymm (cuts t u fun i hi => (Set.ext_iff.mp e i).mp hi)
      (cuts u t fun i hi => (Set.ext_iff.mp e i).mpr hi)
  obtain ⟨f, rfl⟩ := (Function.factorsThrough_iff A).mp h
  exact (Set.finite_range f).subset (Set.range_comp_subset_range s f)

private theorem pure_intersection {N X : Type} [AddCommGroup N] [AddCommGroup X]
    [Module ℚ X] (i : N →ₗ[ℤ] X) (A : Submodule ℚ X) :
    Module.IsTorsionFree ℤ (N ⧸ ((A.restrictScalars ℤ).comap i)) := by
  let F := (A.restrictScalars ℤ).comap i
  have e : F = rationalCut i F := by
    refine le_antisymm (le_rationalCut i F) ?_
    have h : Submodule.span ℚ (i '' (F : Set N)) ≤ A :=
      Submodule.span_le.mpr (by rintro _ ⟨x, hx, rfl⟩; exact hx)
    exact fun x hx => h (show i x ∈ Submodule.span ℚ (i '' (F : Set N)) from hx)
  change Module.IsTorsionFree ℤ (N ⧸ F)
  rw [e]
  exact pure_rationalCut i F

set_option maxHeartbeats 400000 in
/-- The two uniform multipliers and an integral marking of the resulting
model. The marking identifies every ambient cut and the restriction
kernel. The last two conditions are the inputs to the adapted
splitting of #3975. The readout in this marking still recovers the
original map after multiplication by the first multiplier. -/
theorem exists_adjusted_restriction {M Q X Y I : Type}
    [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    [AddCommGroup Q] [Module.Finite ℤ Q] [AddCommGroup X] [Module ℚ X]
    [AddCommGroup Y] [Module ℚ Y] [Finite I] {h d R : ℕ}
    (p : M →ₗ[ℤ] Q) (hp : Function.Surjective p)
    (f : p.ker →ₗ[ℤ] (Request h d ⊕ Coeff h d R → ℤ))
    (i : M →ₗ[ℤ] X) (hi : Function.Injective i)
    (full : Submodule.span ℚ (Set.range i) = ⊤)
    (j : Q →ₗ[ℤ] Y) (hj : Function.Injective j)
    (L : Submodule ℚ X) (hL : ∀ x, x ∈ p.ker ↔ i x ∈ L)
    (g : L →ₗ[ℚ] (Request h d ⊕ Coeff h d R → ℚ))
    (agree : ∀ (x : p.ker) c, g ⟨i x, (hL x).mp x.property⟩ c = (f x c : ℚ))
    (μ : I → ℝ) (A : ℝ → Submodule ℚ X)
    (top : ∀ t, (∀ v, μ v ≤ t) → A t = ⊤)
    (bot : ∀ t, (∀ v, t < μ v) → A t = ⊥)
    (cuts : ∀ t u, (∀ v, μ v ≤ t → μ v ≤ u) → A t ≤ A u)
    (strict : ∀ t, ((A t).comap L.subtype).map g =
      Submodule.pi {c | t < movingWeight (R := R) c} ⊥) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      let N := model p f m n
      let U := (p.comp N.subtype).ker
      let F := fun t => (((A t).restrictScalars ℤ).comap i).comap N.subtype
      ∃ (b : Module.Basis (Fin (Module.finrank ℤ N)) ℤ N)
        (w : Fin (Module.finrank ℤ N) → ℝ)
        (a : Restriction (FI.of (Fin (Module.finrank ℤ N))) h d R),
        let T : ℝ → Submodule ℤ (Fin (Module.finrank ℤ N) → ℤ) :=
          fun t => Submodule.pi {v | t < w v} ⊥
        (∀ v, w v ∈ Set.range μ) ∧
        (∀ t, (F t).map b.equivFun.toLinearMap = T t) ∧
        a.U = U.map b.equivFun.toLinearMap ∧
        (∀ x : U, ∃ y : a.U, y.val = b.equivFun x.val ∧
          (m : ℤ) • a.read y = f ⟨x.val.val, x.property⟩) ∧
        (∀ t, ((T t).comap a.U.subtype).map a.read =
          Submodule.pi {c | t < movingWeight (R := R) c} ⊥) ∧
        (∀ t, Module.IsTorsionFree ℤ
          (((Fin (Module.finrank ℤ N) → ℤ) ⧸ a.U) ⧸ ((T t).map a.U.mkQ))) := by
  let J := Request h d ⊕ Coeff h d R
  let ν : J → ℝ := movingWeight (R := R)
  let k : (J → ℤ) →ₗ[ℤ] (J → ℚ) :=
    LinearMap.pi fun c => (algebraMap ℤ ℚ).toIntLinearMap.comp (LinearMap.proj c)
  have hk : Function.Injective k := by
    intro x y e
    exact funext fun c => Int.cast_injective (α := ℚ) (congrFun e c)
  let W := fun t => ((A t).restrictScalars ℤ).comap i
  let C : ℝ → Submodule ℤ (J → ℤ) := fun t => Submodule.pi {c | t < ν c} ⊥
  let B : ℝ → Submodule ℚ (J → ℚ) := fun t => Submodule.pi {c | t < ν c} ⊥
  have hW : (Set.range W).Finite :=
    (finite_cuts μ A cuts).image (fun P => (P.restrictScalars ℤ).comap i) |>.subset
      fun _ ⟨t, ht⟩ => ⟨A t, ⟨t, rfl⟩, ht⟩
  have hC (t : ℝ) : C t = rationalCut k (((W t).comap p.ker.subtype).map f) := by
    rw [← strict_of_rational p f i full k L hL g (fun x => funext (agree x)) A B strict t]
    ext x
    change (∀ c, t < ν c → x c = 0) ↔ ∀ c, t < ν c → (x c : ℚ) = 0
    simp
  have topC : ∃ t, C t = ⊤ := by
    obtain ⟨t, ht⟩ := (Set.finite_range ν).bddAbove
    exact ⟨t, top_unique fun _ _ c hc => (not_lt_of_ge (ht (Set.mem_range_self c)) hc).elim⟩
  obtain ⟨pureC, pureD, m, n, hm, hn, left, right⟩ := model_bounds p f j hj k hk W hW C hC
  let D := fun t => rationalCut j ((W t).map p)
  have : IsAddTorsionFree Y := .of_module_rat Y
  have : Module.IsTorsionFree ℤ Q := hj.moduleIsTorsionFree j (map_smul j)
  obtain ⟨-, -, sat, pure_cut, read, onto, scale, exact_cut⟩ :=
    model_spec p hp f W C D pureC pureD topC m n hm hn left right
  refine ⟨m, n, hm, hn, ?_⟩
  intro N U F
  have pureF (t : ℝ) : Module.IsTorsionFree ℤ (N ⧸ F t) :=
    pure_intersection (i.comp N.subtype) (A t)
  have topF (t : ℝ) (ht : ∀ v, μ v ≤ t) : F t = ⊤ := by
    apply top_unique
    intro y _
    change i y.val ∈ A t
    rw [top t ht]
    trivial
  have botF (t : ℝ) (ht : ∀ v, t < μ v) : F t = ⊥ := by
    apply bot_unique
    intro y hy
    change i y.val ∈ A t at hy
    rw [bot t ht, Submodule.mem_bot] at hy
    exact (Submodule.mem_bot ℤ).mpr (Subtype.ext (hi (hy.trans (map_zero i).symm)))
  have cutsF (t u : ℝ) (e : ∀ v, μ v ≤ t → μ v ≤ u) : F t ≤ F u :=
    fun _ hx => cuts t u e hx
  obtain ⟨b, w, range, hw⟩ := exists_integral_flag_basis μ F pureF topF botF cutsF
  let T : ℝ → Submodule ℤ (Fin (Module.finrank ℤ N) → ℤ) :=
    fun t => Submodule.pi {v | t < w v} ⊥
  have adapt (t : ℝ) : (F t).map b.equivFun.toLinearMap = T t := by
    ext y
    rw [Submodule.mem_map_equiv, hw t]
    change (∀ v, t < w v → b.equivFun (b.equivFun.symm y) v = 0) ↔
      (∀ v, t < w v → y v = 0)
    rw [b.equivFun.apply_symm_apply]
  obtain ⟨a, ha, hread, read_cut, quot_cut⟩ := Restriction.in_marking
    (W := FI.of (Fin (Module.finrank ℤ N))) (R := R)
    U read onto F C sat pure_cut exact_cut b.equivFun T adapt
  refine ⟨b, w, a, range, adapt, ha, fun x => ?_, read_cut, quot_cut⟩
  obtain ⟨y, hy, e⟩ := hread x
  exact ⟨y, hy, by rw [e]; exact scale x⟩

end SectionConjecture.LogBound.JointPlan.Centres.ClearedLattice
