import SectionConjecture.LogBound.PeriodFlags.TiltCold
import SectionConjecture.LogBound.SeedEstimates.MarkedJet
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.IntegralFrames

/-!
# The marked restriction of the Tate-shifted jet

The root of the central plan already carries the shifted weights.
A rational frame gives the possible half-integral markers before
choosing an integral basis of the adjusted lattice.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open JointPlan.Centres JointPlan.Centres.ClearedLattice Restriction.Basis
open PeriodFlags Transport RationalRead Matrix

/-- The possible markers are half the negatives of the descending
degrees of any rational frame of the given weight filtration. -/
private theorem half_weight_cuts {I : Type} [Fintype I] [DecidableEq I]
    {W : ModuleFlag ℚ I} (good : W.Good) :
    ∃ wt : I → ℤ,
      let μ := fun i => (wt i : ℝ) / 2
      let A := fun t : ℝ => W (-⌊2 * t⌋)
      (∀ t, (∀ i, μ i ≤ t) → A t = ⊤) ∧
      (∀ t, (∀ i, t < μ i) → A t = ⊥) ∧
      (∀ t u, (∀ i, μ i ≤ t → μ i ≤ u) → A t ≤ A u) := by
  obtain ⟨M, e, frame⟩ := good.exists_framed
  refine ⟨fun i => -e i, ?_⟩
  intro μ A
  have jump (i : I) (t : ℝ) : e i < -⌊2 * t⌋ ↔ t < μ i := by
    change _ ↔ t < ((-e i : ℤ) : ℝ) / 2
    rw [show e i < -⌊2 * t⌋ ↔ ⌊2 * t⌋ < -e i by omega, Int.floor_lt,
      lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm t]
  have mem (t : ℝ) (x : I → ℚ) :
      x ∈ A t ↔ ∀ i, t < μ i → ((M⁻¹).val *ᵥ x) i = 0 := by
    unfold A
    rw [frame, mem_framed_iff]
    simp only [jump]
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    exact top_unique fun x _ => (mem t x).mpr fun i hi => (hi.not_ge (ht i)).elim
  · intro t ht
    refine bot_unique fun x hx => (Submodule.mem_bot ℚ).mpr ?_
    have hz : (M⁻¹).val *ᵥ x = 0 := funext fun i => (mem t x).mp hx i (ht i)
    calc
      x = M.val *ᵥ ((M⁻¹).val *ᵥ x) := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
      _ = 0 := by rw [hz, mulVec_zero]
  · intro t u inc x hx
    exact (mem u x).mpr fun i hu => (mem t x).mp hx i
      (lt_of_not_ge fun ht => hu.not_ge (inc i ht))

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D}
    {H : Hall} {h d R : ℕ} {A B : Panel 2 H (Unit ⊕ Fin h)}
    {y : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (z j v) = H.eval v (y j)}
    {U : Panel 2 H (Request h d)} {V : Panel 2 H (Request h (R - 1))}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)}

set_option maxHeartbeats 400000 in
/-- One integral restriction in a marking of the adjusted lattice, for the
actual final panel of the specialized plan. All choices precede the level.
Multiplying the marked readout by `m` recovers the columns cleared
by the original denominator `c.d`. -/
theorem CentralPlan.marked_tilt (r : Pass D.1 H)
    (p : CentralPlan ok D ((tilt (jetSum (R := R) U V) R).pull r) F s)
    (ha : ∀ v k, (A.fiber v).W k = FlagInterpolation.std (-AbelianPanel.relativeWeight) (-k))
    (hb : CommonBoundary hz B) (hu : PolynomialPower A d U) (hv : PolynomialPower B (R - 1) V)
    (J : FI) (i : (J.α → ℤ) →ₗ[ℤ] (s.root.n.α → ℚ)) (hi : Function.Injective i)
    (full : Submodule.span ℚ (Set.range i) = ⊤) (c : p.read.Cleared i) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      let q := c.equations.rangeRestrict
      let N := ClearedLattice.model q (c.columns.comp q.ker.subtype) m n
      let L := (q.comp N.subtype).ker
      let A := fun t : ℝ =>
        (((s.root.weight (-⌊2 * t⌋)).restrictScalars ℤ).comap i).comap N.subtype
      ∃ (b : Module.Basis (Fin (Module.finrank ℤ N)) ℤ N)
        (w : Fin (Module.finrank ℤ N) → ℝ)
        (a : Restriction (FI.of (Fin (Module.finrank ℤ N))) h d R),
        let T : ℝ → Submodule ℤ (Fin (Module.finrank ℤ N) → ℤ) :=
          fun t => Submodule.pi {v | t < w v} ⊥
        (∀ j, ∃ z : ℤ, w j = (z : ℝ) / 2) ∧
        (∀ t, (A t).map b.equivFun.toLinearMap = T t) ∧
        a.U = L.map b.equivFun.toLinearMap ∧
        (∀ x : L, ∃ y : a.U, y.val = b.equivFun x.val ∧
          (m : ℤ) • a.read y = c.columns x.val.val) ∧
        (∀ t, ((T t).comap a.U.subtype).map a.read =
          Submodule.pi {z | t < movingWeight (R := R) z} ⊥) ∧
        (∀ t, Module.IsTorsionFree ℤ
          (((Fin (Module.finrank ℤ N) → ℤ) ⧸ a.U) ⧸ ((T t).map a.U.mkQ))) := by
  let v : EmbeddingReturn D.1 := ⟨D.1.zero, D.1.zero, RingHom.id _, rfl⟩
  obtain ⟨T, ht, carries⟩ := p.weights
  have target := tilt_jetSum_weight_cut (R := R) r v.y (ha (r.lift v.y)) hb hu hv T (ht v)
  let W := fun t : ℝ => s.root.weight (-⌊2 * t⌋)
  obtain ⟨wt, top, bot, cuts⟩ := half_weight_cuts ((root_weight s.strict).good v)
  let q := c.equations.rangeRestrict
  have ker (x : J.α → ℤ) : x ∈ q.ker ↔ i x ∈ p.read.space := by
    unfold q
    rw [LinearMap.ker_rangeRestrict, c.allowed]
  let k := (includeZ p.read.rows).comp c.equations.range.subtype
  let g := (c.d : ℚ) • p.read.value
  have strict (t : ℝ) : ((W t).comap p.read.space.subtype).map g =
      Submodule.pi {z | t < movingWeight (R := R) z} ⊥ := by
    have hd : (c.d : ℚ) ≠ 0 := by exact_mod_cast c.ne
    unfold W g
    rw [Submodule.map_smul _ _ _ hd, carries.strict]
    exact target t
  have agree (x : q.ker) (z : PeriodFlags.Ix h d R) :
      g ⟨i x, (ker x).mp x.property⟩ z = (c.columns x.val z : ℚ) := by
    have hx : x.val ∈ c.equations.ker := (c.allowed _).mpr ((ker _).mp x.property)
    exact congrFun (c.agrees ⟨x.val, hx⟩) z
  obtain ⟨m, n, hm, hn, b, w, a, hw, rest⟩ := exists_adjusted_restriction (R := R)
    q c.equations.surjective_rangeRestrict (c.columns.comp q.ker.subtype) i hi full k
    ((RationalRead.injective _).comp c.equations.range.subtype_injective) p.read.space ker g agree
    (fun z => (wt z : ℝ) / 2) W top bot cuts strict
  refine ⟨m, n, hm, hn, b, w, a, fun j => ?_, rest⟩
  obtain ⟨z, hz⟩ := hw j
  exact ⟨wt z, hz.symm⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
