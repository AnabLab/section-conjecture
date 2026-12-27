import SectionConjecture.LogBound.JointPlan.Centres.AdjustedRestriction
import SectionConjecture.LogBound.PeriodFlags.JetWeights
import SectionConjecture.LogBound.SeedEstimates.ClearRead
import SectionConjecture.LogBound.SeedEstimates.TensorArrows

/-!
# Marking the integral restriction of the central jet plan

Trmark 7–31, trperiod 1167–1175 and 1237–1253. Start with the panel on
the original desk and follow its pullback to the desk of specialization.
Use the given lattice in the ordered sum and the same clearing of the
equations and both sets of output columns. The complement is the image
of the equation matrix. No surjectivity onto the full space of rows is
needed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open JointPlan.Centres JointPlan.Centres.ClearedLattice Restriction.Basis
open PeriodFlags Transport RationalRead

/-- Turn an exhaustive, separated descending weight flag into the finite
list of possible markers for the integral basis. This uses the same
index as the untwisted jet sum. No choice of an adapted basis is needed
to obtain the list. -/
private theorem exists_ambient_markers {J : Type} (R : ℕ)
    (W : MarkedSystems.FormalFlags.ModuleFlag ℚ J) (good : W.Good) :
    ∃ s : Finset ℤ,
      let μ : s → ℝ := fun z => R + (z.val : ℝ) / 2
      let A : ℝ → Submodule ℚ (J → ℚ) := fun t => W (-⌊2 * (t - R)⌋)
      (∀ t, (∀ v, μ v ≤ t) → A t = ⊤) ∧
      (∀ t, (∀ v, t < μ v) → A t = ⊥) ∧
      (∀ t u, (∀ v, μ v ≤ t → μ v ≤ u) → A t ≤ A u) := by
  obtain ⟨a, ha⟩ := good.top
  obtain ⟨b, hb⟩ := good.bot
  let s := Finset.Icc (min (-a) (-b)) (max (-a) (-b))
  have ma : -a ∈ s := Finset.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩
  have mb : -b ∈ s := Finset.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩
  let n (t : ℝ) := ⌊2 * (t - R)⌋
  have le (z : ℤ) (t : ℝ) : R + (z : ℝ) / 2 ≤ t ↔ z ≤ n t := by
    change _ ↔ z ≤ ⌊2 * (t - R)⌋
    rw [Int.le_floor]
    constructor <;> intro e <;> linarith
  refine ⟨s, ?_⟩
  intro μ A
  have upper (t : ℝ) (ht : -a ≤ n t) : A t = ⊤ := by
    apply top_unique
    rw [← ha]
    exact good.anti (show -n t ≤ a by omega)
  have lower (t : ℝ) (ht : n t < -b) : A t = ⊥ := by
    apply bot_unique
    rw [← hb]
    exact good.anti (show b ≤ -n t by omega)
  refine ⟨fun t ht => upper t ((le (-a) t).mp (ht ⟨-a, ma⟩)), fun t ht => ?_, fun t u e => ?_⟩
  · exact lower t (lt_of_not_ge fun h => (not_le.mpr (ht ⟨-b, mb⟩)) ((le (-b) t).mpr h))
  · by_cases ht : n t < -b
    · rw [lower t ht]
      exact bot_le
    by_cases ha' : -a ≤ n t
    · have hu := (le (-a) u).mp (e ⟨-a, ma⟩ ((le (-a) t).mpr ha'))
      rw [upper u hu]
      exact le_top
    have hm : n t ∈ s := Finset.mem_Icc.mpr
      ⟨(min_le_right _ _).trans (not_lt.mp ht), (not_le.mp ha').le.trans (le_max_left _ _)⟩
    have htu := (le (n t) u).mp (e ⟨n t, hm⟩ ((le (n t) t).mpr le_rfl))
    exact good.anti (neg_le_neg htu)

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
theorem CentralPlan.marked_jet (r : Pass D.1 H)
    (p : CentralPlan ok D ((jetSum (R := R) U V).pull r) F s)
    (ha : ∀ v k, (A.fiber v).W k = FlagInterpolation.std (-AbelianPanel.relativeWeight) (-k))
    (hb : CommonBoundary hz B) (hu : PolynomialPower A d U) (hv : PolynomialPower B (R - 1) V)
    (J : FI) (i : (J.α → ℤ) →ₗ[ℤ] (s.root.n.α → ℚ)) (hi : Function.Injective i)
    (full : Submodule.span ℚ (Set.range i) = ⊤) (c : p.read.Cleared i) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      let q := c.equations.rangeRestrict
      let N := ClearedLattice.model q (c.columns.comp q.ker.subtype) m n
      let L := (q.comp N.subtype).ker
      let A := fun t : ℝ =>
        (((s.root.weight (-⌊2 * (t - R)⌋)).restrictScalars ℤ).comap i).comap N.subtype
      ∃ (b : Module.Basis (Fin (Module.finrank ℤ N)) ℤ N)
        (w : Fin (Module.finrank ℤ N) → ℝ)
        (a : Restriction (FI.of (Fin (Module.finrank ℤ N))) h d R),
        let T : ℝ → Submodule ℤ (Fin (Module.finrank ℤ N) → ℤ) :=
          fun t => Submodule.pi {v | t < w v} ⊥
        (∀ j, ∃ z : ℤ, w j = R + (z : ℝ) / 2) ∧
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
  have target := jetSum_weight_cut (R := R) (r.lift v.y) (ha (r.lift v.y))
    hb hu hv T (ht v)
  let j (t : ℝ) := -⌊2 * (t - R)⌋
  let W := fun t => s.root.weight (j t)
  obtain ⟨S, top, bot, cuts⟩ :=
    exists_ambient_markers R _ ((root_weight s.strict).good v)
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
    (fun z : S => R + (z.val : ℝ) / 2) W top bot cuts strict
  refine ⟨m, n, hm, hn, b, w, a, fun j => ?_, rest⟩
  obtain ⟨z, hz⟩ := hw j
  exact ⟨z.val, hz.symm⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
