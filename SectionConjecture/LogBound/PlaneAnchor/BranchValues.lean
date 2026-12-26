import OAI.NumberTheory.Transcendence.Groups.Affine.Fiber
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Separation of the abscissae of node branches

For the plane projection in C2, step 2 of the nodal curve construction (#2721), group the
points of an incidence by their prescribed first projection. Finite fibres bound the
dimension by the number of free projection values. The jet hypothesis makes the rows for
equal abscissae and for criticality independent, so each incidence is avoided on a nonempty
open. We only require jets at distinct points and handle repeated points separately.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Projection

open OAI.NumberTheory.Transcendence.Groups

variable {ι : Type} [Fintype ι]

/-- The points over the joining line and the preimages of double values
are the node branches. The two points of a double value have the same
abscissa by definition. -/
def branchPoint (Z : Set ((ι → ℂ) × (ι → ℂ))) (a b : ι → ℂ)
    (x : (ι → ℂ) × (ι → ℂ)) : Prop :=
  a ⬝ᵥ x.1 = 0 ∨ ∃ y ∈ Z, x ≠ y ∧ a ⬝ᵥ x.1 = a ⬝ᵥ y.1 ∧ b ⬝ᵥ x.1 = b ⬝ᵥ y.1

namespace BranchValues

variable {n k : ℕ}

/-- An ordered configuration of distinct jet points over prescribed values of the first
projection. An empty index in `p` prescribes the joining line in C2 of #2721. -/
def configs (Z : Set ((ι → ℂ) × (ι → ℂ))) (a : ι → ℂ) (p : Fin n → Option (Fin k)) :
    Set ((Fin k → ℂ) × (Fin n → (ι → ℂ) × (ι → ℂ))) :=
  {t | Function.Injective t.2 ∧ (∀ i, t.2 i ∈ Z) ∧
    ∀ i, a ⬝ᵥ (t.2 i).1 = (p i).elim 0 t.1}

/-- The configuration family for the C2 branch-value test is constructible, with dimension
bounded by the number of free first-projection values. -/
theorem configs_small {Z : Set ((ι → ℂ) × (ι → ℂ))} (hc : ZConstructible Z)
    (a : ι → ℂ) (ha : ∀ s : ℂ, Set.Finite {x ∈ Z | a ⬝ᵥ x.1 = s})
    (p : Fin n → Option (Fin k)) :
    ZConstructible (configs Z a p) ∧ zdim (configs Z a p) ≤ k := by
  let P := (ι → ℂ) × (ι → ℂ)
  let T := (Fin k → ℂ) × (Fin n → P)
  have regularPoint (i : Fin n) : Regular (fun t : T => t.2 i) := regular_snd.apply i
  have constructible_all {α : Type} [Finite α] (Q : T → α → Prop)
      (hQ : ∀ i, ZConstructible {t | Q t i}) : ZConstructible {t | ∀ i, Q t i} := by
    have e : {t : T | ∀ i, Q t i} = ⋂ i, {t : T | Q t i} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [e]
    exact zConstructible_iInter hQ
  have distinct : ZConstructible {t : T | Function.Injective t.2} := by
    let I := {ij : Fin n × Fin n // ij.1 ≠ ij.2}
    have e : {t : T | Function.Injective t.2} =
        {t : T | ∀ ij : I, t.2 ij.val.1 ≠ t.2 ij.val.2} := by
      ext t
      simp only [Set.mem_ofPred_eq]
      constructor
      · exact fun h ij => h.ne ij.property
      · intro h i j he
        by_contra hn
        exact h ⟨(i, j), hn⟩ he
    rw [e]
    exact constructible_all _ fun ij : I =>
      ((regularPoint ij.val.1).zClosed_eq (regularPoint ij.val.2)).compl.zConstructible
  have member : ZConstructible {t : T | ∀ i, t.2 i ∈ Z} :=
    constructible_all _ fun i => hc.preimage (regularPoint i)
  have values : ZConstructible {t : T | ∀ i, a ⬝ᵥ (t.2 i).1 = (p i).elim 0 t.1} := by
    apply constructible_all
    intro i
    apply ZClosed.zConstructible
    apply Regular.zClosed_eq
    · exact regular_const.dotProduct (regularPoint i).fst
    · cases p i with
      | none =>
        exact regular_const
      | some j =>
        exact regular_fst.apply j
  have hconfigs : ZConstructible (configs Z a p) := distinct.inter (member.inter values)
  refine ⟨hconfigs, ?_⟩
  let proj : T → (Fin k → ℂ) := Prod.fst
  have hproj : Regular proj := regular_fst
  have finiteFiber (s : Fin k → ℂ) : (configs Z a p ∩ proj ⁻¹' {s}).Finite := by
    have hf : {x : Fin n → P | ∀ i, x i ∈ {y ∈ Z | a ⬝ᵥ y.1 = (p i).elim 0 s}}.Finite :=
      Set.Finite.pi' fun i => ha ((p i).elim 0 s)
    refine Set.Finite.of_injOn (f := Prod.snd) ?_ ?_ hf
    · intro t ht i
      have hs : t.1 = s := ht.2
      exact ⟨ht.1.2.1 i, (ht.1.2.2 i).trans (congrArg (fun v => (p i).elim 0 v) hs)⟩
    · intro u hu v hv e
      exact Prod.ext ((show u.1 = s from hu.2).trans (show v.1 = s from hv.2).symm) e
  rw [← hproj.zdim_image_of_finite hconfigs (fun s _ => finiteFiber s)]
  exact zdim_le_univ.trans_eq (zdim_univ_pi_complex.trans (Nat.card_fin k))

/-- The differences from the initial abscissa in the C2 branch-value incidence. -/
def differences (t : Fin (n + 1) → (ι → ℂ) × (ι → ℂ)) : Matrix (Fin n) ι ℂ :=
  Matrix.of fun i => (t i.succ).1 - (t 0).1

/-- The derivative at the first point and the differences from its abscissa. -/
def critical (t : Fin (n + 1) → (ι → ℂ) × (ι → ℂ)) : Matrix (Fin (n + 1)) ι ℂ :=
  Matrix.of (Fin.cons (t 0).2 (fun i => (t i.succ).1 - (t 0).1))

omit [Fintype ι] in
/-- Each difference row is regular on the full parameter space. -/
theorem differences_regular (i : Fin n) (j : ι) :
    Regular fun t : (Fin k → ℂ) × (Fin (n + 1) → (ι → ℂ) × (ι → ℂ)) =>
      differences t.2 i j := by
  have coord (l : Fin (n + 1)) :
      Regular fun t : (Fin k → ℂ) × (Fin (n + 1) → (ι → ℂ) × (ι → ℂ)) =>
        (t.2 l).1 j :=
    ((regular_snd.apply l).fst.apply j)
  exact (coord i.succ).sub (coord 0)

omit [Fintype ι] in
/-- The derivative row and all difference rows are regular on the full parameter space. -/
theorem critical_regular (i : Fin (n + 1)) (j : ι) :
    Regular fun t : (Fin k → ℂ) × (Fin (n + 1) → (ι → ℂ) × (ι → ℂ)) =>
      critical t.2 i j := by
  cases i using Fin.cases with
  | zero =>
    change Regular fun t : (Fin k → ℂ) × (Fin (n + 1) → (ι → ℂ) × (ι → ℂ)) =>
      (t.2 0).2 j
    exact (regular_snd.apply 0).snd.apply j
  | succ i =>
    change Regular fun t : (Fin k → ℂ) × (Fin (n + 1) → (ι → ℂ) × (ι → ℂ)) =>
      differences t.2 i j
    exact differences_regular i j

/-- Independent value and derivative tests prescribe arbitrary abscissa differences. -/
theorem differences_surj {t : Fin (n + 1) → (ι → ℂ) × (ι → ℂ)}
    (hj : ∀ r s : Fin (n + 1) → ℂ, ∃ c : ι → ℂ, ∀ i,
      c ⬝ᵥ (t i).1 = r i ∧ c ⬝ᵥ (t i).2 = s i) :
    Function.Surjective (differences t).mulVec := by
  intro r
  obtain ⟨c, hc⟩ := hj (Fin.cons 0 r) 0
  refine ⟨c, funext fun i => ?_⟩
  rw [Matrix.mulVec_apply, dotProduct_comm]
  change c ⬝ᵥ ((t i.succ).1 - (t 0).1) = r i
  rw [dotProduct_sub, (hc i.succ).1, (hc 0).1, Fin.cons_succ, Fin.cons_zero, sub_zero]

/-- The derivative at the first point can be prescribed along with the differences. -/
theorem critical_surj {t : Fin (n + 1) → (ι → ℂ) × (ι → ℂ)}
    (hj : ∀ r s : Fin (n + 1) → ℂ, ∃ c : ι → ℂ, ∀ i,
      c ⬝ᵥ (t i).1 = r i ∧ c ⬝ᵥ (t i).2 = s i) :
    Function.Surjective (critical t).mulVec := by
  intro r
  obtain ⟨c, hc⟩ := hj (Fin.cons 0 (fun i => r i.succ)) (fun _ => r 0)
  refine ⟨c, funext fun i => ?_⟩
  rw [Matrix.mulVec_apply, dotProduct_comm]
  cases i using Fin.cases with
  | zero =>
    change c ⬝ᵥ (t 0).2 = r 0
    exact (hc 0).2
  | succ i =>
    change c ⬝ᵥ ((t i.succ).1 - (t 0).1) = r i.succ
    rw [dotProduct_sub, (hc i.succ).1, (hc 0).1, Fin.cons_succ, Fin.cons_zero, sub_zero]

/-- A common abscissa makes every difference row vanish. -/
theorem differences_zero {t : Fin (n + 1) → (ι → ℂ) × (ι → ℂ)} {b : ι → ℂ}
    (hb : ∀ i, b ⬝ᵥ (t i).1 = b ⬝ᵥ (t 0).1) :
    (differences t).mulVec b = 0 := by
  funext i
  rw [Matrix.mulVec_apply, dotProduct_comm]
  change b ⬝ᵥ ((t i.succ).1 - (t 0).1) = 0
  rw [dotProduct_sub, hb i.succ, sub_self]

/-- A common abscissa and criticality at the first point make all rows vanish. -/
theorem critical_zero {t : Fin (n + 1) → (ι → ℂ) × (ι → ℂ)} {b : ι → ℂ}
    (hb : ∀ i, b ⬝ᵥ (t i).1 = b ⬝ᵥ (t 0).1) (hd : b ⬝ᵥ (t 0).2 = 0) :
    (critical t).mulVec b = 0 := by
  funext i
  rw [Matrix.mulVec_apply, dotProduct_comm]
  cases i using Fin.cases with
  | zero => exact hd
  | succ i =>
    change b ⬝ᵥ ((t i.succ).1 - (t 0).1) = 0
    rw [dotProduct_sub, hb i.succ, sub_self]

/-- The six incidence exclusions give the two branch-value conditions of C2, step 2.
A collision with a shared point already gives equality of the first coordinates. -/
theorem branch_cases {Z : Set ((ι → ℂ) × (ι → ℂ))} (a b : ι → ℂ)
    (h1 : ∀ x ∈ Z, a ⬝ᵥ x.1 = 0 → b ⬝ᵥ x.2 ≠ 0)
    (h2 : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → a ⬝ᵥ y.1 = 0 → b ⬝ᵥ y.1 = b ⬝ᵥ x.1 →
      b ⬝ᵥ x.2 ≠ 0)
    (h3 : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → a ⬝ᵥ y.1 = a ⬝ᵥ x.1 →
      b ⬝ᵥ y.1 = b ⬝ᵥ x.1 → b ⬝ᵥ x.2 ≠ 0)
    (h4 : ∀ x ∈ Z, ∀ y ∈ Z, ∀ z ∈ Z, x ≠ y → x ≠ z → y ≠ z →
      a ⬝ᵥ z.1 = a ⬝ᵥ y.1 → b ⬝ᵥ y.1 = b ⬝ᵥ x.1 → b ⬝ᵥ z.1 = b ⬝ᵥ x.1 →
      b ⬝ᵥ x.2 ≠ 0)
    (h5 : ∀ x ∈ Z, ∀ y ∈ Z, ∀ z ∈ Z, ∀ w ∈ Z,
      x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      a ⬝ᵥ y.1 = a ⬝ᵥ x.1 → a ⬝ᵥ w.1 = a ⬝ᵥ z.1 →
      b ⬝ᵥ y.1 = b ⬝ᵥ x.1 → b ⬝ᵥ z.1 = b ⬝ᵥ x.1 → b ⬝ᵥ w.1 ≠ b ⬝ᵥ x.1)
    (h6 : ∀ x ∈ Z, ∀ y ∈ Z, ∀ z ∈ Z, x ≠ y → x ≠ z → y ≠ z →
      a ⬝ᵥ x.1 = 0 → a ⬝ᵥ z.1 = a ⬝ᵥ y.1 → b ⬝ᵥ y.1 = b ⬝ᵥ x.1 →
      b ⬝ᵥ z.1 ≠ b ⬝ᵥ x.1) :
    (∀ x ∈ Z, branchPoint Z a b x → ∀ y ∈ Z,
      b ⬝ᵥ x.1 = b ⬝ᵥ y.1 → b ⬝ᵥ y.2 ≠ 0) ∧
    (∀ x ∈ Z, branchPoint Z a b x → ∀ y ∈ Z, branchPoint Z a b y →
      b ⬝ᵥ x.1 = b ⬝ᵥ y.1 → a ⬝ᵥ x.1 = a ⬝ᵥ y.1) := by
  classical
  constructor
  · intro x hx hbx y hy hxy
    rcases hbx with hx0 | ⟨z, hz, hxz, haz, hbz⟩
    · by_cases hyx : y = x
      · subst y
        exact h1 x hx hx0
      · exact h2 y hy x hx hyx hx0 hxy
    · by_cases hyx : y = x
      · subst y
        exact h3 x hx z hz hxz haz.symm hbz.symm
      · by_cases hyz : y = z
        · subst y
          exact h3 z hz x hx hxz.symm haz hbz
        · exact h4 y hy x hx z hz hyx hyz hxz haz.symm hxy (hbz.symm.trans hxy)
  · intro x hx hbx y hy hby hxy
    by_contra hA
    have separated {s t : (ι → ℂ) × (ι → ℂ)} (hs : a ⬝ᵥ s.1 = a ⬝ᵥ x.1)
        (ht : a ⬝ᵥ t.1 = a ⬝ᵥ y.1) : s ≠ t := by
      intro h
      subst t
      exact hA (hs.symm.trans ht)
    have hne : x ≠ y := separated rfl rfl
    rcases hbx with hx0 | ⟨z, hz, hxz, haz, hbz⟩
    · rcases hby with hy0 | ⟨w, hw, hyw, haw, hbw⟩
      · exact hA (hx0.trans hy0.symm)
      · exact h6 x hx y hy w hw hne (separated rfl haw.symm) hyw hx0 haw.symm
          hxy.symm (hbw.symm.trans hxy.symm)
    · rcases hby with hy0 | ⟨w, hw, hyw, haw, hbw⟩
      · exact h6 y hy x hx z hz hne.symm (separated haz.symm rfl).symm hxz hy0 haz.symm
          hxy (hbz.symm.trans hxy)
      · exact h5 x hx z hz y hy w hw hxz hne (separated rfl haw.symm)
          (separated haz.symm rfl) (separated haz.symm haw.symm) hyw haz.symm haw.symm
          hbz.symm hxy.symm (hbw.symm.trans hxy.symm)

private def Generally (P : (ι → ℂ) → Prop) : Prop :=
  ∃ U : Set (ι → ℂ), ZOpen U ∧ U.Nonempty ∧ ∀ b ∈ U, P b

omit [Fintype ι] in
private lemma Generally.and {P Q : (ι → ℂ) → Prop} (hp : Generally P) (hq : Generally Q) :
    Generally (fun b => P b ∧ Q b) := by
  obtain ⟨U, hu, hu', hp⟩ := hp
  obtain ⟨V, hv, hv', hq⟩ := hq
  refine ⟨U ∩ V, hu.inter hv, ?_, fun b hb => ⟨hp b hb.1, hq b hb.2⟩⟩
  simpa only [Set.univ_inter] using zIrreducible_univ_pi_complex.nonempty_inter hu hv
    (by simpa only [Set.univ_inter] using hu') (by simpa only [Set.univ_inter] using hv')

omit [Fintype ι] in
private lemma Generally.mono {P Q : (ι → ℂ) → Prop} (hp : Generally P)
    (h : ∀ b, P b → Q b) : Generally Q := by
  obtain ⟨U, hu, hu', hp⟩ := hp
  exact ⟨U, hu, hu', fun b hb => h b (hp b hb)⟩

private lemma injective_vecCons {α : Type} {n : ℕ} (x : α) (v : Fin n → α) :
    Function.Injective (Matrix.vecCons x v) ↔
      (∀ i, x ≠ v i) ∧ Function.Injective v := by
  rw [Matrix.vecCons, Fin.cons_injective_iff]
  simp [Set.mem_range, eq_comm]

private lemma injective_vecEmpty {α : Type} : Function.Injective (![] : Fin 0 → α) :=
  fun i => Fin.elim0 i

/-- Points with the same label have equal first projection, with `none` denoting zero.
The additional row, when requested, tests criticality at the first displayed point. -/
private def passes {n k : ℕ} (Z : Set ((ι → ℂ) × (ι → ℂ))) (a : ι → ℂ)
    (p : Fin (n + 1) → Option (Fin k)) (testDerivative : Bool) (b : ι → ℂ) : Prop :=
  ∀ (t : Fin k → ℂ) (x : Fin (n + 1) → (ι → ℂ) × (ι → ℂ)), Function.Injective x →
    (∀ i, x i ∈ Z) → (∀ i, a ⬝ᵥ (x i).1 = (p i).elim 0 t) →
    (∀ i, b ⬝ᵥ (x i).1 = b ⬝ᵥ (x 0).1) →
    if testDerivative then b ⬝ᵥ (x 0).2 ≠ 0 else False

end BranchValues

open BranchValues

/-- For general b, distinct nodes have distinct abscissae and no critical
value of b is a node abscissa. -/
theorem branch_values
    (avoid : ∀ {κ : Type} [Fintype κ] {T : Type} [Preaffine T] [Affine T]
      {Z : Set T} (hz : ZConstructible Z) {m : ℕ} (hd : zdim Z < m)
      (M : T → Matrix (Fin m) κ ℂ) (hm : ∀ i j, Regular fun t => M t i j)
      (hs : ∀ t ∈ Z, Function.Surjective (M t).mulVec),
      ∃ U : Set (κ → ℂ), ZOpen U ∧ U.Nonempty ∧
        ∀ u ∈ U, ∀ t ∈ Z, (M t).mulVec u ≠ 0)
    {Z : Set ((ι → ℂ) × (ι → ℂ))} (hc : ZConstructible Z)
    (a : ι → ℂ) (ha : ∀ t : ℂ, Set.Finite {x ∈ Z | a ⬝ᵥ x.1 = t})
    (jets : ∀ m : ℕ, m ≤ 4 → ∀ x : Fin m → (ι → ℂ) × (ι → ℂ),
      (∀ i, x i ∈ Z) → Function.Injective x →
      ∀ r s : Fin m → ℂ, ∃ c : ι → ℂ,
        ∀ i, c ⬝ᵥ (x i).1 = r i ∧ c ⬝ᵥ (x i).2 = s i) :
    ∃ U : Set (ι → ℂ), ZOpen U ∧ U.Nonempty ∧ ∀ b ∈ U,
      (∀ x ∈ Z, branchPoint Z a b x → ∀ y ∈ Z,
        b ⬝ᵥ x.1 = b ⬝ᵥ y.1 → b ⬝ᵥ y.2 ≠ 0) ∧
      (∀ x ∈ Z, branchPoint Z a b x → ∀ y ∈ Z, branchPoint Z a b y →
        b ⬝ᵥ x.1 = b ⬝ᵥ y.1 → a ⬝ᵥ x.1 = a ⬝ᵥ y.1) := by
  have crit (n k : ℕ) (hn : n + 1 ≤ 4) (hk : k < n + 1)
      (p : Fin (n + 1) → Option (Fin k)) : Generally (passes Z a p true) := by
    obtain ⟨hs, hd⟩ := configs_small hc a ha p
    obtain ⟨U, hu, hu', h⟩ := avoid hs (lt_of_le_of_lt hd hk)
      (fun t => critical t.2) critical_regular
      (fun t ht => critical_surj (t := t.2) (jets _ hn t.2 ht.2.1 ht.1))
    refine ⟨U, hu, hu', fun b hb t x hi hz hA hB => ?_⟩
    exact fun hd => h b hb (t, x) ⟨hi, hz, hA⟩ (critical_zero hB hd)
  have diff (n k : ℕ) (hn : n + 1 ≤ 4) (hk : k < n)
      (p : Fin (n + 1) → Option (Fin k)) : Generally (passes Z a p false) := by
    obtain ⟨hs, hd⟩ := configs_small hc a ha p
    obtain ⟨U, hu, hu', h⟩ := avoid hs (lt_of_le_of_lt hd hk)
      (fun t => differences t.2) differences_regular
      (fun t ht => differences_surj (t := t.2) (jets _ hn t.2 ht.2.1 ht.1))
    refine ⟨U, hu, hu', fun b hb t x hi hz hA hB => ?_⟩
    exact h b hb (t, x) ⟨hi, hz, hA⟩ (differences_zero hB)
  -- The first four tests include a derivative row. The last two only compare values.
  have h1 := crit 0 0 (by decide) (by decide) ![none]
  have h2 := crit 1 1 (by decide) (by decide) ![some 0, none]
  have h3 := crit 1 1 (by decide) (by decide) ![some 0, some 0]
  have h4 := crit 2 2 (by decide) (by decide) ![some 0, some 1, some 1]
  have h5 := diff 3 2 (by decide) (by decide) ![some 0, some 0, some 1, some 1]
  have h6 := diff 2 1 (by decide) (by decide) ![none, some 0, some 0]
  apply Generally.mono (h1.and (h2.and (h3.and (h4.and (h5.and h6)))))
  rintro b ⟨l, lz, pair, pairz, two, lp⟩
  apply branch_cases a b
  · intro x hx hx0
    exact l ![] ![x] (by simp [injective_vecCons, injective_vecEmpty])
      (by simp [hx]) (by simp [hx0]) (by simp)
  · intro x hx y hy hxy hy0 hby
    exact lz ![a ⬝ᵥ x.1] ![x, y]
      (by simp [injective_vecCons, injective_vecEmpty, hxy])
      (by simp [Fin.forall_fin_succ, hx, hy]) (by simp [Fin.forall_fin_succ, hy0])
      (by simp [Fin.forall_fin_succ, hby])
  · intro x hx y hy hxy hay hby
    exact pair ![a ⬝ᵥ x.1] ![x, y]
      (by simp [injective_vecCons, injective_vecEmpty, hxy])
      (by simp [Fin.forall_fin_succ, hx, hy]) (by simp [Fin.forall_fin_succ, hay])
      (by simp [Fin.forall_fin_succ, hby])
  · intro x hx y hy z hz hxy hxz hyz haz hby hbz
    exact pairz ![a ⬝ᵥ x.1, a ⬝ᵥ y.1] ![x, y, z]
      (by simp [injective_vecCons, injective_vecEmpty, Fin.forall_fin_succ, hxy, hxz, hyz])
      (by simp [Fin.forall_fin_succ, hx, hy, hz]) (by simp [Fin.forall_fin_succ, haz])
      (by simp [Fin.forall_fin_succ, hby, hbz])
  · intro x hx y hy z hz w hw hxy hxz hxw hyz hyw hzw hay haw hby hbz hbw
    exact two ![a ⬝ᵥ x.1, a ⬝ᵥ z.1] ![x, y, z, w]
      (by simp [injective_vecCons, injective_vecEmpty, Fin.forall_fin_succ,
        hxy, hxz, hxw, hyz, hyw, hzw])
      (by simp [Fin.forall_fin_succ, hx, hy, hz, hw]) (by simp [Fin.forall_fin_succ, hay, haw])
      (by simp [Fin.forall_fin_succ, hby, hbz, hbw])
  · intro x hx y hy z hz hxy hxz hyz hx0 haz hby hbz
    exact lp ![a ⬝ᵥ y.1] ![x, y, z]
      (by simp [injective_vecCons, injective_vecEmpty, Fin.forall_fin_succ, hxy, hxz, hyz])
      (by simp [Fin.forall_fin_succ, hx, hy, hz]) (by simp [Fin.forall_fin_succ, hx0, haz])
      (by simp [Fin.forall_fin_succ, hby, hbz])

end SectionConjecture.LogBound.PlaneAnchor.Projection
