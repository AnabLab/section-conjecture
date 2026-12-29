import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homotopy.Product

/-!
# Separating two finite sets in the plane

A generic shear gives distinct first coordinates. Polynomial
interpolation in those coordinates can then assign arbitrary heights
to all the points. Use this to separate the two sets of punctures of
a Legendre block in the coordinate inverse to the cusp parameter.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock.Plane

noncomputable section

/-- A real linear coordinate separating a finite set. -/
theorem separate {S : Set ℂ} (hs : S.Finite) :
    ∃ c : ℝ, Set.InjOn (fun z : ℂ => z.re + c * z.im) S := by
  let slope : ℂ × ℂ → ℝ := fun p => (p.2.re - p.1.re) / (p.1.im - p.2.im)
  obtain ⟨c, hc⟩ := ((hs.prod hs).image slope).exists_notMem
  refine ⟨c, fun x hx y hy e => ?_⟩
  change x.re + c * x.im = y.re + c * y.im at e
  by_cases h : x.im = y.im
  · rw [h] at e
    exact Complex.ext (add_right_cancel e) h
  exact False.elim (hc ⟨(x,y), ⟨hx,hy⟩, (div_eq_iff (sub_ne_zero.mpr h)).mpr (by linarith)⟩)

/-- Prescribe the heights after a change of coordinates on the whole plane. -/
theorem prescribe {S : Set ℂ} (hs : S.Finite) (height : ℂ → ℝ) :
    ∃ e : ℂ ≃ₜ ℝ × ℝ, ∀ z ∈ S, (e z).2 = height z := by
  classical
  obtain ⟨c, h⟩ := separate hs
  let x : ℂ → ℝ := fun z => z.re + c * z.im
  let P := Lagrange.interpolate hs.toFinset x (fun z => height z - z.im)
  let f : ℝ → ℝ := fun t => P.eval t
  have cf : Continuous f := P.continuous
  let e : ℂ ≃ₜ ℝ × ℝ := {
    toFun := fun z => (x z, z.im + f (x z))
    invFun := fun p => (p.1 - c * (p.2 - f p.1) : ℝ) + (p.2 - f p.1 : ℝ) * Complex.I
    left_inv := by
      intro z
      apply Complex.ext <;> simp [x]
    right_inv := by
      rintro ⟨u,v⟩
      simp [x]
    continuous_toFun := by unfold x; fun_prop
    continuous_invFun := by fun_prop }
  refine ⟨e, fun z hz => ?_⟩
  change z.im + P.eval (x z) = height z
  have inj : Set.InjOn x (↑hs.toFinset : Set ℂ) := by simpa using h
  rw [show P.eval (x z) = height z - z.im from
    Lagrange.eval_interpolate_at_node _ inj (hs.mem_toFinset.mpr hz)]
  ring

open scoped unitInterval

/-- Push heights above 1 down to 1, fixing the whole lower half plane. -/
def lower (t : I) (v : ℝ × ℝ) : ℝ × ℝ :=
  (v.1, v.2 - (t : ℝ) * max (v.2 - 1) 0)

@[fun_prop] theorem lower_cont : Continuous (Function.uncurry lower) := by
  unfold Function.uncurry lower
  fun_prop

theorem lower_fixed (t : I) {v : ℝ × ℝ} (h : v.2 ≤ 1) : lower t v = v := by
  simp [lower, max_eq_right (sub_nonpos.mpr h)]

theorem lower_one (v : ℝ × ℝ) : (lower 1 v).2 ≤ 1 := by
  simp only [lower, show ((1 : I) : ℝ) = 1 from rfl, one_mul]
  linarith [le_max_left (v.2 - 1) 0]

theorem lower_ne {v p : ℝ × ℝ} (t : I) (h : p.2 = 0) (ne : v ≠ p) :
    lower t v ≠ p := by
  rcases le_or_gt v.2 1 with le|gt
  · rwa [lower_fixed t le]
  intro eq
  have a := congrArg Prod.snd eq
  change v.2 - (t : ℝ) * max (v.2 - 1) 0 = p.2 at a
  rw [max_eq_left (by linarith)] at a
  nlinarith [t.property.2]

/-- Forget some of the punctures of an affine plane. -/
def forget {A S : Set ℂ} (h : A ⊆ S) : C(↥Sᶜ, ↥Aᶜ) where
  toFun x := ⟨x, fun m => x.property (h m)⟩
  continuous_toFun := by fun_prop

variable {A B S : Set ℂ}

/-- A based loop avoiding A can be deformed away from B so that
after forgetting A it is null. The homotopy relative to A fixes
the common base point. -/
private theorem one (ha : A.Finite) (hb : B.Finite) (disj : Disjoint A B)
    (a : A ⊆ S) (b : B ⊆ S) (cover : S ⊆ A ∪ B)
    (x : ↥Sᶜ) (p : Path (forget a x) (forget a x)) :
    ∃ q : Path x x, (q.map (forget a).continuous).Homotopic p ∧
      (q.map (forget b).continuous).Homotopic (.refl _) := by
  classical
  obtain ⟨e, he⟩ := prescribe ((ha.union hb).insert x.val)
    (fun z => if z ∈ B then 2 else 0)
  have atx : (e x).2 = 0 := by
    rw [he x (Set.mem_insert ..), ite_eq_right (show x.val ∉ B from (forget b x).property)]
  have atA (z) (hz : z ∈ A) : (e z).2 = 0 := by
    rw [he z (.inr (.inl hz)), ite_eq_right (Set.disjoint_left.mp disj hz)]
  have avoidB (v : ℝ × ℝ) (hv : v.2 ≤ 1) : e.symm v ∉ B := by
    intro h
    have t := he (e.symm v) (.inr (.inr h))
    rw [e.apply_symm_apply, ite_eq_left h] at t
    linarith
  let Y (s : I) := e (p s).val
  have cy : Continuous Y := by unfold Y; fun_prop
  have base (s : I) (hs : s = 0 ∨ s = 1) : Y s = e x := by
    rcases hs with rfl|rfl
    · rw [show Y 0 = e (p 0).val from rfl, p.source]; rfl
    · rw [show Y 1 = e (p 1).val from rfl, p.target]; rfl
  have avoidA (t s : I) : e.symm (lower t (Y s)) ∉ A := by
    intro h
    have ne : Y s ≠ e (e.symm (lower t (Y s))) := fun eq =>
      (p s).property (show (p s).val ∈ A from (e.injective eq).symm ▸ h)
    exact lower_ne t (atA _ h) ne (e.apply_symm_apply _).symm
  let q : Path x x := {
    toFun := fun s => ⟨e.symm (lower 1 (Y s)), fun h =>
      (cover h).elim (avoidA 1 s) (avoidB _ (lower_one _))⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact e.symm.continuous.comp (lower_cont.comp (continuous_const.prodMk cy))
    source' := Subtype.ext (by
      change e.symm (lower 1 (Y 0)) = x.val
      rw [base _ (.inl rfl), lower_fixed _ (atx.le.trans zero_le_one), e.symm_apply_apply])
    target' := Subtype.ext (by
      change e.symm (lower 1 (Y 1)) = x.val
      rw [base _ (.inr rfl), lower_fixed _ (atx.le.trans zero_le_one), e.symm_apply_apply]) }
  refine ⟨q, Path.Homotopic.symm ⟨?_⟩, ⟨?_⟩⟩
  · exact {
      toFun := fun z => ⟨e.symm (lower z.1 (Y z.2)), avoidA z.1 z.2⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact e.symm.continuous.comp (lower_cont.comp
          (continuous_fst.prodMk (cy.comp continuous_snd)))
      map_zero_left := fun s => Subtype.ext (by simp [lower, Y])
      map_one_left := fun _ => rfl
      prop' := fun t s hs => Subtype.ext (by
        change e.symm (lower t (Y s)) = (p s).val
        rw [lower_fixed _ (by rw [base s hs, atx]; norm_num)]
        exact e.symm_apply_apply _) }
  · let z (t s : I) := (1 - (t : ℝ)) • lower 1 (Y s) + (t : ℝ) • e x
    have low (t s) : (z t s).2 ≤ 1 := by
      change (1 - (t : ℝ)) * (lower 1 (Y s)).2 + (t : ℝ) * (e x).2 ≤ 1
      rw [atx]
      nlinarith [lower_one (Y s), t.property.1, t.property.2]
    exact {
      toFun := fun w => ⟨e.symm (z w.1 w.2), avoidB _ (low ..)⟩
      continuous_toFun := by
        have m : Continuous (fun s => lower 1 (Y s)) :=
          lower_cont.comp (continuous_const.prodMk cy)
        unfold z
        fun_prop
      map_zero_left := fun s => Subtype.ext (by
        change e.symm (z 0 s) = e.symm (lower 1 (Y s))
        simp [z])
      map_one_left := fun s => Subtype.ext (by
        change e.symm (z 1 s) = x.val
        simp [z])
      prop' := fun t s hs => Subtype.ext (by
        change e.symm (z t s) = e.symm (lower 1 (Y s))
        unfold z
        rw [base s hs, lower_fixed _ (by rw [atx]; norm_num), ← add_smul, sub_add_cancel,
          one_smul]) }

/-- Extra punctures, for example those of the other blocks on this
same line, may be placed in the region of the second set. -/
theorem apart (hs : S.Finite) (disj : Disjoint A B)
    (a : A ⊆ S) (b : B ⊆ S)
    (x : ↥Sᶜ) (p : Path (forget a x) (forget a x)) :
    ∃ q : Path x x, (q.map (forget a).continuous).Homotopic p ∧
      (q.map (forget b).continuous).Homotopic (.refl _) := by
  have incl : B ⊆ S \ A := fun _ hz => ⟨b hz, fun h => Set.disjoint_left.mp disj h hz⟩
  have cover : S ⊆ A ∪ (S \ A) := by grind
  obtain ⟨q, u, v⟩ := one (hs.subset a) (hs.sdiff (t := A)) (by grind) a Set.sdiff_subset cover x p
  exact ⟨q, u, v.map (forget incl)⟩

/-- Lift both loop classes to a single based loop. The elements
introduced in one projection are null in the other. -/
theorem joint (hs : S.Finite) (disj : Disjoint A B)
    (a : A ⊆ S) (b : B ⊆ S)
    (x : ↥Sᶜ) (p : Path (forget a x) (forget a x)) (r : Path (forget b x) (forget b x)) :
    ∃ q : Path x x, (q.map (forget a).continuous).Homotopic p ∧
      (q.map (forget b).continuous).Homotopic r := by
  obtain ⟨u, ua, ub⟩ := apart hs disj a b x p
  obtain ⟨v, vb, va⟩ := apart hs disj.symm b a x r
  refine ⟨u.trans v, ?_, ?_⟩
  · rw [Path.map_trans]
    exact (ua.hcomp va).trans ⟨.transRefl p⟩
  · rw [Path.map_trans]
    exact (ub.hcomp vb).trans ⟨.reflTrans r⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The same lifting result in prescribed coordinates on each of the
two complements. The input is one loop in the product. -/
theorem in_charts (hs : S.Finite) (disj : Disjoint A B)
    (a : A ⊆ S) (b : B ⊆ S)
    (e : ↥Aᶜ ≃ₜ X) (d : ↥Bᶜ ≃ₜ Y) (f : C(↥Sᶜ, X × Y))
    (coord : ∀ z, f z = (e (forget a z), d (forget b z))) (x : ↥Sᶜ)
    (p : Path (f x) (f x)) :
    ∃ q : Path x x, (q.map f.continuous).Homotopic p := by
  let g : C(↥Sᶜ, X × Y) :=
    ((⟨e, e.continuous⟩ : C(↥Aᶜ, X)).comp (forget a)).prodMk
      ((⟨d, d.continuous⟩ : C(↥Bᶜ, Y)).comp (forget b))
  have eq : f = g := ContinuousMap.ext coord
  subst f
  let u : Path (forget a x) (forget a x) :=
    (p.map (e.symm.continuous.comp continuous_fst)).cast
      (e.symm_apply_apply _).symm (e.symm_apply_apply _).symm
  let v : Path (forget b x) (forget b x) :=
    (p.map (d.symm.continuous.comp continuous_snd)).cast
      (d.symm_apply_apply _).symm (d.symm_apply_apply _).symm
  obtain ⟨q, h, k⟩ := joint hs disj a b x u v
  obtain ⟨h₁⟩ := h.map (⟨e, e.continuous⟩ : C(↥Aᶜ, X))
  obtain ⟨h₂⟩ := k.map (⟨d, d.continuous⟩ : C(↥Bᶜ, Y))
  have back : (u.map e.continuous).prod (v.map d.continuous) = p := by
    ext t
    · exact e.apply_symm_apply (p t).1
    · exact d.apply_symm_apply (p t).2
  refine ⟨q, ?_⟩
  rw [← back]
  exact ⟨Path.Homotopic.prodHomotopy h₁ h₂⟩

end
end SectionConjecture.LogBound.LegendreBlock.Plane
