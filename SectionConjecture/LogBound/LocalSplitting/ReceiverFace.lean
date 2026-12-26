import SectionConjecture.LogBound.LocalSplitting.ReceiverComparison
import SectionConjecture.LogBound.LocalSplitting.ChartSeries

/-!
# Setting the retained σ coordinate to zero

The expansion on the marked base retains σ. The map from the ordinary
receiver chart lands in its zero fibre. Compare the two maps after
rescaling that coordinate by zero, which preserves the slice used by
the residue of the specialization.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open MovingGates Specialize
open Real (exp)

open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts PadicMatch
open scoped Classical

namespace Receiver

open MvPowerSeries

variable {S : Bottom} (W : Coords S) {J : Type} [Fintype J]

private theorem rescale_coeff (d : J → qbar) (f : MvPowerSeries J qbar) (i : J → ℤ)
    (hi : ∀ j, i j ≠ 0 → d j = 1) :
    (sew J qbar (rescale d f)).coeff i = (sew J qbar f).coeff i := by
  by_cases h : 0 ≤ i
  · obtain ⟨n, rfl⟩ := (Sew.mem_range_extend i).mpr h
    rw [coeff_sew, coeff_sew, coeff_rescale, Finsupp.prod, Finset.prod_eq_one, one_mul]
    intro j hj
    rw [hi j, one_pow]
    change (n j : ℤ) ≠ 0
    exact_mod_cast Finsupp.mem_support_iff.mp hj
  · rw [coeff_sew_of_not_nonneg _ h, coeff_sew_of_not_nonneg _ h]

/-- Off one variable, two series maps from the base agree as soon as
they agree at the centre and differ on coordinates by at most that variable. -/
theorem face_ext [DecidableEq J] (j₀ : J) {f g : S.A →+* Puiseux J qbar}
    (hf : ∀ x, ∀ i ∈ (f x).support, 0 ≤ i)
    (hg : ∀ x, ∀ i ∈ (g x).support, 0 ≤ i)
    (hc : ∀ x, (f x).coeff 0 = (g x).coeff 0)
    (h₀ : f (W.u 0) = g (W.u 0) + HahnSeries.single (Pi.single j₀ 1) 1)
    (h : ∀ j, j ≠ 0 → f (W.u j) = g (W.u j)) (x : S.A) (i : J → ℤ)
    (hi : i j₀ = 0) : (f x).coeff i = (g x).coeff i := by
  let d (j : J) : qbar := if j = j₀ then 0 else 1
  obtain ⟨f₀, rfl⟩ := exists_sew_comp f hf
  obtain ⟨g₀, rfl⟩ := exists_sew_comp g hg
  let r := (sew J qbar).comp (rescale d)
  have hn (p : S.A →+* MvPowerSeries J qbar) (y : S.A) :
      ∀ i ∈ ((r.comp p) y).support, 0 ≤ i := by
    intro i hi
    by_contra he
    exact hi (coeff_sew_of_not_nonneg _ he)
  have he : r.comp f₀ = r.comp g₀ := by
    refine puiseux_ext W (hn f₀) (hn g₀) (fun j => ?_) (fun y => ?_)
    · by_cases hj : j = 0
      · subst j
        have e : f₀ (W.u 0) = g₀ (W.u 0) + X j₀ := sew_injective (by
          rw [map_add, sew_X]
          exact h₀)
        simp [r, e, rescale_X_eq, d]
      · exact congrArg r (sew_injective (h j hj))
    · have hzero : ∀ j, (0 : J → ℤ) j ≠ 0 → d j = 1 := by simp
      change (sew J qbar (rescale d (f₀ y))).coeff 0 = (sew J qbar (rescale d (g₀ y))).coeff 0
      rw [rescale_coeff d _ _ hzero, rescale_coeff d _ _ hzero]
      exact hc y
  have hd : ∀ j, i j ≠ 0 → d j = 1 := fun j hj => by
    have he : j ≠ j₀ := fun e => hj (e.symm ▸ hi)
    simp [d, he]
  simp only [RingHom.comp_apply]
  rw [← rescale_coeff d _ _ hd, ← rescale_coeff d (g₀ x) _ hd]
  exact congrArg (fun p : Puiseux J qbar => p.coeff i) (RingHom.congr_fun he x)

private theorem kept_X {V : Type} [Fintype V] [DecidableEq V] [DecidableEq J] (s : Subst V J qbar) {j : V}
    (hj : j ∉ s.moved) :
    s.run (HahnSeries.single (Pi.single j 1) 1) =
      HahnSeries.single (Pi.single (s.ι j) 1) 1 := by
  rw [Subst.run_single_kept s (fun i hi => Pi.single_eq_of_ne (fun (h : i = j) => hj (h ▸ hi)) _)]
  have h : s.rename (Pi.single j 1) = Pi.single (s.ι j) 1 := by
    funext x
    by_cases hx : x = s.ι j
    · subst x
      rw [s.rename_ι hj, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hx, Subst.rename_apply]
      refine Finset.sum_eq_zero fun i hi => Pi.single_eq_of_ne (fun (e : i = j) => hx ?_) _
      exact e ▸ (Finset.mem_filter.mp hi).2.symm
  rw [h]

variable {k R I A B K : Type} [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R]
  [Fintype I] [Fintype A] [Fintype B] {qa : R →+* qbar} {d : Axes B}
  {E : IntermediateField ℚ qbar}
  (l : Lift k qa (some : I → Option I)) (u : Axes.Inputs (d.right A) E I)
  (π : S.A →+* R)

/-- The entire time and error slice agrees after setting σ and all
other common coordinates to zero. -/
theorem slice_base (hπ : π (W.u 0) = 0) (x : S.A) :
    sliceAt 0 ((u.plug (l.increments W π)).run (W.baseSeries (qa.comp π) x)) =
      sliceAt 0 (l.read u (π x)) := by
  let s := u.plug (l.increments W π)
  let f := s.hom.comp ((W.baseSeries (qa.comp π)).codRestrict _ (baseSeries_rooted W _ s))
  let g := (l.read u).comp π
  have hf : ∀ x, ∀ i ∈ (f x).support, 0 ≤ i :=
    fun x => run_support_nonneg s (baseSeries_nonneg W _ x)
  have hg : ∀ x, ∀ i ∈ (g x).support, 0 ≤ i := fun x => l.read_nonneg u (π x)
  have hc (x : S.A) : (f x).coeff 0 = (g x).coeff 0 :=
    (coeff_run_zero s _).trans ((baseSeries_coeff_zero W _ x).trans (l.read_constant u _).symm)
  have hu (j : Fin (W.g + 1)) : f (W.u j) =
      HahnSeries.C (qa (π (W.u j))) + s.run (HahnSeries.single (Pi.single (some j) 1) 1) := by
    change s.run (W.baseSeries _ _) = _
    rw [baseSeries_u, Subst.run_add, Subst.run_C]
    rfl
  have h₀ : f (W.u 0) = g (W.u 0) + HahnSeries.single (Pi.single (.inr d.sigma) 1) 1 := by
    have hk : some 0 ∉ s.moved := fun h => ((Axes.mem_moved W _).mp h).2 rfl
    rw [hu, kept_X s hk]
    change _ = l.read u (π _) + _
    rw [hπ, map_zero, map_zero, map_zero]
    rfl
  have h (j : Fin (W.g + 1)) (hj : j ≠ 0) : f (W.u j) = g (W.u j) := by
    have hm : some j ∈ s.moved := (Axes.mem_moved W _).mpr (by simp [hj])
    rw [hu, Subst.run_single_moved s hm, add_comm]
    exact l.plug_series W π u j
  exact HahnSeries.ext (funext fun i => face_ext W (.inr d.sigma) hf hg hc h₀ h x (Sum.elim i 0) rfl)

variable [NormedField K] (σ : qbar →+* K) (a : A → K)

/-- The residue hypothesis of `spec_base_eq`. -/
theorem residue_base (hπ : π (W.u 0) = 0) {qb : R →+* qbar}
    (hres : ∀ x, (spec σ a (l.read u x)).coeff 0 = σ (qb x)) (x : S.A) :
    (spec σ a ((u.plug (l.increments W π)).run (W.baseSeries (qa.comp π) x))).coeff 0 =
      σ ((qb.comp π) x) := by
  rw [coeff_spec_eq_eval, slice_base W l u π hπ, ← coeff_spec_eq_eval]
  exact hres _

/-- Base comparison with the retained σ variable, obtained from the
comparison on the ordinary chart. -/
theorem compare_base [CompleteSpace K] {Y : Type} [Fintype Y]
    {E' : IntermediateField ℚ qbar} {qb : R →+* qbar} {η : I → Option Y}
    (l' : Lift k qb η) (v : Axes.Inputs d E' Y) (hπ : π (W.u 0) = 0)
    {b : B → K} (hb : ∀ j, b j ≠ 0)
    (hconv : ∀ x, Absolute σ (Sum.elim a b) (l.read u x))
    (he : ∀ x, spec σ a (l.read u x) = up σ (l'.read v x))
    (hbase : ∀ x, Absolute σ (Sum.elim a b)
      ((u.plug (l.increments W π)).run (W.baseSeries (qa.comp π) x))) (x : S.A) :
    spec σ a ((u.plug (l.increments W π)).run (W.baseSeries (qa.comp π) x)) =
      up σ ((v.plug (l'.increments W π)).run (W.baseSeries (qb.comp π) x)) := by
  apply spec_base_eq W σ a hb _ _ _ _ (Axes.same_moved u v _ _) (Axes.same_kept u v _ _)
    hbase (fun j _ => increment_spec l l' u v σ a W π hb hconv he j) _
    (residue_base W l u π σ a hπ (fun y => by rw [he, coeff_up, l'.read_constant])) x
  intro j hj
  obtain h | h := Axes.kept W hj
  · cases h
  · have hj' := Option.some.inj h
    subst j
    simp [hπ]

end Receiver
end SectionConjecture.LogBound.LocalSplitting
