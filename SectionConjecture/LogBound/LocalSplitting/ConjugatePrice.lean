import SectionConjecture.LogBound.LocalSplitting.ReceiverPrice
import SectionConjecture.LogBound.MarkedCharts.MixedNF

/-!
# Uniform receiver bounds for conjugates of a finite family

Trmark 119–141 and trperiod 982–1013. A single choice of depths
works even when the automorphism aligning the ordinary marking is
only known after the tape has been fixed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver

open OAI.NumberTheory.Transcendence Arith PeriodBounds VolumeComparison Puiseux
open HodgeBounds CompositeHeights MarkedCharts MovingGates MvPowerSeries
open scoped Classical

variable {R Z : Type} [CommRing R]

/-- Transport the entire control, including its finite coefficient
field. The slope is simply read at the restricted embedding. -/
theorem Control.conjugate {L : Type} {a : L → R} {f h : R →+* MvPowerSeries Z qbar}
    (D : Control f a) (τ : qbar →+* qbar) (e : (MvPowerSeries.map τ).comp f = h) :
    ∃ D' : Control h a, ∀ v, D'.slope v = D.slope (v.comap τ) := by
  subst h
  let w := MvPowerSeries.map τ ∘ D.w
  let C' : Airy qbar := ⟨fun v => D.slope (v.comap τ),
    fun v => D.slope.nonneg _, D.slope.light.comap τ⟩
  have := D.finite
  refine ⟨⟨D.T, w, fun i => ?_, fun x => ?_, fun j => ?_, D.field.map τ.toRatAlgHom,
    inferInstance, C', fun i d => ?_, fun v i d => ?_⟩, fun _ => rfl⟩
  · simp [w, D.zero]
  · let A := Algebra.adjoin qbar (Set.range w)
    refine Algebra.adjoin_induction (p := fun y _ => MvPowerSeries.map τ y ∈ A)
      ?_ ?_ ?_ ?_ (D.generates x)
    · rintro _ ⟨i, rfl⟩
      exact Algebra.subset_adjoin (Set.mem_range_self (f := w) i)
    · intro b
      change MvPowerSeries.map τ (C b) ∈ A
      rw [map_C]
      exact A.algebraMap_mem _
    · intro x y _ _ hx hy
      rw [map_add]
      exact A.add_mem hx hy
    · intro x y _ _ hx hy
      rw [map_mul]
      exact A.mul_mem hx hy
  · obtain ⟨i, hi⟩ := D.includes j
    exact ⟨i, by simp [w, hi]⟩
  · exact (D.field.map_mem_map τ.toRatAlgHom).mpr (D.mem i d)
  · exact D.bound (v.comap τ) i d

variable {S : Bottom} (W : Coords S)

/-- The change of coefficients also respects the distinguished root axis. -/
theorem marked_conjugate (p : S.A →+* qbar) (τ : qbar →+* qbar) :
    (MvPowerSeries.map τ).comp (marked W p) = marked W (τ.comp p) := by
  refine RingHom.ext fun x => ?_
  change MvPowerSeries.map τ (rename some (W.taylor p x)) =
    rename some (W.taylor (τ.comp p) x)
  rw [← rename_map, ← W.taylor_map p τ, RingHom.comp_apply]

namespace Lift

variable {k I : Type} [Field k] [Algebra (MvPolynomial I k) R] [Fintype Z]
  [Algebra.Etale (MvPolynomial I k) R] {q : R →+* qbar} {η : I → Option Z}
  (l : Lift k q η) (τ : qbar →+* qbar) (l' : Lift k (τ.comp q) η)

/-- Étale uniqueness keeps the lift compatible with the action on
coefficients, for both moving and frozen coordinates. -/
theorem map_conjugate : (MvPowerSeries.map τ).comp l.map = l'.map := by
  let _ : LinearOrder Z := LinearOrder.lift' (Fintype.equivFin Z) (Fintype.equivFin Z).injective
  have hbase : (MvPowerSeries.map τ).comp (base (k := k) q η) =
      base (k := k) (τ.comp q) η := by
    refine MvPolynomial.ringHom_ext (fun x => ?_) (fun i => ?_)
    · simp [base, ground]
    · cases hi : η i <;> simp [base, hi]
  refine l.through.compatible _ τ rfl ?_
  rw [hbase]
  exact l'.through

variable (π : S.A →+* R)

/-- The least slope on the moved coordinates transforms exactly. -/
theorem lowest_conjugate (v : Emb qbar) :
    (l'.feasible W π).lowest v = (l.feasible W π).lowest (v.comap τ) := by
  have hinc (j : W.Var) :
      Puiseux.up τ ((l.increments W π).val j) = (l'.increments W π).val j := by
    cases j with
    | none => exact map_zero _
    | some j =>
      rw [increments_apply, increments_apply, map_sub, up_C, series, RingHom.comp_apply,
        up_sew, series, RingHom.comp_apply, ← l.map_conjugate τ l']
      rfl
  change sInf ((l'.increments W π).costs v) = sInf ((l.increments W π).costs (v.comap τ))
  simp only [Axes.Increments.costs, ← hinc, support_up, coeff_up, Emb.abv_comap]

/-- Choose the three bounds before the conjugation, the lifts, and
the receiver embeddings. -/
theorem finite_centres_conjugate {A : Type} [Finite A] (a : A → R →+* qbar) (η : I → Option Z) :
    ∃ K r R₀ : ℝ, 0 ≤ K ∧ 0 ≤ r ∧ 0 ≤ R₀ ∧
      ∀ (g : qbar ≃ₐ[ℚ] qbar) i (l : Lift k (g.toRingEquiv.toRingHom.comp (a i)) η),
        ∃ (D : Control l.map (π ∘ W.u))
          (B : Control (marked W ((g.toRingEquiv.toRingHom.comp (a i)).comp π)) W.u),
        ∀ v : Emb qbar, (l.feasible W π).lowest v ≤ K ∧
          chartDepth W.Var (B.slope v) 0 ≤ r ∧ chartDepth Z (D.slope v) r ≤ R₀ := by
  obtain ⟨K, r, R₀, hK, hr, hR, h⟩ := finite_centres (k := k) W π a η
  refine ⟨K, r, R₀, hK, hr, hR, ?_⟩
  intro g i l
  let τ := g.toRingEquiv.toRingHom
  obtain ⟨l₀⟩ := exists_lift (k := k) (a i) η
  obtain ⟨D, B, hb⟩ := h i l₀
  obtain ⟨D', hD⟩ := D.conjugate τ (l₀.map_conjugate τ l)
  obtain ⟨B', hB⟩ := B.conjugate τ (marked_conjugate W ((a i).comp π) τ)
  refine ⟨D', B', fun v => ?_⟩
  rw [hD, hB, lowest_conjugate W l₀ τ l π]
  exact hb (v.comap τ)

/-- In particular the ground embedding can be chosen after the
three bounds, independently for each marked packet. -/
theorem finite_embeddings [CharZero k] [Algebra.IsAlgebraic ℚ k] {A : Type} [Finite A]
    (a : A → R →+* k) (η : I → Option Z) :
    ∃ K r R₀ : ℝ, 0 ≤ K ∧ 0 ≤ r ∧ 0 ≤ R₀ ∧
      ∀ (χ : k →+* qbar) i (l : Lift k (χ.comp (a i)) η),
        ∃ (D : Control l.map (π ∘ W.u))
          (B : Control (marked W ((χ.comp (a i)).comp π)) W.u),
        ∀ v : Emb qbar, (l.feasible W π).lowest v ≤ K ∧
          chartDepth W.Var (B.slope v) 0 ≤ r ∧ chartDepth Z (D.slope v) r ≤ R₀ := by
  let φ := (IsAlgClosed.lift (R := ℚ) (S := k) (M := qbar)).toRingHom
  obtain ⟨K, r, R₀, hK, hr, hR, h⟩ := finite_centres_conjugate (k := k) W π
    (fun i => φ.comp (a i)) η
  refine ⟨K, r, R₀, hK, hr, hR, fun χ => ?_⟩
  obtain ⟨τ, hτ⟩ := Emb.exists_comp_eq φ χ
  let g := Normal.algHomEquivAut ℚ qbar qbar τ.toRatAlgHom
  have hg : g.toRingEquiv.toRingHom.comp φ = χ := by
    refine RingHom.ext fun x => ?_
    exact (τ.toRatAlgHom.restrictNormal_commutes qbar (φ x)).trans (DFunLike.congr_fun hτ x)
  rw [← hg]
  exact h g

end Lift
end SectionConjecture.LogBound.LocalSplitting.Receiver
