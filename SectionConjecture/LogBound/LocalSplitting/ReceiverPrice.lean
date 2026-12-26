import SectionConjecture.LogBound.MovingGates.LeastSlope
import SectionConjecture.LogBound.LocalSplitting.ReceiverBounds

/-!
# The least slope of ordinary increments on a working family

Trmark 119–141 and trchoice 46–60. A fixed chart system gives
an adelic slope at each centre. To bound the least such slope at
the chosen embeddings we only need ordinary Taylor estimates on
the finitely many marked coordinates, in strictly positive degrees.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.Lift

open OAI.NumberTheory.Transcendence Arith PeriodBounds VolumeComparison Puiseux
open MarkedCharts MovingGates MvPowerSeries
open Real (exp)
open scoped Classical

variable {S : Bottom} (W : Coords S) {k R I Z : Type}
  [Field k] [CommRing R] [Algebra (MvPolynomial I k) R] [Fintype Z]
  {q : R →+* qbar} {η : I → Option Z} (l : Lift k q η) (π : S.A →+* R)

/-- An étale lift gives a light coefficient slope for all its increments. -/
theorem feasible [Algebra.Etale (MvPolynomial I k) R] :
    (l.increments W π).Feasible := by
  obtain ⟨D⟩ := l.control W π
  exact ⟨D.slope, fun v => ⟨D.slope.nonneg v, D.increments_bound W l π v⟩⟩

theorem lowest_le_control [Algebra.Etale (MvPolynomial I k) R]
    (D : Control l.map (π ∘ W.u)) (v : Emb qbar) :
    (l.feasible W π).lowest v ≤ D.slope v :=
  (l.feasible W π).lowest_le ⟨D.slope.nonneg v, D.increments_bound W l π v⟩

/-- Remove the centre and rewrite the nonnegative Hahn indices in ordinary degrees. -/
theorem costs_of_coeff (v : Emb qbar) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ j (d : Z →₀ ℕ), d ≠ 0 →
      v.abv (coeff d (l.map (π (W.u j)))) ≤ exp (D * d.degree)) :
    D ∈ (l.increments W π).costs v := by
  refine ⟨hD, ?_⟩
  rintro (_ | j) hj a ha
  · exact absurd rfl ((Axes.mem_moved W _).mp hj).1
  obtain ⟨m, rfl⟩ := (Sew.mem_range_extend a).mpr
    ((l.increments W π).nonneg _ hj a ha)
  have hn : Sew.extend Z m ≠ 0 := by
    intro he
    rw [he] at ha
    exact (HahnSeries.mem_support _ _ |>.mp ha) ((l.increments W π).zero _ hj)
  have hm : m ≠ 0 := fun he => hn (by subst m; rfl)
  have hd : (m.degree : ℝ) = ∑ j, (Sew.extend Z m j : ℝ) := by
    rw [Finsupp.degree_eq_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun j _ => (Int.cast_natCast _).symm)
  rw [← hd, increments_apply, HahnSeries.coeff_sub, series, RingHom.comp_apply, coeff_sew]
  simpa [hn] using h j m hm

variable [Algebra.Etale (MvPolynomial I k) R]

/-- On a finite collection of arc centres choose all three bounds
before the embedding and the later choices of truncations and roots.
The last two are the depth tests for the receiver comparison. -/
theorem finite_centres {A : Type} [Finite A] (a : A → R →+* qbar) (η : I → Option Z) :
    ∃ K r R₀ : ℝ, 0 ≤ K ∧ 0 ≤ r ∧ 0 ≤ R₀ ∧
      ∀ i (l : Lift k (a i) η),
        ∃ (D : Control l.map (π ∘ W.u)) (B : Control (marked W ((a i).comp π)) W.u),
        ∀ v : Emb qbar, (l.feasible W π).lowest v ≤ K ∧
          chartDepth W.Var (B.slope v) 0 ≤ r ∧ chartDepth Z (D.slope v) r ≤ R₀ := by
  let _ : LinearOrder Z := LinearOrder.lift' (Fintype.equivFin Z) (Fintype.equivFin Z).injective
  let f (i : A) := (exists_lift (k := k) (a i) η).some
  let D (i : A) := ((f i).control W π).some
  let B (i : A) := (marked_control W ((a i).comp π)).some
  choose b hb using fun i => ((D i).slope.light.add (B i).slope.light).bounded
  obtain ⟨d, hd⟩ := (Set.finite_range b).bddAbove
  let K := max 0 d
  let r := chartDepth W.Var K 0
  have hK : 0 ≤ K := le_max_left ..
  have hgeo (J : Type) [Fintype J] : 0 ≤ geo (fun _ : J => 1) (fun _ => 1) :=
    geo_nonneg _ (fun _ => one_pos)
  have hr : 0 ≤ r := by unfold r chartDepth; linarith [hgeo W.Var]
  refine ⟨K, r, chartDepth Z K r, hK, hr, by unfold chartDepth; linarith [hgeo Z], fun i l => ?_⟩
  have hl : l = f i := by
    have he := (TorusCharts.Expansion.existsUnique _ _ (base_residue (k := k) (a i) η)).unique
      l.through (f i).through
    generalize f i = l' at *
    cases l
    cases l'
    simp only [mk.injEq]
    exact he
  rw [hl]
  refine ⟨D i, B i, fun v => ?_⟩
  have h : (D i).slope v + (B i).slope v ≤ K :=
    (le_abs_self _).trans ((hb i v).trans
      ((hd (Set.mem_range_self i)).trans (le_max_right ..)))
  have hD := (le_add_of_nonneg_right ((B i).slope.nonneg v)).trans h
  have hB := (le_add_of_nonneg_left ((D i).slope.nonneg v)).trans h
  refine ⟨((f i).lowest_le_control W π (D i) v).trans hD, ?_, ?_⟩
  · exact add_le_add_left (add_le_add_left hB _) _
  · exact add_le_add_left (add_le_add_left hD _) _

/-- The lift and the compatible complex embedding may vary within
the same compact set of centres. -/
theorem uniform {T : Type} [TopologicalSpace T] (x : T → R →+* ℂ)
    {P : Set T} (hP : IsCompact P) (hx : ∀ a, ContinuousOn (fun t => x t a) P)
    (η : I → Option Z)
    (hu : ∀ {A : Type} (f : A → R →+* MvPowerSeries Z qbar)
      (v : A → AbsoluteValue qbar ℝ),
      (∀ t c, ∃ b : qbar, f t (algebraMap (MvPolynomial I k) R (MvPolynomial.C c)) = C b) →
      (∀ t i, ∃ b : qbar, f t (coord k R i) = C b + (η i).elim 0 X) →
      (∀ r : R, ∃ B : ℝ, ∀ t, v t (constantCoeff (f t r)) ≤ B) →
      ∃ D : ℝ, 0 ≤ D ∧ ∀ t j (d : Z →₀ ℕ), d ≠ 0 →
        v t (coeff d (f t (π (W.u j)))) ≤ exp (D * d.degree)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : R →+* qbar) (l : Lift k q η) (τ : qbar →+* ℂ) t,
      t ∈ P → τ.comp q = x t → (l.feasible W π).lowest (Emb.ofCompleted none τ) ≤ D := by
  let A := Σ q : R →+* qbar, Lift k q η × {τ : qbar →+* ℂ // ∃ t ∈ P, τ.comp q = x t}
  let f : A → R →+* MvPowerSeries Z qbar := fun a => a.2.1.map
  let v : A → AbsoluteValue qbar ℝ := fun a => (Emb.ofCompleted none a.2.2.val).abv
  have hb (r : R) : ∃ B : ℝ, ∀ a, v a (constantCoeff (f a r)) ≤ B := by
    obtain ⟨B, h⟩ := hP.exists_bound_of_continuousOn (hx r)
    refine ⟨B, ?_⟩
    rintro ⟨q, l, τ, t, ht, e⟩
    change (Emb.ofCompleted none τ).abv (constantCoeff (l.map r)) ≤ B
    rw [← Emb.norm_cHom, Emb.cHom_ofCompleted, show constantCoeff (l.map r) = q r
      from RingHom.congr_fun l.through.2 r, ← RingHom.comp_apply, e]
    exact h t ht
  obtain ⟨D, hD, h⟩ := hu f v (fun a => a.2.1.onChart.ground) (fun a i => by
    refine ⟨a.1 (coord k R i), ?_⟩
    simpa [f, base, coord] using RingHom.congr_fun a.2.1.through.1 (MvPolynomial.X i)) hb
  refine ⟨D, hD, fun q l τ t ht he => (l.feasible W π).lowest_le ?_⟩
  exact l.costs_of_coeff W π _ hD (h ⟨q, l, τ, t, ht, he⟩)

end SectionConjecture.LogBound.LocalSplitting.Receiver.Lift
