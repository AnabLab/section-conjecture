import SectionConjecture.LogBound.MovingGates.Price
import SectionConjecture.LogBound.MovingGates.Substitute

/-!
# Moving leaf gates after a substitution of the variables

The expansions (20.1) are in the chart coordinates `u` at the centre, `σ` and `z^{1/e}`. The
calculations use them at the arguments `x_c(Δ) = Q_ϖ + ξ_A(Δ)` and
`x_a(t, e, Δ) = Q_a(t, e) + ξ_A(Δ)` (`trmark.tex` §20, l.119–140), so the chart coordinates are
replaced by fixed local series of zero constant term in new variables (`trchoice.tex` §23.1
item 1, l.47–60). Here this is done for the moving leaf gates, for any substitution
`s : Subst J J' qbar` (`Substitute.lean`):

* the values of a marking whose Taylor coefficients are priced (`Runs`) are nonnegative in all
  variables except the pole variable, so they lie in the domain `s.Rooted` of the substitution
  (`Runs.rooted`). The substituted marking is `substMarking s χ`;
* the prices of the markings carry over (`Spot.subst`, `Runs.subst`, `Lights.subst`). The
  conditions are collected in `Subst.Fits`: the kept variables keep their root orders and
  slopes, the main slope may only grow, and each series `U j` costs at most `exp (-h j)`, which
  pays for the weight of the coordinate it replaces, once per factor;
* the gate of the substituted markings is the substituted gate (`gate_subst`,
  `gate_inv_subst`), by `gate_map` on the subring `s.Rooted`. This is the formal part of the
  matching of the two calculations (`trmark.tex` l.257–267 and 321–334); the identity of their
  evaluations at the designated prime is analytic and is proved with the evaluation of the rows;
* so the substituted gate is stored over every number field containing the coefficients of the
  markings and of the series `U j` (`stored_gate_subst`), with one price for all labels
  (`stored_gate_subst_allLabels`).

The actual arguments and the bounds for their coefficients (Section `arc2`) are supplied where
the rows are assembled.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MovingGates

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith Filter
open CompositeHeights (Airy Fare)
open MarkedCharts

/-! ## Slides along ring maps -/

section Slide

variable {A G R R' : Type} [CommRing A] [Group G] [CommRing R] [CommRing R']
  {C : PuncturedLineData A} {F : Torsor C.B G}

/-- A slide maps to a slide along a ring map. -/
theorem isSlide_map {x : F →+* R} {δ : R} {t : F →+* PowerSeries R}
    (ht : Jet.IsSlide C F x δ t) (φ : R →+* R') :
    Jet.IsSlide C F (φ.comp x) (φ δ) ((PowerSeries.map φ).comp t) where
  center y := by
    show PowerSeries.constantCoeff (PowerSeries.map φ (t y)) = φ (x y)
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, ht.center]
  base a := by
    show PowerSeries.map φ (t _) = _
    rw [ht.base, PowerSeries.map_C]
    rfl
  w := by
    show PowerSeries.map φ (t _) = _
    rw [ht.w, map_add, map_mul, PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_X]
    rfl

/-- If a marking takes values in a subring, so do the Taylor coefficients of its slides. -/
theorem slide_coeff_mem (T : Subring R) {x : F →+* R} {δ : R} {t : F →+* PowerSeries R}
    (ht : Jet.IsSlide C F x δ t) (hx : ∀ y, x y ∈ T) (hδ : δ ∈ T) (y : F) (k : ℕ) :
    PowerSeries.coeff k (t y) ∈ T := by
  obtain ⟨s, hs⟩ := Jet.exists_isSlide C F (x.codRestrict T hx) ⟨δ, hδ⟩
  have e : T.subtype.comp (x.codRestrict T hx) = x := RingHom.ext fun _ => rfl
  have hst : (PowerSeries.map T.subtype).comp s = t := by
    have h := isSlide_map hs T.subtype
    rw [e] at h
    exact h.unique ht
  rw [← hst, RingHom.comp_apply, PowerSeries.coeff_map]
  exact (PowerSeries.coeff k (s y)).2

end Slide

/-! ## Substituted markings -/

section Markings

variable {J J' : Type} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
  (s : Subst J J' qbar) {A G : Type} [CommRing A] [Group G] {C : PuncturedLineData A}
  {F : Torsor C.B G}

omit [Fintype J'] [DecidableEq J'] in
/-- The values of a marking whose Taylor coefficients are priced have no poles outside the
pole variable `j₀`. So they lie in the domain of a substitution that keeps `j₀`. -/
theorem Runs.rooted {w : Ink J} {e : J → ℕ+} {j₀ : J} {χ : F →+* Puiseux J qbar}
    (h : Runs w e j₀ χ) (hj₀ : j₀ ∉ s.moved) (y : F) : χ y ∈ s.Rooted := by
  obtain ⟨t, ht, hb⟩ := h
  obtain ⟨p, o, hpo⟩ := hb y
  obtain ⟨v⟩ := (inferInstance : Nonempty (Emb qbar))
  have H := pole_iff.mp (hpo v 0).quote.pole () ()
  have hc : PowerSeries.coeff 0 (t y) = χ y := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ht.center]
  show ∀ i ∈ (χ y).support, ∀ j ∈ s.moved, 0 ≤ i j
  intro i hi j hj
  have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hj)
  have := H i (by simpa [box, hc] using hi) j
  simpa [pin, Pi.single_apply, hne] using this

/-- The marking after the substitution, `y ↦ run (χ y)`. -/
def substMarking (χ : F →+* Puiseux J qbar) (hχ : ∀ y, χ y ∈ s.Rooted) :
    F →+* Puiseux J' qbar :=
  s.hom.comp (χ.codRestrict s.Rooted hχ)

@[simp] theorem substMarking_apply (χ : F →+* Puiseux J qbar) (hχ : ∀ y, χ y ∈ s.Rooted)
    (y : F) : substMarking s χ hχ y = s.run (χ y) := rfl

/-- The conditions under which a substitution carries the prices for `w` (root orders `e`, pole
variable `j₀`) to prices for `w'` (root orders `e'`). -/
structure Subst.Fits (e : J → ℕ+) (e' : J' → ℕ+) (j₀ : J) (w : Ink J) (w' : Ink J') :
    Prop where
  /-- The pole variable is kept. -/
  kept : j₀ ∉ s.moved
  /-- The kept variables keep their root orders. -/
  root_kept : ∀ j, j ∉ s.moved → e' (s.ι j) = e j
  /-- The replaced coordinates have root order `1`. -/
  root_moved : ∀ j ∈ s.moved, e j = 1
  /-- The kept variables keep their slopes. -/
  slope_kept : ∀ v j, j ∉ s.moved → w'.h v (s.ι j) = w.h v j
  /-- The main slope may only grow. -/
  main : ∀ v, w.s v ≤ w'.s v
  /-- Each series `U j` pays for the weight of the coordinate it replaces. -/
  pays : ∀ v, ∀ j ∈ s.moved, Bill e' v.base v.cHom (w'.h v) 0 (-(w.h v j)) (s.U j)

variable {s} {e : J → ℕ+} {e' : J' → ℕ+} {j₀ : J} {w : Ink J} {w' : Ink J'}

/-- The pole allowance in the pole variable is renamed to the pole allowance in its image. -/
theorem Subst.Fits.rename_pin (hs : s.Fits e e' j₀ w w') (k : ℕ) :
    s.rename (pin e j₀ k) = pin e' (s.ι j₀) k := by
  ext x
  by_cases hx : x = s.ι j₀
  · subst hx
    rw [s.rename_ι hs.kept]
    simp [pin, hs.root_kept j₀ hs.kept]
  · rw [s.rename_apply, Finset.sum_eq_zero]
    · simp [pin, hx]
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_compl] at hj
      have : j ≠ j₀ := fun h => hx (h ▸ hj.2.symm)
      simp [pin, this]

/-- The price of the line coordinate carries over. -/
theorem Spot.subst {χ : F →+* Puiseux J qbar} (h : Spot w e χ) (hs : s.Fits e e' j₀ w w')
    (hχ : ∀ y, χ y ∈ s.Rooted) : Spot w' e' (substMarking s χ hχ) := fun v => by
  have H := s.bill_run (m := 0) hs.root_kept hs.root_moved (hs.slope_kept v) (fun j _ => rfl)
    (hs.pays v) (h v)
  rw [map_zero] at H
  exact H.mono_b (hs.main v)

/-- The prices of the Taylor coefficients carry over. -/
theorem Runs.subst {χ : F →+* Puiseux J qbar} (h : Runs w e j₀ χ) (hs : s.Fits e e' j₀ w w')
    (hχ : ∀ y, χ y ∈ s.Rooted) : Runs w' e' (s.ι j₀) (substMarking s χ hχ) := by
  obtain ⟨t, ht, hb⟩ := h
  obtain ⟨tR, htR⟩ := Jet.exists_isSlide C F (χ.codRestrict s.Rooted hχ) 1
  have e1 : s.Rooted.subtype.comp (χ.codRestrict s.Rooted hχ) = χ := RingHom.ext fun _ => rfl
  have hsub : (PowerSeries.map s.Rooted.subtype).comp tR = t := by
    have H := isSlide_map htR s.Rooted.subtype
    rw [e1, map_one] at H
    exact H.unique ht
  refine ⟨(PowerSeries.map s.hom).comp tR, ?_, fun y => ?_⟩
  · have H := isSlide_map htR s.hom
    rw [map_one] at H
    exact H
  · obtain ⟨p, o, hpo⟩ := hb y
    refine ⟨p, o, fun v k => ?_⟩
    have hk : PowerSeries.coeff k (((PowerSeries.map s.hom).comp tR) y) =
        s.run (PowerSeries.coeff k (t y)) := by
      rw [← hsub, RingHom.comp_apply, RingHom.comp_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_map]
      rfl
    rw [hk]
    have H := s.bill_run (m := pin e j₀ (k + p)) hs.root_kept hs.root_moved (hs.slope_kept v)
      (fun j hj => by simp [pin, ne_of_mem_of_not_mem hj hs.kept])
      (hs.pays v) (hpo v k)
    rw [hs.rename_pin] at H
    exact H.mono_b (by gcongr; exact hs.main v)

end Markings

/-! ## The gate after the substitution -/

section Gate

variable {J J' : Type} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
  (s : Subst J J' qbar) {S : Bottom} {M : MarkedChart S} {L : Type} [Fintype L] [DecidableEq L]
  (ρ : M.G → Equiv.Perm L) (D m : ℕ) {n : ℕ} (shear : Fin (n + 1) → Equiv.Perm L)

omit [DecidableEq J] [Fintype J'] [DecidableEq J'] in
/-- The scalars lie in the domain of the substitution. -/
theorem C_mem_rooted (x : qbar) : (HahnSeries.C x : Puiseux J qbar) ∈ s.Rooted := by
  show ∀ i ∈ (HahnSeries.C x : Puiseux J qbar).support, ∀ j ∈ s.moved, 0 ≤ i j
  intro i hi j _
  rw [HahnSeries.C_apply] at hi
  rw [Set.mem_singleton_iff.mp (HahnSeries.support_single_subset hi)]
  exact le_rfl

variable {γ : Fin (n + 1) → (M.F.A →+* Puiseux J qbar)} (hγ : ∀ i y, γ i y ∈ s.Rooted)
include hγ

/-- **The gate of the substituted markings is the substituted gate.** -/
theorem gate_subst :
    (gate HahnSeries.C ρ D m shear γ).val.map s.run =
      (gate HahnSeries.C ρ D m shear fun i => substMarking s (γ i) (hγ i)).val := by
  let CR : qbar →+* s.Rooted := HahnSeries.C.codRestrict s.Rooted (C_mem_rooted s)
  let γR : Fin (n + 1) → (M.F.A →+* s.Rooted) := fun i => (γ i).codRestrict s.Rooted (hγ i)
  have h1 := gate_map CR ρ D m shear γR s.Rooted.subtype
  have h2 := gate_map CR ρ D m shear γR s.hom
  have e1 : s.Rooted.subtype.comp CR = HahnSeries.C := RingHom.ext fun _ => rfl
  have e2 : (fun i => s.Rooted.subtype.comp (γR i)) = γ :=
    funext fun i => RingHom.ext fun _ => rfl
  have e3 : s.hom.comp CR = HahnSeries.C := RingHom.ext fun x => s.run_C x
  rw [e1, e2] at h1
  rw [e3] at h2
  rw [← h1, Matrix.map_map]
  exact h2

/-- **The inverse gate of the substituted markings is the substituted inverse gate.** -/
theorem gate_inv_subst :
    (gate HahnSeries.C ρ D m shear γ)⁻¹.val.map s.run =
      (gate HahnSeries.C ρ D m shear fun i => substMarking s (γ i) (hγ i))⁻¹.val := by
  let CR : qbar →+* s.Rooted := HahnSeries.C.codRestrict s.Rooted (C_mem_rooted s)
  let γR : Fin (n + 1) → (M.F.A →+* s.Rooted) := fun i => (γ i).codRestrict s.Rooted (hγ i)
  have h1 := gate_inv_map CR ρ D m shear γR s.Rooted.subtype
  have h2 := gate_inv_map CR ρ D m shear γR s.hom
  have e1 : s.Rooted.subtype.comp CR = HahnSeries.C := RingHom.ext fun _ => rfl
  have e2 : (fun i => s.Rooted.subtype.comp (γR i)) = γ :=
    funext fun i => RingHom.ext fun _ => rfl
  have e3 : s.hom.comp CR = HahnSeries.C := RingHom.ext fun x => s.run_C x
  rw [e1, e2] at h1
  rw [e3] at h2
  rw [← h1, Matrix.map_map]
  exact h2

omit hγ

variable {s} {e : J → ℕ+} {e' : J' → ℕ+} {j₀ : J} {w : Ink J} {w' : Ink J'}

/-- The prices of the markings at the vertices carry over to the substituted markings. -/
theorem Lights.subst (hγ : Lights w e j₀ γ) (hs : s.Fits e e' j₀ w w') :
    Lights w' e' (s.ι j₀) fun i => substMarking s (γ i) ((hγ i).2.rooted s hs.kept) :=
  fun i => ⟨(hγ i).1.subst hs _, (hγ i).2.subst hs _⟩

/-- **The budget of the substituted moving leaf gate, for all labels at once.** As
`stored_gate_subst`, with one price `f` for every label type `L`, every action `ρ` and all label
permutations `shear` (`stored_gate_allLabels`): the substituted markings do not depend on the
labels. -/
theorem stored_gate_subst_allLabels (hγ : Lights w e j₀ γ) (hs : s.Fits e e' j₀ w w') (C₁ : ℕ) :
    ∃ f : Fare, ∀ {L : Type} [Fintype L] [DecidableEq L] (ρ : M.G → Equiv.Perm L)
      (shear : Fin (n + 1) → Equiv.Perm L) (D : ℕ) {K : Type} [Field K] [NumberField K]
      (φ : K →+* qbar), (∀ i y j, (γ i y).coeff j ∈ Set.range φ) →
      (∀ j ∈ s.moved, ∀ a, (s.U j).coeff a ∈ Set.range φ) →
      ∀ (b : Option Nat.Primes → ℝ) (nn : ∀ p, 0 ≤ b p) (sm : Summable b),
        (∀ v : Emb qbar, f.2 v ≤ b v.base) →
        FullRows.Stored φ
          (paid (mint w' φ b nn sm) e' (s.ι j₀) (2 * (30 * n * ((C₁ + 1) * D)) + f.1))
          (gate HahnSeries.C ρ D (C₁ * D) shear
            fun i => substMarking s (γ i) ((hγ i).2.rooted s hs.kept)) := by
  obtain ⟨f, hf⟩ := stored_gate_allLabels (hγ.subst hs) C₁
  refine ⟨f, fun {L} _ _ ρ shear D K _ _ φ hφ hU b nn sm top =>
    hf ρ shear D φ (fun i y j => ?_) b nn sm top⟩
  exact RingHom.mem_range.mp (s.coeff_run_mem φ.range
    (fun a => RingHom.mem_range.mpr (hφ i y a))
    (fun j hj a => RingHom.mem_range.mpr (hU j hj a)) j)

/-- **The budget of the substituted gate keeping zero slopes, for all labels at once.** As
`stored_gate_subst_zero`, with one price `f` for every label type `L`, every action `ρ` and all
label permutations `shear` (`stored_gate_zero_allLabels`). -/
theorem stored_gate_subst_zero_allLabels (hγ : Lights w e j₀ γ) (hs : s.Fits e e' j₀ w w')
    (C₁ : ℕ) (T : Option Nat.Primes → Finset J')
    (hz : ∀ v : Emb qbar, ∀ j ∈ T v.base, w'.h v j = 0) (h₀ : ∀ p, s.ι j₀ ∉ T p) :
    ∃ f : Fare, ∀ {L : Type} [Fintype L] [DecidableEq L] (ρ : M.G → Equiv.Perm L)
      (shear : Fin (n + 1) → Equiv.Perm L) (D : ℕ) {K : Type} [Field K] [NumberField K]
      (φ : K →+* qbar), (∀ i y j, (γ i y).coeff j ∈ Set.range φ) →
      (∀ j ∈ s.moved, ∀ a, (s.U j).coeff a ∈ Set.range φ) →
      ∀ (b : Option Nat.Primes → ℝ) (nn : ∀ p, 0 ≤ b p) (sm : Summable b),
        (∀ v : Emb qbar, f.2 v ≤ b v.base) →
        FullRows.Stored φ
          (paidZero (mint w' φ b nn sm) e' (s.ι j₀) (2 * (30 * n * ((C₁ + 1) * D)) + f.1) T)
          (gate HahnSeries.C ρ D (C₁ * D) shear
            fun i => substMarking s (γ i) ((hγ i).2.rooted s hs.kept)) := by
  obtain ⟨f, hf⟩ := stored_gate_zero_allLabels (hγ.subst hs) C₁ T hz h₀
  refine ⟨f, fun {L} _ _ ρ shear D K _ _ φ hφ hU b nn sm top =>
    hf ρ shear D φ (fun i y j => ?_) b nn sm top⟩
  exact RingHom.mem_range.mp (s.coeff_run_mem φ.range
    (fun a => RingHom.mem_range.mpr (hφ i y a))
    (fun j hj a => RingHom.mem_range.mpr (hU j hj a)) j)

/-- **The budget of the substituted moving leaf gate.** If the markings at the vertices are
priced and the substitution fits, there is a price `f` independent of `D` such that, over every
number field `K` containing the coefficients of the markings and of the series `U j`, the gate of
the substituted markings is stored for the budget `paid (mint w' φ b …)`, with pole allowance
`2 · 30 n (C₁ + 1) D + f.1` in the image of the pole variable. -/
theorem stored_gate_subst (hγ : Lights w e j₀ γ) (hs : s.Fits e e' j₀ w w') (C₁ : ℕ) :
    ∃ f : Fare, ∀ (D : ℕ) {K : Type} [Field K] [NumberField K] (φ : K →+* qbar),
      (∀ i y j, (γ i y).coeff j ∈ Set.range φ) →
      (∀ j ∈ s.moved, ∀ a, (s.U j).coeff a ∈ Set.range φ) →
      ∀ (b : Option Nat.Primes → ℝ) (nn : ∀ p, 0 ≤ b p) (sm : Summable b),
        (∀ v : Emb qbar, f.2 v ≤ b v.base) →
        FullRows.Stored φ
          (paid (mint w' φ b nn sm) e' (s.ι j₀) (2 * (30 * n * ((C₁ + 1) * D)) + f.1))
          (gate HahnSeries.C ρ D (C₁ * D) shear
            fun i => substMarking s (γ i) ((hγ i).2.rooted s hs.kept)) := by
  obtain ⟨f, hf⟩ := stored_gate_subst_allLabels hγ hs C₁
  exact ⟨f, hf ρ shear⟩

/-- **The budget of the substituted gate, keeping zero slopes.** As `stored_gate_subst`, when
the slopes of `w'` vanish on slots `T v.base` that depend only on the place and never contain the
pole variable `s.ι j₀` (the slope `0` of `t` at the places over `p` allowed by `Subst.Fits.pays`):
the gate is stored for `paidZero (mint w' φ b …) … T`, which keeps these slopes `0` over `K`. -/
theorem stored_gate_subst_zero (hγ : Lights w e j₀ γ) (hs : s.Fits e e' j₀ w w') (C₁ : ℕ)
    (T : Option Nat.Primes → Finset J') (hz : ∀ v : Emb qbar, ∀ j ∈ T v.base, w'.h v j = 0)
    (h₀ : ∀ p, s.ι j₀ ∉ T p) :
    ∃ f : Fare, ∀ (D : ℕ) {K : Type} [Field K] [NumberField K] (φ : K →+* qbar),
      (∀ i y j, (γ i y).coeff j ∈ Set.range φ) →
      (∀ j ∈ s.moved, ∀ a, (s.U j).coeff a ∈ Set.range φ) →
      ∀ (b : Option Nat.Primes → ℝ) (nn : ∀ p, 0 ≤ b p) (sm : Summable b),
        (∀ v : Emb qbar, f.2 v ≤ b v.base) →
        FullRows.Stored φ
          (paidZero (mint w' φ b nn sm) e' (s.ι j₀) (2 * (30 * n * ((C₁ + 1) * D)) + f.1) T)
          (gate HahnSeries.C ρ D (C₁ * D) shear
            fun i => substMarking s (γ i) ((hγ i).2.rooted s hs.kept)) := by
  obtain ⟨f, hf⟩ := stored_gate_subst_zero_allLabels hγ hs C₁ T hz h₀
  exact ⟨f, hf ρ shear⟩

end Gate

end

end SectionConjecture.LogBound.MovingGates
