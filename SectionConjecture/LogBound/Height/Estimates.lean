import SectionConjecture.Inputs.Classical
import SectionConjecture.LogBound.Height.Combine

/-!
# Two height estimates on the arithmetic graph

Each estimate is uniform along the chosen sequence, for a fixed
projection and a fixed finite list of endomorphisms. The numerical
combination uses a sum of lengths, so no common polarization or
common choice of resolution is required in the two statements.
-/

open Filter SAV

namespace SectionConjecture.LogBound.Counterexample.Coordinates.Prepared

open AV Kummer Kummer.Two FixedField
open SectionConjecture.LogBound.Projection (Form integral)

attribute [local instance] completedAlgebra

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {w : Counterexample G U m y} {c : w.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  (d : c.Prepared u)

namespace CurveDegree

section Integral

variable {M : Type} [AddCommGroup M] {q : M → ℕ}

/-- Parallelogram identity for integral degrees, before taking square roots. -/
def Parallelogram (q : M → ℕ) : Prop :=
  ∀ x y, q (x + y) + q (x - y) = 2 * (q x + q y)

variable (h : Parallelogram q)

include h

private theorem at_zero : q 0 = 0 := by
  have e := h 0 0
  simp only [add_zero, sub_zero] at e
  omega

private theorem line_nat (x y : M) (m : ℕ) :
    (q (m • x + y) : ℤ) = (m : ℤ) ^ 2 * q x +
      m * ((q (x + y) : ℤ) - q x - q y) + q y := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring
  | more m ih ih' =>
    have e := h ((m + 1) • x + y) x
    rw [show (m + 1) • x + y + x = (m + 2) • x + y by
      rw [show m + 2 = m + 1 + 1 from rfl, succ_nsmul x (n := m + 1)]; abel,
      show (m + 1) • x + y - x = m • x + y by rw [succ_nsmul]; abel] at e
    have e' : (q ((m + 2) • x + y) : ℤ) + q (m • x + y) =
        2 * ((q ((m + 1) • x + y) : ℤ) + q x) := by exact_mod_cast e
    rw [ih, ih'] at e'
    push_cast at e' ⊢
    linarith

private theorem line (x y : M) (m : ℤ) :
    (q (m • x + y) : ℤ) = m ^ 2 * q x +
      m * ((q (x + y) : ℤ) - q x - q y) + q y := by
  cases m with
  | ofNat n => simpa using line_nat h x y n
  | negSucc n =>
    have hn : q (-x) = q x := by
      have e := h 0 x
      rw [zero_add, zero_sub, at_zero h] at e
      omega
    have e : (q (y + x) : ℤ) + q (y - x) = 2 * ((q y : ℤ) + q x) := by
      exact_mod_cast h y x
    have E := line_nat h (-x) y (n + 1)
    rw [hn, add_comm (-x), ← sub_eq_add_neg, show (q (y - x) : ℤ) =
      2 * ((q y : ℤ) + q x) - q (y + x) by omega, add_comm y x] at E
    rw [negSucc_zsmul, ← smul_neg, E, Int.negSucc_eq]
    push_cast
    ring

private theorem scale (x : M) (m : ℤ) : (q (m • x) : ℤ) = m ^ 2 * q x := by
  simpa [at_zero h] using line h x 0 m

private theorem plane (x y : M) (m n : ℤ) :
    0 ≤ m ^ 2 * q x + m * n * ((q (x + y) : ℤ) - q x - q y) + n ^ 2 * q y := by
  have e : (0 : ℤ) ≤ q (m • x + n • y) := by positivity
  rw [line h, add_comm x, line h y x, add_comm y x, scale h] at e
  linarith

-- Integrality lets us test the discriminant at two lattice vectors.
private theorem cauchy (x y : M) :
    ((q (x + y) : ℤ) - q x - q y) ^ 2 ≤ 4 * (q x : ℤ) * q y := by
  let a : ℤ := q x
  let b : ℤ := q y
  let c : ℤ := (q (x + y) : ℤ) - q x - q y
  by_cases hz : q x + q y = 0
  · have e := h x y
    rw [show q (x + y) = 0 by omega, show q x = 0 by omega, show q y = 0 by omega]
    simp
  have hp : 0 < a + b := by
    dsimp [a, b]
    exact_mod_cast Nat.pos_of_ne_zero hz
  apply le_of_mul_le_mul_left _ hp
  have e := add_nonneg (plane h x y c (-2 * a)) (plane h x y (-2 * b) c)
  dsimp [a, b, c] at e ⊢
  linarith

private theorem triangle (x y : M) :
    Real.sqrt (q (x + y)) ≤ Real.sqrt (q x) + Real.sqrt (q y) := by
  have hxy : ((q (x + y) : ℝ) - q x - q y) ^ 2 ≤ 4 * (q x : ℝ) * q y := by
    exact_mod_cast cauchy h x y
  have he : (q (x + y) : ℝ) - q x - q y ≤ 2 * Real.sqrt (q x) * Real.sqrt (q y) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    norm_num
    exact hxy
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith

private theorem sqrt_scale (x : M) (m : ℤ) :
    Real.sqrt (q (m • x)) = |(m : ℝ)| * Real.sqrt (q x) := by
  have e : (q (m • x) : ℝ) = (m : ℝ) ^ 2 * q x := by exact_mod_cast scale h x m
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

end Integral

variable {Γ M : Type} [Group Γ] [AddCommGroup M]

/-- Only the fixed subgroup is used to compute curve degrees. -/
def fixed (ρ : Γ →* AddMonoid.End M) : AddSubgroup M where
  carrier := {x | ∀ σ, ρ σ x = x}
  zero_mem' := fun _ => map_zero _
  add_mem' := by
    intro x y hx hy σ
    rw [map_add, hx σ, hy σ]
  neg_mem' := by
    intro x hx σ
    rw [map_neg, hx σ]

variable {ρ : Γ →* AddMonoid.End M}

/-- Extend the square root by zero away from the fixed subgroup. -/
private def root (q : fixed ρ → ℕ) (x : M) : ℝ := by
  classical
  exact if hx : x ∈ fixed ρ then Real.sqrt (q ⟨x, hx⟩) else 0

private theorem root_eq (q : fixed ρ → ℕ) (x : M) (hx : x ∈ fixed ρ) :
    root q x = Real.sqrt (q ⟨x, hx⟩) := by
  classical
  exact dite_eq_left hx

private def separates (q : fixed ρ → ℕ) (hq : Parallelogram q)
    {P : M → Prop} (hz : ∀ x, q x = 0 → P x.val) :
    Separates ρ (fun _ => True) P where
  val := root q
  zero := by
    rw [root_eq q _ (fixed ρ).zero_mem]
    change Real.sqrt (q 0) = 0
    simp [at_zero hq]
  nonneg x hx := by rw [root_eq q x hx]; exact Real.sqrt_nonneg _
  add x y hx hy := by
    rw [root_eq q _ ((fixed ρ).add_mem hx hy), root_eq q x hx, root_eq q y hy]
    exact triangle hq ⟨x, hx⟩ ⟨y, hy⟩
  scale x hx m := by
    rw [root_eq q _ ((fixed ρ).zsmul_mem hx m), root_eq q x hx]
    exact sqrt_scale hq ⟨x, hx⟩ m
  short x hx _ h := by
    rw [root_eq q x hx] at h
    apply hz ⟨x, hx⟩
    by_contra hn
    have hp : (1 : ℝ) ≤ q ⟨x, hx⟩ := by exact_mod_cast Nat.pos_of_ne_zero hn
    exact h.not_ge (by simpa using Real.sqrt_le_sqrt hp)

end CurveDegree

variable [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k]

open CurveDegree

/-- Degree of a scalar function on the curve obtained by leaving only
parameter i free. A constant on this curve gives an infinite extension,
whose natural finrank is zero. -/
def sliceDegree (π : Projector G p) (j : ℕ) (i : Fin d.model.centres.m)
    (z : ℂ_[p]) : ℕ :=
  let K := IntermediateField.adjoin π.F (d.model.centres.base '' {i}ᶜ)
  let E := IntermediateField.adjoin K {z}
  Module.finrank E (IntermediateField.adjoin E (d.arithmetic (π.model c) j : Set ℂ_[p]))

/-- Coordinates of an affine patch and the linear system used for testing poles. -/
structure DegreeChart (π : Projector G p) where
  C : AV.Chart π.A
  s : Finset C.R
  gen : Algebra.adjoin π.F (s : Set C.R) = ⊤

/-- Degrees tested by linear combinations of affine coordinates on one patch. -/
def tests (π : Projector G p) (j : ℕ) (i : Fin d.model.centres.m) (D : DegreeChart π)
    (g : D.C.R →ₐ[π.F] ℂ_[p]) : Set ℕ :=
  (fun r => d.sliceDegree π j i (g r)) '' (Submodule.span π.F (D.s : Set D.C.R) : Set D.C.R)

/-- The actual subgroup on which the degree is evaluated. -/
abbrev graphFixed (π : Projector G p) (j : ℕ) :=
  fixed (action π.A (d.arithmetic (π.model c) j))

/-- **Open.** Proposition 11.1 (`prop:kummer2`), `eq:qform6`, restriction to
curves. Use the affine patches of a symmetric very ample embedding. On
each parameter curve a generic linear combination has the full pole
divisor of the patch denominator. Pull back the square identity to this
curve. This step needs further decomposition. -/
theorem slice_charts (π : Projector G p) :
    ∃ V : Set (DegreeChart π),
      (∀ x : π.A.Point ℂ_[p], ∃ D ∈ V, ∃ g : D.C.R →ₐ[π.F] ℂ_[p], D.C.point g = x) ∧
      ∀ (j : ℕ) (i : Fin d.model.centres.m), ∃ q : d.graphFixed π j → ℕ,
        Parallelogram q ∧ ∀ D ∈ V, ∀ (g : D.C.R →ₐ[π.F] ℂ_[p]) (x : d.graphFixed π j),
          D.C.point g = x.val → IsGreatest (d.tests π j i D g) (q x) := by
  sorry

section

open IntermediateField

/-- Exchange a parameter for `z`. Otherwise the tuple with `z` prepended
would be algebraically independent over `F`. -/
private theorem exists_algebraic_parameter {F Ω ι : Type} [Field F] [Field Ω] [Algebra F Ω]
    (t : ι → Ω) {z : Ω} (hz : Transcendental F z)
    (ha : IsAlgebraic (adjoin F (Set.range t)) z) :
    ∃ i, IsAlgebraic (adjoin (adjoin F (t '' {i}ᶜ)) {z}) (t i) := by
  by_contra! h
  have hind : AlgebraicIndependent F (fun o : Option ι => o.elim z t) := by
    apply algebraicIndependent_of_set_of_finite {none}
    · rw [algebraicIndependent_singleton_iff (⟨none, rfl⟩ : ↥({none} : Set (Option ι)))]
      exact hz
    rintro s _ _ (_ | i) ho hi
    · exact (ho rfl).elim
    let K := adjoin F (t '' {i}ᶜ)
    let E := adjoin K {z}
    refine Transcendental.of_tower_top_of_subalgebra_le
      (B := (E.restrictScalars F).toSubalgebra) (Algebra.adjoin_le ?_) (h i)
    rintro _ ⟨_ | l, hl, rfl⟩
    · exact mem_adjoin_simple_self K z
    · have hli : l ≠ i := fun e => hi (e ▸ hl)
      exact E.algebraMap_mem ⟨t l, subset_adjoin F _ ⟨l, hli, rfl⟩⟩
  exact (AlgebraicIndependent.option_iff.mp hind).2 (isAlgebraic_adjoin_iff.mp ha)

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k] in
/-- Over any field over which the parameters are algebraic, the constants,
parameters and graph coordinates together generate a finite extension. -/
private theorem finite_adjoin_arithmetic (π : Projection G p) (j : ℕ)
    (E : IntermediateField π.F ℂ_[p]) (ht : ∀ i, IsAlgebraic E (d.model.centres.base i)) :
    FiniteDimensional E (adjoin E (d.arithmetic π j : Set ℂ_[p])) := by
  obtain ⟨s, hs⟩ : π.constants.FG := essFiniteType_iff.mp inferInstance
  rw [arithmetic, adjoin_adjoin_left, ← hs, ← adjoin_union, adjoin_adjoin_right]
  apply finiteDimensional_adjoin
  rintro x (hx | ⟨i, rfl⟩ | ⟨l, rfl⟩)
  · have hc : x ∈ π.constants := hs ▸ subset_adjoin π.F _ hx
    have ha := mem_algebraicClosure_iff.mp (le_algebraicClosure π.F _ π.constants hc)
    exact (ha.tower_top E).isIntegral
  · exact (ht i).isIntegral
  · have hx := d.model.centres.point_algebraic (algebraicClosure E ℂ_[p])
      (fun i => ⟨⟨_, mem_algebraicClosure_iff.mpr (ht i)⟩, rfl⟩) j l
    exact (hx.restrictScalars E).isIntegral

/-- Proposition 11.1 (`prop:kummer2`), `eq:qform6`, detecting constants on
the arithmetic graph. If `z` is transcendental, exchange makes the omitted
parameter algebraic over the other parameters and `z`. The graph then
has positive finite degree on that slice. -/
theorem constant_of_sliceDegree_zero (π : Projector G p) (j : ℕ) (z : ℂ_[p])
    (hz : z ∈ d.arithmetic (π.model c) j) (h : ∀ i, d.sliceDegree π j i z = 0) :
    z ∈ algebraicClosure π.F ℂ_[p] := by
  rw [mem_algebraicClosure_iff]
  by_contra htr
  let t := d.model.centres.base
  let L := d.arithmetic (π.model c) j
  let B := adjoin π.F (Set.range t)
  have ha : IsAlgebraic B z := by
    have : FiniteDimensional B (adjoin B (L : Set ℂ_[p])) :=
      d.finite_adjoin_arithmetic (π.model c) j B fun i =>
        isAlgebraic_algebraMap (⟨t i, subset_adjoin π.F _ ⟨i, rfl⟩⟩ : B)
    exact (isAlgebraic_adjoin_iff_isAlgebraic B ℂ_[p] (S := L)).mp
      (Algebra.IsAlgebraic.of_finite B (adjoin B (L : Set ℂ_[p]))) z hz
  obtain ⟨i, hi⟩ := exists_algebraic_parameter t htr ha
  let K := adjoin π.F (t '' {i}ᶜ)
  let E := adjoin K {z}
  have ht (l) : IsAlgebraic E (t l) := by
    by_cases hl : l = i
    · exact hl ▸ hi
    · exact isAlgebraic_algebraMap
        (⟨t l, E.algebraMap_mem ⟨t l, subset_adjoin π.F _ ⟨l, hl, rfl⟩⟩⟩ : E)
  have : FiniteDimensional E (adjoin E (L : Set ℂ_[p])) :=
    d.finite_adjoin_arithmetic (π.model c) j (E.restrictScalars π.F) ht
  exact (Module.finrank_pos (R := E) (M := adjoin E (L : Set ℂ_[p]))).ne' (h i)

end

section

open AlgebraicGeometry CategoryTheory PrimeSpectrum Topology

-- Plot.exists_formula chooses its own patch. Here the generator list is prescribed.
private theorem formula_on_chart {F R Ω : Type} [Field F] [CommRing R] [Field Ω]
    [Algebra F R] [Algebra F Ω] {A : AbVar F} (C : AV.Chart A) (s : Finset C.R)
    (x : A.Point R) (q₀ : R →ₐ[F] Ω) (h : ∃ g : C.R →ₐ[F] Ω, C.point g = A.map q₀ x) :
    ∃ (r : R) (b : s → R) (e : s → ℕ), q₀ r ≠ 0 ∧
      ∀ q : R →ₐ[F] Ω, q r ≠ 0 → ∃ g : C.R →ₐ[F] Ω, C.point g = A.map q x ∧
        ∀ a : s, g a = q (b a) / q (r ^ e a) := by
  let v := Additive.toMul x
  let z : PrimeSpectrum R := ⟨RingHom.ker q₀, RingHom.ker_isPrime q₀⟩
  have hm : v.left z ∈ Set.range C.inclusion.left := by
    obtain ⟨g, hg⟩ := h
    refine ⟨AV.Chart.support g, ?_⟩
    rw [← AV.Chart.point_image, hg]
    change v.left (PrimeSpectrum.comap q₀.toRingHom (default : PrimeSpectrum Ω)) = _
    rw [show (default : PrimeSpectrum Ω) = ⟨⊥, inferInstance⟩ from Subsingleton.elim _ _]
    rfl
  have ho : v.left ⁻¹' Set.range C.inclusion.left ∈ 𝓝 z :=
    (C.inclusion.left.isOpenEmbedding.isOpen_range.preimage v.left.continuous).mem_nhds hm
  obtain ⟨_, ⟨r, rfl⟩, hr, hsub⟩ := isTopologicalBasis_basic_opens.mem_nhds_iff.mp ho
  let l : R →ₐ[F] Localization.Away r := IsScalarTower.toAlgHom F R _
  have hd : Set.range (specMap l ≫ v).left ⊆ Set.range C.inclusion.left := by
    rintro _ ⟨u, rfl⟩
    apply hsub
    intro h
    change algebraMap R (Localization.Away r) r ∈ u.asIdeal at h
    exact u.isPrime.ne_top (u.asIdeal.eq_top_of_isUnit_mem h
      (IsLocalization.Away.algebraMap_isUnit _))
  obtain ⟨f, hf⟩ := lift_spec_patch C.inclusion (specMap l ≫ v) hd
  choose e b he using fun a : s => IsLocalization.Away.surj r (f a)
  refine ⟨r, b, e, (mem_basicOpen r z).mp hr, fun q hq => ?_⟩
  have hu : ∀ y : Submonoid.powers r, IsUnit (q y) := by
    rintro ⟨_, m, rfl⟩
    exact (map_pow q r m).symm ▸ (isUnit_iff_ne_zero.mpr hq).pow m
  let q' : Localization.Away r →ₐ[F] Ω := IsLocalization.liftAlgHom hu
  have hl : q'.comp l = q := by
    ext z
    exact IsLocalization.lift_eq (g := q.toRingHom) hu _
  refine ⟨q'.comp f, ?_, fun a => ?_⟩
  · change Additive.ofMul (specMap (q'.comp f) ≫ C.inclusion) =
      Additive.ofMul (specMap q ≫ v)
    rw [specMap_comp, Category.assoc, hf, ← Category.assoc, ← specMap_comp, hl]
  · have h : f a * l r ^ e a = l (b a) := he a
    rw [map_pow, eq_div_iff (pow_ne_zero _ hq), ← hl, AlgHom.comp_apply,
      AlgHom.comp_apply, AlgHom.comp_apply, ← map_pow, ← map_mul, h]

omit [IsAlgClosed k] in
private theorem projected_formula (π : Projector G p) (v : LogBound.Projection.ring π.A ℂ_[p])
    (D : DegreeChart π) (hD : ∃ g : D.C.R →ₐ[π.F] ℂ_[p],
      D.C.point g = v.val (π.point (w.chart.point ((completion k p).comp w.f)))) :
    ∃ (b r : D.s → w.chart.R), ∀ᶠ j in atTop,
      ∃ (q : w.chart.R →ₐ[k] ℂ_[p]) (g : D.C.R →ₐ[π.F] ℂ_[p]),
        (∀ a : c.s, q a = d.model.point j (.inl (.inl a))) ∧
        D.C.point g = v.val (d.projected (π.model c) j) ∧
        ∀ a : D.s, g a = q (b a) / q (r a) := by
  obtain ⟨f, hf⟩ := (show Represented v.val from v.property)
  let : Algebra π.F w.chart.R := Projector.base π w.chart
  let x : π.A.Point w.chart.R := Additive.ofMul (Additive.toMul (π.plot w.chart) ≫ f)
  have hx (q : w.chart.R →ₐ[k] ℂ_[p]) :
      π.A.map (π.restrict w.chart q) x = v.val (π.point (w.chart.point q)) := by
    rw [← π.apply_plot w.chart]
    apply Additive.toMul.injective
    refine Eq.trans ?_ (hf _).symm
    exact (Category.assoc (specMap (π.restrict w.chart q))
      (Additive.toMul (π.plot w.chart)) f).symm
  rw [← hx] at hD
  obtain ⟨r, b, e, hr, he⟩ := formula_on_chart D.C D.s x _ hD
  refine ⟨b, fun a => r ^ e a, ?_⟩
  filter_upwards [d.regular (r := r) hr] with j hj
  obtain ⟨q, hq, hne, ha⟩ := hj
  obtain ⟨g, hg, hb⟩ := he (π.restrict w.chart q) hne
  rw [hx, hq] at hg
  exact ⟨q, g, ha, hg, hb⟩

end

section

open IntermediateField

omit [IsAlgClosed k] in
private theorem sliceDegree_algebraic (π : Projector G p) (j : ℕ) (i : Fin d.model.centres.m)
    (z : ℂ_[p]) (hz : IsAlgebraic (adjoin π.F (d.model.centres.base '' {i}ᶜ)) z) :
    d.sliceDegree π j i z = 0 := by
  let K := adjoin π.F (d.model.centres.base '' {i}ᶜ)
  let E := adjoin K {z}
  let L := d.arithmetic (π.model c) j
  have ht : Transcendental K (d.model.centres.base i) :=
    transcendental_adjoin_iff.mpr ((d.model.centres.independent π.F).transcendental_adjoin
      (s := {i}ᶜ) (by simp))
  have hm : d.model.centres.base i ∈ L := by
    unfold L arithmetic
    rw [adjoin_adjoin_left]
    exact (show adjoin π.F _ ≤ _ from le_sup_right)
      (subset_adjoin π.F _ (.inl ⟨i, rfl⟩))
  by_contra hn
  have : FiniteDimensional E (adjoin E (L : Set ℂ_[p])) :=
    .of_finrank_pos (Nat.pos_of_ne_zero hn)
  have : FiniteDimensional K E := adjoin.finiteDimensional hz.isIntegral
  have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.of_finite K E
  have ha := (isAlgebraic_adjoin_iff_isAlgebraic E ℂ_[p] (S := L)).mp
    (Algebra.IsAlgebraic.of_finite E (adjoin E (L : Set ℂ_[p]))) _ hm
  exact ht (ha.restrictScalars K)

private theorem simple_degree_le {F E Ω : Type} [Field F] [Field E] [Field Ω]
    [Algebra F E] [Algebra F Ω] [Algebra E Ω] [IsScalarTower F E Ω]
    {z : Ω} (hz : IsAlgebraic F z) :
    Module.finrank E (adjoin E {z}) ≤ (minpoly F z).natDegree := by
  rw [adjoin.finrank (hz.tower_top E).isIntegral]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower F E z)
    ((minpoly.monic hz.isIntegral).map (algebraMap F E)).ne_zero).trans
      Polynomial.natDegree_map_le

omit [IsAlgClosed k] in
/-- **Open.** Proposition 11.1 (`prop:kummer2`), (11.2) `eq:qform6`.
On one parameter curve, work in the compositum of two finite extensions
of the arithmetic graph. Bound pole orders of sums and products there,
then account for the two degrees of pullback. This needs further decomposition. -/
theorem sliceDegree_add_mul_le (π : Projector G p) (j : ℕ) (i : Fin d.model.centres.m)
    (x y z : ℂ_[p]) (hx : IsAlgebraic (d.arithmetic (π.model c) j) x)
    (hy : IsAlgebraic (d.arithmetic (π.model c) j) y) (hz : z = x + y ∨ z = x * y) :
    let L := d.arithmetic (π.model c) j
    d.sliceDegree π j i z ≤ Module.finrank L (adjoin L {y}) * d.sliceDegree π j i x +
      Module.finrank L (adjoin L {x}) * d.sliceDegree π j i y := by
  sorry

omit [IsAlgClosed k] in
/-- **Open.** Proposition 11.1 (`prop:kummer2`), (11.2) `eq:qform6`.
Exchange a nonconstant source generator for the missing parameter in
its sheet relation, then adjoin the other roots. This needs further decomposition. -/
theorem generator_slice_bound (π : Projector G p) (a : c.s) :
    ∃ C : ℕ, ∀ j i, d.sliceDegree π j i (d.model.point j (.inl (.inl a))) ≤
      C * d.model.centres.family.H j ^
        Fintype.card (((c.s ⊕ c.t) ⊕ Fin n) ⊕ d.model.params) := by
  sorry

end

section

open IntermediateField

omit [IsAlgClosed k]

-- A fixed chart coefficient may lie outside the arithmetic graph.
private structure SliceBound (π : Projector G p) (j C : ℕ) (x : ℂ_[p]) : Prop where
  alg : IsAlgebraic (d.arithmetic (π.model c) j) x
  degree : Module.finrank (d.arithmetic (π.model c) j)
    (adjoin (d.arithmetic (π.model c) j) {x}) ≤ C
  poles : ∀ i, d.sliceDegree π j i x ≤ C * d.model.centres.family.H j ^
    Fintype.card (((c.s ⊕ c.t) ⊕ Fin n) ⊕ d.model.params)

namespace SliceBound

variable {d} {π : Projector G p} {j B C : ℕ} {x y z : ℂ_[p]}

private theorem combine (hx : d.SliceBound π j B x) (hy : d.SliceBound π j C y)
    (hz : z = x + y ∨ z = x * y) : d.SliceBound π j (2 * B * C) z := by
  let L := d.arithmetic (π.model c) j
  have : FiniteDimensional L (adjoin L {x}) := adjoin.finiteDimensional hx.alg.isIntegral
  have : FiniteDimensional L (adjoin L {y}) := adjoin.finiteDimensional hy.alg.isIntegral
  have h : z ∈ adjoin L {x} ⊔ adjoin L {y} := by
    let M := adjoin L {x} ⊔ adjoin L {y}
    have h₁ : x ∈ M := (le_sup_left : adjoin L {x} ≤ M) (mem_adjoin_simple_self L x)
    have h₂ : y ∈ M := (le_sup_right : adjoin L {y} ≤ M) (mem_adjoin_simple_self L y)
    rcases hz with rfl | rfl
    · exact M.add_mem h₁ h₂
    · exact M.mul_mem h₁ h₂
  constructor
  · rcases hz with rfl | rfl
    · exact hx.alg.add hy.alg
    · exact hx.alg.mul hy.alg
  · refine (finrank_le_of_le_right (adjoin_simple_le_iff.mpr h)).trans
      ((finrank_sup_le _ _).trans ((Nat.mul_le_mul hx.degree hy.degree).trans ?_))
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by decide)
  · intro i
    refine (d.sliceDegree_add_mul_le π j i x y z hx.alg hy.alg hz).trans
      ((Nat.add_le_add (Nat.mul_le_mul hy.degree (hx.poles i))
        (Nat.mul_le_mul hx.degree (hy.poles i))).trans ?_)
    exact le_of_eq (by ring)

private theorem inv (hx : d.SliceBound π j B x) : d.SliceBound π j B x⁻¹ := by
  have he (E : Type) [Field E] [Algebra E ℂ_[p]] : adjoin E {x⁻¹} = adjoin E {x} := by
    apply le_antisymm
    · exact adjoin_simple_le_iff.mpr (inv_mem (mem_adjoin_simple_self E x))
    · exact adjoin_simple_le_iff.mpr (by simpa using inv_mem (mem_adjoin_simple_self E x⁻¹))
  refine ⟨hx.alg.inv, ?_, fun i => ?_⟩
  · rw [he]; exact hx.degree
  · let K := adjoin π.F (d.model.centres.base '' {i}ᶜ)
    let δ (E : IntermediateField K ℂ_[p]) :=
      Module.finrank E (adjoin E (d.arithmetic (π.model c) j : Set ℂ_[p]))
    exact (congrArg δ (he K)).le.trans (hx.poles i)

private theorem scalar (a : π.F) : d.SliceBound π j 1 (algebraMap π.F ℂ_[p] a) := by
  let L := d.arithmetic (π.model c) j
  refine ⟨(isAlgebraic_algebraMap a).tower_top L, ?_, fun i => ?_⟩
  · exact (finrank_adjoin_simple_eq_one_iff.mpr
      (mem_bot.mpr ⟨algebraMap π.F L a, IsScalarTower.algebraMap_apply π.F L ℂ_[p] a |>.symm⟩)).le
  · rw [d.sliceDegree_algebraic π j i _ ((isAlgebraic_algebraMap a).tower_top _)]
    exact Nat.zero_le _

end SliceBound

private theorem regular_slice_bound (π : Projector G p) (r : w.chart.R) :
    ∃ B : ℕ, ∀ (j : ℕ) (q : w.chart.R →ₐ[k] ℂ_[p]),
      (∀ a : c.s, q a = d.model.point j (.inl (.inl a))) → d.SliceBound π j B (q r) := by
  have hr : r ∈ Algebra.adjoin k (c.s : Set w.chart.R) := by rw [c.gens]; trivial
  induction hr using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨B, hb⟩ := d.generator_slice_bound π ⟨a, ha⟩
    refine ⟨B + 1, fun j q hq => ?_⟩
    rw [hq ⟨a, ha⟩]
    let L := d.arithmetic (π.model c) j
    let b : L := ⟨_, d.coord_mem (π.model c) j (.inl (.inl ⟨a, ha⟩))⟩
    refine ⟨isAlgebraic_algebraMap b, ?_, fun i =>
      (hb j i).trans (Nat.mul_le_mul_right _ (Nat.le_succ B))⟩
    have he : Module.finrank L (adjoin L {(b : ℂ_[p])}) = 1 :=
      finrank_adjoin_simple_eq_one_iff.mpr (mem_bot.mpr ⟨b, rfl⟩)
    exact he.le.trans (Nat.succ_pos B)
  | algebraMap a =>
    have ha : IsAlgebraic ℚ (algebraMap k ℂ_[p] a) :=
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).algebraMap
    refine ⟨(minpoly π.F (algebraMap k ℂ_[p] a)).natDegree, fun j q _ => ?_⟩
    rw [AlgHom.commutes]
    have hf := ha.tower_top π.F
    exact ⟨hf.tower_top _, simple_degree_le hf, fun i => by
      rw [d.sliceDegree_algebraic π j i _ (hf.tower_top _)]
      exact Nat.zero_le _⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨B, hb⟩ := hx
    obtain ⟨C, hc⟩ := hy
    exact ⟨2 * B * C, fun j q h => (hb j q h).combine (hc j q h) (.inl (map_add q _ _))⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨B, hb⟩ := hx
    obtain ⟨C, hc⟩ := hy
    exact ⟨2 * B * C, fun j q h => (hb j q h).combine (hc j q h) (.inr (map_mul q _ _))⟩

private theorem linear_slice_bound (π : Projector G p) {ι : Type} (b r : ι → w.chart.R)
    (s : Finset ι) :
    ∃ B : ℕ, ∀ (j : ℕ) (q : w.chart.R →ₐ[k] ℂ_[p]),
      (∀ a : c.s, q a = d.model.point j (.inl (.inl a))) →
      ∀ f : ι → π.F, d.SliceBound π j B (∑ a ∈ s, algebraMap π.F ℂ_[p] (f a) *
        (q (b a) / q (r a))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, fun j _ _ _ => ?_⟩
    rw [Finset.sum_empty, ← map_zero (algebraMap π.F ℂ_[p])]
    exact SliceBound.scalar _
  | @insert a s ha ih =>
    obtain ⟨B, hb⟩ := d.regular_slice_bound π (b a)
    obtain ⟨C, hc⟩ := d.regular_slice_bound π (r a)
    obtain ⟨D, hd⟩ := ih
    refine ⟨2 * (2 * 1 * (2 * B * C)) * D, fun j q hq f => ?_⟩
    rw [Finset.sum_insert ha, div_eq_mul_inv]
    have h := (hb j q hq).combine (hc j q hq).inv (.inr rfl)
    exact ((SliceBound.scalar (f a)).combine h (.inr rfl)).combine (hd j q hq f) (.inl rfl)

end

/-- Proposition 11.1 (`prop:kummer2`), (11.2) `eq:qform6`, degree bound
for one fixed map in the prescribed affine patch. A principal neighborhood
gives fixed fractions, with a uniform bound for their linear span. -/
theorem projected_slice_bound (π : Projector G p) (v : LogBound.Projection.ring π.A ℂ_[p])
    (D : DegreeChart π) (hD : ∃ g : D.C.R →ₐ[π.F] ℂ_[p],
      D.C.point g = v.val (π.point (w.chart.point ((completion k p).comp w.f)))) :
    ∃ B : ℕ, ∀ᶠ j in atTop, ∃ g : D.C.R →ₐ[π.F] ℂ_[p],
      D.C.point g = v.val (d.projected (π.model c) j) ∧
      ∀ i, ∀ b ∈ d.tests π j i D g, b ≤ B * (d.model.centres.family.H j) ^
        Fintype.card (((c.s ⊕ c.t) ⊕ Fin n) ⊕ d.model.params) := by
  obtain ⟨b, r, he⟩ := d.projected_formula π v D hD
  obtain ⟨B, hb⟩ := d.linear_slice_bound π b r Finset.univ
  refine ⟨B, ?_⟩
  filter_upwards [he] with j hj
  obtain ⟨q, g, hq, hg, ha⟩ := hj
  refine ⟨g, hg, fun i => ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨f, rfl⟩ := Submodule.mem_span_finset'.mp hz
  have heq : g (∑ a : D.s, f a • a.val) =
      ∑ a : D.s, algebraMap π.F ℂ_[p] (f a) * (q (b a) / q (r a)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, ha]
  exact (congrArg (d.sliceDegree π j i) heq).le.trans ((hb j q hq f).poles i)

omit [IsAlgClosed k] in
/-- The chart values of a fixed point lie in the actual arithmetic field. -/
private theorem fixed_chart_mem (π : Projector G p) (j : ℕ) (D : DegreeChart π)
    (g : D.C.R →ₐ[π.F] ℂ_[p]) (hg : D.C.point g ∈ d.graphFixed π j) (r : D.C.R) :
    g r ∈ d.arithmetic (π.model c) j := by
  let L := d.arithmetic (π.model c) j
  apply (OAI.NumberTheory.Transcendence.Fields.fixed_iff_mem L (g r)).mp
  intro σ
  let τ := σ.restrictScalars π.F
  have ht : τ ∈ L.fixingSubgroup :=
    (L.mem_fixingSubgroup_iff τ).mpr fun z hz => σ.commutes ⟨z, hz⟩
  have he : π.A.map τ.toAlgHom (D.C.point g) = D.C.point g := hg ⟨τ, ht⟩
  rw [D.C.map_point] at he
  exact DFunLike.congr_fun (D.C.point_injective he) r

/-- Zero on all parameter curves forces descent to the algebraic constants. -/
private theorem constant_of_sum_zero (π : Projector G p) (j : ℕ)
    (q : Fin d.model.centres.m → d.graphFixed π j → ℕ)
    (x : d.graphFixed π j) (D : DegreeChart π) (g : D.C.R →ₐ[π.F] ℂ_[p])
    (hg : D.C.point g = x.val)
    (hq : ∀ i, IsGreatest (d.tests π j i D g) (q i x))
    (hz : ∑ i, q i x = 0) : Constant π x.val := by
  rw [← hg]
  apply AV.Chart.descend g D.gen
  intro r
  have hm : D.C.point g ∈ d.graphFixed π j := hg.symm ▸ x.property
  apply d.constant_of_sliceDegree_zero π j _ (d.fixed_chart_mem π j D g hm r)
  intro i
  have ht : d.sliceDegree π j i (g r) ∈ d.tests π j i D g :=
    ⟨r.val, Submodule.subset_span r.property, rfl⟩
  exact Nat.eq_zero_of_le_zero (((hq i).2 ht).trans
    ((Finset.single_le_sum (f := fun l => q l x) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans_eq hz))

/-- Bound the square root of the sum using one fixed dyadic overhead. -/
private theorem sqrt_sum_le {r H N B a : ℕ} (f : Fin r → ℕ)
    (hf : ∀ i, f i ≤ B * H ^ N) (ha : r * B ≤ 2 ^ a) :
    Real.sqrt (∑ i, f i : ℕ) ≤ (2 : ℝ) ^ ((H.log2 + 1) * N + a) := by
  have h : ∑ i, f i ≤ 2 ^ ((H.log2 + 1) * N + a) := by
    calc
      _ ≤ ∑ _i : Fin r, B * H ^ N := Finset.sum_le_sum fun i _ => hf i
      _ = r * B * H ^ N := by simp [mul_assoc]
      _ ≤ 2 ^ a * (2 ^ (H.log2 + 1)) ^ N :=
        Nat.mul_le_mul ha (Nat.pow_le_pow_left Nat.lt_log2_self.le _)
      _ = _ := by rw [← pow_mul, ← pow_add, Nat.add_comm a]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h' : (↑(∑ i, f i) : ℝ) ≤ 2 ^ ((H.log2 + 1) * N + a) := by exact_mod_cast h
  exact h'.trans (le_self_pow₀ (one_le_pow₀ one_le_two) (by decide))

/-- Proposition 11.1 (`prop:kummer2`), (11.2) `eq:qform6`, geometric
term. Sum the integral degrees on the parameter curves before taking
the square root. A nonconstant map has positive degree on some curve.
For a fixed endomorphism list only a constant exponent is added to
the subpower cost of the graph. -/
theorem geometric_weight (ci : ClassicalInputs) (π : Projector G p) :
    d.Weight π (fun _ => True) (Constant π) := by
  classical
  intro t v
  obtain ⟨V, cover, slices⟩ := d.slice_charts π
  choose D hD hbase using fun l => cover
    ((v l).val (π.point (w.chart.point ((completion k p).comp w.f))))
  choose B hb using fun l => d.projected_slice_bound π (v l) (D l) (hbase l)
  let C := ∑ l, B l
  let a := (d.model.centres.m * C).log2 + 1
  refine ⟨fun j => d.graphCost j + a, d.small_graphCost.add (d.smallIndex_const a), ?_⟩
  filter_upwards [eventually_all.mpr hb, π.model_descends d] with j hj hP
  choose q hq htest using slices j
  let Q : d.graphFixed π j → ℕ := fun x => ∑ i, q i x
  have hQ : Parallelogram Q := by
    intro x y
    unfold Q
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hq i x y
  have hz : ∀ x, Q x = 0 → Constant π x.val := by
    intro x hx
    obtain ⟨E, hE, g, hg⟩ := cover x.val
    exact d.constant_of_sum_zero π j q x E g hg (fun i => htest i E hE g x hg) hx
  refine ⟨separates Q hQ hz, fun l => ?_⟩
  let z := (v l).val (d.projected (π.model c) j)
  have hfix : z ∈ d.graphFixed π j := by
    obtain ⟨P, hP⟩ := hP
    intro σ
    dsimp only [z]
    rw [← hP]
    exact (LogBound.Projection.represented_commutes (v l).property σ.val _).trans
      (congrArg (v l).val (action_base _ _ P σ))
  obtain ⟨g, hg, hdeg⟩ := hj l
  change root Q z ≤ _
  rw [root_eq Q z hfix]
  apply sqrt_sum_le (fun i => q i ⟨z, hfix⟩) (B := C) _ Nat.lt_log2_self.le
  intro i
  have ht := htest i (D l) (hD l) g ⟨z, hfix⟩ hg
  exact (hdeg i _ ht.1).trans (Nat.mul_le_mul_right _
    (Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)))

/-- **Open.** Proposition 11.1 (`prop:kummer2`), (11.2)
`eq:qform6`, arithmetic term. Take the square root of the
canonical height after specialization at a lift of the low-height
point. Normalize by Masser's lower bound for nontorsion constants.
A degree bound is needed only on the field of constants. -/
theorem arithmetic_weight (ci : ClassicalInputs) (π : Projector G p) :
    d.Weight π (Constant π) Kummer.torsion := by
  sorry

theorem heights (ci : ClassicalInputs) : d.Heights :=
  d.heights_of_each fun π => d.height_at_of_weights ci.logarithm.integral π
    (d.geometric_weight ci π) (d.arithmetic_weight ci π)

end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared
