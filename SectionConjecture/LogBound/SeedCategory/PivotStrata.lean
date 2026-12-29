import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.ModuleFlag

/-!
# Doubt 2: `sp` after `map` on finitely many pivot strata

Part of #2721 (oai-miner's review, comment 8107064145, section 2). The first Lean test of the
corrected induction predicate P2: Laurent flags are carried, `sp` is applied after `map`, and the
specialization of the coefficients is arbitrary (no generic open set is chosen for all
parameters). Statements agreed with oai-miner by chit before the proofs.

Setting: a commutative ring `R` of coefficients (later: finite type over the base, with the slope
and point parameters as a tuple of coordinates), a central map `f` with coefficients in `R`, and
a column representation `C` over `R⟦X⟧` of one step of a Laurent flag (after clearing a common
shift). Put `A = f * C`. A specialization is a ring map `φ : R →+* L` into a field.

* `coeff_mem_span_initial` (N): over a noetherian ring, finitely many coefficients generate the
  ideal of all coefficients of a family of power series. `coeff_mem_span_initial_self` (N₁): for
  finitely many series one bound works for each series separately, and then
  `map_eq_zero_of_coeff_le` (vanishing after any specialization is decided by the coefficients up
  to the bound) and `map_eq_zero_iff_coeff_le` (N′).
* `OnStratum A φ k ν I J`: after `φ`, the `(k+1)`-minors of `A` vanish, the `k`-minors have order
  at least `ν`, and the minor on rows `I` and columns `J` has order exactly `ν`.
  `OnStratum.size`: then `k ≤ min (card m) (card r)`.
* `exists_stratum` (C): there is one bound `N` such that every specialization lies on some
  stratum, and lying on a stratum is equivalent to the literal finite list of tests `Tests N`
  (`k ≤ min (card m) (card r)`, `ν ≤ N`, coefficients up to `N` of the finitely many
  `(k+1)`-minors, coefficients below `ν` of the `k`-minors, one pivot coefficient). Strata may
  overlap (no tie-break on pivots is imposed), so this is a finite cover, not a partition.
* `sp_map_step` (S): on a stratum, `sp` of the image of the step under `castL (f.map φ)` is the
  span of the pivot vectors `pivotVec`: the leading Cramer ratios `minor(I[t ← a], J) / minor(I, J)`
  in degree `ν`. `k = 0` is included: then `ν = 0` and the span is `⊥`. The core is
  `sp_eq_span_pivotVec` (any step spanned by the columns of `spec φ A`); with `B = A_J · A_{IJ}⁻¹`,
  whose entries are the Cramer ratios (order `≥ 0` by minimality of `ν`), the vanishing
  `(k+1)`-minors give `v = B · v_I` on the step (Schur complement), so the lattice part of the step
  is `B · L⟦X⟧^k` and `sp` is spanned by the columns of `B(0)`.
* Section `Regression`: oai-miner's example `(1, c - y, X)` projected to the last two
  coordinates, with both strata (`c ≠ y`: `sp = span (1, 0)`; `c = y`: `sp = span (0, 1)`).

Not here: one finite tree with chosen slope parameters over the generic field, spread along the
stratum it lands in (a separate target); the full predicate P2 (`X.Still`, costs, `GoodMap`).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.Pivot

open PowerSeries
open scoped LaurentSeries
open _root_.OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

variable {R : Type} [CommRing R]

/-- **(N)** Over a noetherian ring, the coefficients of order at most `N` of a family of power
series generate all coefficients, for some `N`. -/
theorem coeff_mem_span_initial [IsNoetherianRing R] {ι : Type} (f : ι → R⟦X⟧) :
    ∃ N : ℕ, ∀ i k, coeff k (f i) ∈ Ideal.span {a | ∃ i' j, j ≤ N ∧ coeff j (f i') = a} := by
  let I : ℕ →o Ideal R :=
    ⟨fun N => Ideal.span {a | ∃ i' j, j ≤ N ∧ coeff j (f i') = a}, fun N N' h =>
      Ideal.span_mono fun _ ⟨i', j, hj, e⟩ => ⟨i', j, hj.trans h, e⟩⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) I
  refine ⟨N, fun i k => ?_⟩
  have h : coeff k (f i) ∈ I (max N k) := Ideal.subset_span ⟨i, k, le_max_right _ _, rfl⟩
  rwa [← hN _ (le_max_left _ _)] at h

/-- **(N₁)** For finitely many power series over a noetherian ring, one bound `N` works for each
series separately. -/
theorem coeff_mem_span_initial_self [IsNoetherianRing R] {ι : Type} [Finite ι]
    (f : ι → R⟦X⟧) :
    ∃ N : ℕ, ∀ i k, coeff k (f i) ∈ Ideal.span {a | ∃ j, j ≤ N ∧ coeff j (f i) = a} := by
  choose N hN using fun i => coeff_mem_span_initial (fun _ : Unit => f i)
  obtain ⟨M, hM⟩ := (Set.finite_range N).bddAbove
  refine ⟨M, fun i k => Ideal.span_mono ?_ ((hN i) () k)⟩
  rintro _ ⟨_, j, hj, rfl⟩
  exact ⟨j, hj.trans (hM ⟨i, rfl⟩), rfl⟩

/-- If the coefficients up to `N` of `f` generate all its coefficients, then `f` vanishes after a
specialization exactly when its coefficients up to `N` do. -/
theorem map_eq_zero_of_coeff_le {N : ℕ} {f : R⟦X⟧}
    (hf : ∀ k, coeff k f ∈ Ideal.span {a | ∃ j, j ≤ N ∧ coeff j f = a})
    {L : Type} [CommRing L] (φ : R →+* L) :
    PowerSeries.map φ f = 0 ↔ ∀ j ≤ N, φ (coeff j f) = 0 := by
  constructor
  · intro h j _
    rw [← coeff_map, h, map_zero]
  · intro h
    ext k
    rw [coeff_map, map_zero]
    have hle : Ideal.span {a | ∃ j, j ≤ N ∧ coeff j f = a} ≤ RingHom.ker φ :=
      Ideal.span_le.mpr (by rintro _ ⟨j, hj, rfl⟩; exact h j hj)
    exact RingHom.mem_ker.mp (hle (hf k))

/-- **(N′)** Over a noetherian ring, vanishing of finitely many power series after any
specialization is decided by their coefficients up to one bound `N`. -/
theorem map_eq_zero_iff_coeff_le [IsNoetherianRing R] {ι : Type} [Finite ι] (f : ι → R⟦X⟧) :
    ∃ N : ℕ, ∀ {L : Type} [CommRing L] (φ : R →+* L),
      (∀ i, PowerSeries.map φ (f i) = 0) ↔ ∀ i, ∀ j ≤ N, φ (coeff j (f i)) = 0 := by
  obtain ⟨N, hN⟩ := coeff_mem_span_initial_self f
  exact ⟨N, fun φ => forall_congr' fun i => map_eq_zero_of_coeff_le (hN i) φ⟩

variable {m r : Type}

/-- The minor of `A` on rows `I` and columns `J` (repeated indices give `0`). -/
def minor {S : Type} [CommRing S] (A : Matrix m r S) {k : ℕ} (I : Fin k → m) (J : Fin k → r) :
    S :=
  (A.submatrix I J).det

/-- Specialize the coefficients along `φ`, then pass to the Laurent field. -/
def spec {L : Type} [Field L] (φ : R →+* L) (A : Matrix m r R⟦X⟧) : Matrix m r L⸨X⸩ :=
  A.map fun s => ((PowerSeries.map φ s : L⟦X⟧) : L⸨X⸩)

/-- The stratum `(k, ν, I, J)` contains `φ`: after `φ` the `(k+1)`-minors of `A` vanish, the
`k`-minors have order at least `ν`, and the minor on rows `I` and columns `J` has order `ν`. -/
structure OnStratum {L : Type} [Field L] (A : Matrix m r R⟦X⟧) (φ : R →+* L) (k ν : ℕ)
    (I : Fin k → m) (J : Fin k → r) : Prop where
  rank : ∀ (I' : Fin (k + 1) → m) (J' : Fin (k + 1) → r), PowerSeries.map φ (minor A I' J') = 0
  low : ∀ (I' : Fin k → m) (J' : Fin k → r), ∀ j < ν, φ (coeff j (minor A I' J')) = 0
  pivot : φ (coeff ν (minor A I J)) ≠ 0

/-- The pivot vectors: leading Cramer ratios, row `I t` replaced by row `a`. -/
def pivotVec {L : Type} [Field L] (A : Matrix m r R⟦X⟧) (φ : R →+* L) {k : ℕ} (ν : ℕ)
    (I : Fin k → m) (J : Fin k → r) (t : Fin k) : m → L := fun a =>
  φ (coeff ν (minor A (Function.update I t a) J)) / φ (coeff ν (minor A I J))

section Minors

variable {S T : Type} [CommRing S] [CommRing T]

/-- Ring maps commute with minors. -/
theorem map_minor (ψ : S →+* T) (A : Matrix m r S) {k : ℕ} (I : Fin k → m) (J : Fin k → r) :
    ψ (minor A I J) = minor (A.map ψ) I J := by
  rw [minor, minor, RingHom.map_det]
  rfl

/-- A minor with a repeated row is zero. -/
theorem minor_eq_zero_of_not_injective_rows (A : Matrix m r S) {k : ℕ} {I : Fin k → m}
    (J : Fin k → r) (h : ¬ Function.Injective I) : minor A I J = 0 := by
  simp only [Function.Injective, not_forall] at h
  obtain ⟨s, t, hst, hne⟩ := h
  exact Matrix.det_zero_of_row_eq hne (funext fun j => by simp [hst])

/-- A minor with a repeated column is zero. -/
theorem minor_eq_zero_of_not_injective_cols (A : Matrix m r S) {k : ℕ} (I : Fin k → m)
    {J : Fin k → r} (h : ¬ Function.Injective J) : minor A I J = 0 := by
  simp only [Function.Injective, not_forall] at h
  obtain ⟨s, t, hst, hne⟩ := h
  exact Matrix.det_zero_of_column_eq hne (fun i => by simp [hst])

/-- A nonzero `k`-minor needs `k ≤ min (card m) (card r)`. -/
theorem size_le_of_minor_ne_zero [Fintype m] [Fintype r] (A : Matrix m r S) {k : ℕ}
    {I : Fin k → m} {J : Fin k → r}
    (h : minor A I J ≠ 0) : k ≤ min (Fintype.card m) (Fintype.card r) := by
  have hI : Function.Injective I := by
    by_contra hI; exact h (minor_eq_zero_of_not_injective_rows A J hI)
  have hJ : Function.Injective J := by
    by_contra hJ; exact h (minor_eq_zero_of_not_injective_cols A I hJ)
  have h1 := Fintype.card_le_of_injective I hI
  have h2 := Fintype.card_le_of_injective J hJ
  simp only [Fintype.card_fin] at h1 h2
  exact le_min h1 h2

/-- A `1 × 1` minor is an entry. -/
theorem minor_one {S : Type} [CommRing S] (A : Matrix m r S) (I : Fin 1 → m) (J : Fin 1 → r) :
    minor A I J = A (I 0) (J 0) := by
  simp [minor]

end Minors

/-- Specialization commutes with the central map. -/
theorem spec_mul {L : Type} [Field L] (φ : R →+* L) {n : Type} [Fintype n] (f : Matrix m n R)
    (C : Matrix n r R⟦X⟧) :
    spec φ (f.map (algebraMap R R⟦X⟧) * C) = castL (f.map φ) * spec φ C := by
  let Ψ : R⟦X⟧ →+* L⸨X⸩ := (algebraMap L⟦X⟧ L⸨X⸩).comp (PowerSeries.map φ)
  change (f.map (algebraMap R R⟦X⟧) * C).map Ψ = castL (f.map φ) * C.map Ψ
  rw [Matrix.map_mul]
  congr 1
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.map_apply, castL, Ψ, RingHom.comp_apply]
  rw [IsScalarTower.algebraMap_apply L L⟦X⟧ L⸨X⸩]
  congr 1
  simp

/-- **Pivot formula.** If one step of a Laurent flag is the column span of `spec φ A` and `φ` lies
on the stratum `(k, ν, I, J)` of `A`, then `sp` of that step is the span of the pivot vectors. -/
theorem sp_eq_span_pivotVec {L : Type} [Field L] (A : Matrix m r R⟦X⟧) (φ : R →+* L)
    (G : ModuleFlag L⸨X⸩ m) (i : ℤ)
    (hG : G i = Submodule.span L⸨X⸩ (Set.range fun t a => spec φ A a t))
    {k ν : ℕ} {I : Fin k → m} {J : Fin k → r} (hS : OnStratum A φ k ν I J) :
    G.sp i = Submodule.span L (Set.range (pivotVec A φ ν I J)) := by
  classical
  set ι := algebraMap L⟦X⟧ L⸨X⸩ with hι
  have ιinj : Function.Injective ι := HahnSeries.ofPowerSeries_injective
  set Aφ := A.map (PowerSeries.map φ) with hAφ
  set Ā := Aφ.map ι with hĀ
  set V := Submodule.span L⸨X⸩ (Set.range fun t a => spec φ A a t) with hVdef
  have mφ : ∀ {s : ℕ} (I' : Fin s → m) (J' : Fin s → r),
      PowerSeries.map φ (minor A I' J') = minor Aφ I' J' := fun I' J' => map_minor _ A I' J'
  have mι : ∀ {s : ℕ} (I' : Fin s → m) (J' : Fin s → r),
      ι (minor Aφ I' J') = minor Ā I' J' := fun I' J' => map_minor _ Aφ I' J'
  have cφ : ∀ {s : ℕ} (I' : Fin s → m) (J' : Fin s → r) (j : ℕ),
      φ (coeff j (minor A I' J')) = coeff j (minor Aφ I' J') := fun I' J' j => by
    rw [← mφ, coeff_map]
  have rank : ∀ (I' : Fin (k + 1) → m) (J' : Fin (k + 1) → r), minor Ā I' J' = 0 :=
    fun I' J' => by rw [← mι, ← mφ, hS.rank, map_zero]
  have low : ∀ (I' : Fin k → m) (J' : Fin k → r), (X : L⟦X⟧) ^ ν ∣ minor Aφ I' J' :=
    fun I' J' => X_pow_dvd_iff.mpr fun j hj => by rw [← cφ]; exact hS.low I' J' j hj
  set D := minor Aφ I J with hD
  have hDν : coeff ν D ≠ 0 := by rw [hD, ← cφ]; exact hS.pivot
  obtain ⟨U, hU⟩ := low I J
  have coeffν : ∀ g : L⟦X⟧, coeff ν ((X : L⟦X⟧) ^ ν * g) = constantCoeff g := fun g => by
    rw [mul_comm]
    simpa [coeff_zero_eq_constantCoeff_apply] using coeff_mul_X_pow g ν 0
  have hU0 : constantCoeff U ≠ 0 := by rw [← coeffν, ← hU]; exact hDν
  choose γ hγ using fun (a : m) (t : Fin k) => low (Function.update I t a) J
  let B : Matrix m (Fin k) L⟦X⟧ := Matrix.of fun a t => γ a t * U⁻¹
  set M := Ā.submatrix I J with hM
  have hdetM : M.det = ι D := (mι I J).symm
  have hXν : ι ((X : L⟦X⟧) ^ ν) ≠ 0 := by
    rw [map_ne_zero_iff _ ιinj]; exact pow_ne_zero _ X_ne_zero
  have hιU : ι U ≠ 0 := by
    rw [map_ne_zero_iff _ ιinj]; intro h; exact hU0 (by rw [h, map_zero])
  have hdet0 : M.det ≠ 0 := by rw [hdetM, hD, hU, map_mul]; exact mul_ne_zero hXν hιU
  have cramer : ∀ a t, (Ā.submatrix id J * M.adjugate) a t =
      ι (minor Aφ (Function.update I t a) J) := by
    intro a t
    rw [mι]
    have hrow : Ā.submatrix (Function.update I t a) J = M.updateRow t (fun u => Ā a (J u)) := by
      ext s u
      by_cases h : s = t
      · subst h; simp [M]
      · simp [M, Matrix.updateRow_ne h, Function.update_of_ne h]
    rw [minor, hrow, ← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
      ← Matrix.adjugate_transpose]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hUU : ι U * ι U⁻¹ = 1 := by rw [← map_mul, PowerSeries.mul_inv_cancel _ hU0, map_one]
  have hB : B.map ι = Ā.submatrix id J * M⁻¹ := by
    refine Matrix.ext fun a t => ?_
    rw [Matrix.inv_def, Matrix.mul_smul, Matrix.smul_apply, cramer, hγ a t, Ring.inverse_eq_inv,
      hdetM, hD, hU]
    simp only [Matrix.map_apply, B, Matrix.of_apply, map_mul, smul_eq_mul]
    rw [show ι U⁻¹ = (ι U)⁻¹ from eq_inv_of_mul_eq_one_right hUU]
    field_simp
  have schur : ∀ a t', Ā a t' = ∑ s, (B.map ι) a s * Ā (I s) t' := by
    intro a t'
    let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
    let I' : Fin (k + 1) → m := fun x => Sum.elim I (fun _ => a) (e.symm x)
    let J' : Fin (k + 1) → r := fun x => Sum.elim J (fun _ => t') (e.symm x)
    have h0 := rank I' J'
    have hblk : (Ā.submatrix I' J').submatrix e e = Matrix.fromBlocks M
        (Matrix.of fun s (_ : Fin 1) => Ā (I s) t') (Matrix.of fun (_ : Fin 1) u => Ā a (J u))
        (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => Ā a t') := by
      ext (s | s) (u | u) <;> simp [I', J', M]
    rw [minor, ← Matrix.det_submatrix_equiv_self e, hblk] at h0
    have : Invertible M := M.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hdet0)
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, Matrix.det_fin_one] at h0
    have h1 := (mul_eq_zero.mp h0).resolve_left hdet0
    rw [hB]
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, sub_eq_zero] at h1
    rw [h1]
    simp [Matrix.mul_apply]
  have hcol : ∀ t, (fun a => (B.map ι) a t) ∈ V := by
    intro t
    have : (fun a => (B.map ι) a t) = ∑ u, M⁻¹ u t • (fun a => Ā a (J u)) := by
      rw [hB]; funext a; simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun u _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨J u, rfl⟩)
  have hV : ∀ v ∈ V, v = Matrix.mulVec (B.map ι) (fun s => v (I s)) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t', rfl⟩ := hx
      funext a
      simp only [Matrix.mulVec, dotProduct]
      exact schur a t'
    | zero => exact (Matrix.mulVec_zero (B.map ι)).symm
    | add x y _ _ hx hy =>
      calc x + y = Matrix.mulVec (B.map ι) (fun s => x (I s)) +
            Matrix.mulVec (B.map ι) (fun s => y (I s)) := by rw [← hx, ← hy]
        _ = Matrix.mulVec (B.map ι) (fun s => (x + y) (I s)) := by rw [← Matrix.mulVec_add]; rfl
    | smul c x _ hx =>
      rw [show (fun s => (c • x) (I s)) = c • (fun s => x (I s)) from rfl, Matrix.mulVec_smul,
        ← hx]
  have pv : ∀ t a, pivotVec A φ ν I J t a = constantCoeff (B a t) := by
    intro t a
    simp only [pivotVec, B, Matrix.of_apply, map_mul, PowerSeries.constantCoeff_inv]
    rw [cφ, cφ, hγ a t, hU, coeffν, coeffν, div_eq_mul_inv]
  show ((((G i).restrictScalars L⟦X⟧).comap latticeCoord).restrictScalars L).map centerCoord = _
  rw [hG]
  apply le_antisymm
  · rintro _ ⟨w, hw, rfl⟩
    have hw' : (fun a => ι (w a)) ∈ V := hw
    have hwB : w = Matrix.mulVec B (fun s => w (I s)) := by
      funext a
      apply ιinj
      have := congrFun (hV _ hw') a
      rw [this]
      simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
    have hc : centerCoord w = ∑ s, constantCoeff (w (I s)) • pivotVec A φ ν I J s := by
      conv_lhs => rw [hwB]
      funext a
      simp [centerCoord, Matrix.mulVec, dotProduct, map_sum, pv, mul_comm]
    rw [hc]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    refine ⟨fun a => B a t, hcol t, ?_⟩
    funext a
    simp [centerCoord, pv]

/-- **(S)** One filtration step of `map → sp` on a stratum, under an arbitrary specialization:
the specialization of the image of the step is spanned by the pivot vectors. -/
theorem sp_map_step {L : Type} [Field L] (φ : R →+* L) {n : Type} [Fintype n]
    (f : Matrix m n R) (C : Matrix n r R⟦X⟧) (F : ModuleFlag L⸨X⸩ n) (i : ℤ)
    (hF : F i = Submodule.span L⸨X⸩ (Set.range fun t a => spec φ C a t))
    {k ν : ℕ} {I : Fin k → m} {J : Fin k → r}
    (hS : OnStratum (f.map (algebraMap R R⟦X⟧) * C) φ k ν I J) :
    (ModuleFlag.map (castL (f.map φ)) F).sp i =
      Submodule.span L (Set.range (pivotVec (f.map (algebraMap R R⟦X⟧) * C) φ ν I J)) := by
  refine sp_eq_span_pivotVec _ φ _ i ?_ hS
  change (F i).map (castL (f.map φ)).mulVecLin = _
  rw [hF, Submodule.map_span, ← Set.range_comp, spec_mul]
  congr 1

variable [Fintype m] [Fintype r]

/-- The literal finite list of tests for the stratum `(k, ν, I, J)` with the bound `N`. -/
structure Tests {L : Type} [Field L] (N : ℕ) (A : Matrix m r R⟦X⟧) (φ : R →+* L) (k ν : ℕ)
    (I : Fin k → m) (J : Fin k → r) : Prop where
  size : k ≤ min (Fintype.card m) (Fintype.card r)
  order : ν ≤ N
  rank : ∀ (I' : Fin (k + 1) → m) (J' : Fin (k + 1) → r), ∀ j ≤ N,
    φ (coeff j (minor A I' J')) = 0
  low : ∀ (I' : Fin k → m) (J' : Fin k → r), ∀ j < ν, φ (coeff j (minor A I' J')) = 0
  pivot : φ (coeff ν (minor A I J)) ≠ 0

/-- On a stratum, `k ≤ min (card m) (card r)` (the pivot minor is nonzero after `φ`). -/
theorem OnStratum.size {L : Type} [Field L] {A : Matrix m r R⟦X⟧} {φ : R →+* L} {k ν : ℕ}
    {I : Fin k → m} {J : Fin k → r} (h : OnStratum A φ k ν I J) :
    k ≤ min (Fintype.card m) (Fintype.card r) :=
  size_le_of_minor_ne_zero A (I := I) (J := J) fun e => h.pivot (by rw [e, map_zero, map_zero])

/-- **(C)** One bound `N` such that every specialization lies on some stratum, and lying on a
stratum is equivalent to the literal finite list of tests `Tests N`. -/
theorem exists_stratum [IsNoetherianRing R] (A : Matrix m r R⟦X⟧) :
    ∃ N : ℕ, ∀ {L : Type} [Field L] (φ : R →+* L),
      (∃ (k ν : ℕ) (I : Fin k → m) (J : Fin k → r), OnStratum A φ k ν I J) ∧
      ∀ (k ν : ℕ) (I : Fin k → m) (J : Fin k → r),
        OnStratum A φ k ν I J ↔ Tests N A φ k ν I J := by
  set B := min (Fintype.card m) (Fintype.card r)
  obtain ⟨N, hN⟩ := coeff_mem_span_initial_self
    (fun x : Σ s : Fin (B + 2), (Fin s → m) × (Fin s → r) => minor A x.2.1 x.2.2)
  have van : ∀ s, s ≤ B + 1 → ∀ (I' : Fin s → m) (J' : Fin s → r) {L : Type} [CommRing L]
      (φ : R →+* L), PowerSeries.map φ (minor A I' J') = 0 ↔
        ∀ j ≤ N, φ (coeff j (minor A I' J')) = 0 :=
    fun s hs I' J' _ _ φ => map_eq_zero_of_coeff_le (hN ⟨⟨s, by omega⟩, I', J'⟩) φ
  refine ⟨N, fun {L} _ φ => ⟨?_, fun k ν I J => ⟨fun h => ?_, fun h => ?_⟩⟩⟩
  · classical
    let P : ℕ → Prop := fun k =>
      ∃ (I : Fin k → m) (J : Fin k → r), PowerSeries.map φ (minor A I J) ≠ 0
    have P0 : P 0 := ⟨Fin.elim0, Fin.elim0, by simp [minor]⟩
    have Psize : ∀ k, P k → k ≤ B := by
      rintro k ⟨I, J, h⟩
      exact size_le_of_minor_ne_zero A (I := I) (J := J) fun e => h (by rw [e, map_zero])
    set k := Nat.findGreatest P B
    have hk : P k := Nat.findGreatest_spec (Nat.zero_le B) P0
    have hk1 : ¬ P (k + 1) := by
      intro h
      exact Nat.findGreatest_is_greatest (lt_add_one _) (Psize _ h) h
    obtain ⟨I₀, J₀, h₀⟩ := hk
    have hkB : k ≤ B := Psize k ⟨I₀, J₀, h₀⟩
    have hQ : ∃ ν, ∃ (I : Fin k → m) (J : Fin k → r), φ (coeff ν (minor A I J)) ≠ 0 := by
      by_contra hne
      push Not at hne
      exact h₀ ((van k (by omega) I₀ J₀ φ).mpr fun j _ => hne j I₀ J₀)
    obtain ⟨I, J, hp⟩ := Nat.find_spec hQ
    refine ⟨k, Nat.find hQ, I, J, ⟨fun I' J' => ?_, fun I' J' j hj => ?_, hp⟩⟩
    · by_contra hne
      exact hk1 ⟨I', J', hne⟩
    · by_contra hne
      exact Nat.find_min hQ hj ⟨I', J', hne⟩
  · have hs := h.size
    have hp := h.pivot
    refine ⟨hs, ?_, fun I' J' => (van (k + 1) (by omega) I' J' φ).mp (h.rank I' J'), h.low,
      hp⟩
    by_contra hν
    push Not at hν
    have hne : PowerSeries.map φ (minor A I J) ≠ 0 := fun e => hp (by rw [← coeff_map, e,
      map_zero])
    rw [ne_eq, van k (by omega) I J φ] at hne
    push Not at hne
    obtain ⟨j, hj, hj0⟩ := hne
    exact hj0 (h.low I J j (by omega))
  · exact ⟨fun I' J' => (van (k + 1) (by have := h.size; omega) I' J' φ).mpr (h.rank I' J'),
      h.low, h.pivot⟩

section Regression

/-! oai-miner's regression example. Over `R = ℚ[y, c]` take the column `(1, c - y, X)` and project
to the last two coordinates: the image is the line spanned by `(c - y, X)` over Laurent series.
Off `c = y` the specialization lies on the stratum `(1, 0, ![0], ![0])` and `sp` is spanned by
`(1, 0)`; on `c = y` it lies on `(1, 1, ![1], ![0])` and `sp` is spanned by `(0, 1)`. The stratum
is cut out by the identity `c = y`; no specialization is excluded. -/

/-- The coefficient ring `ℚ[y, c]` (`y = X 0`, `c = X 1`). -/
abbrev RegRing := MvPolynomial (Fin 2) ℚ

/-- The column `(1, c - y, X)`. -/
def regColumn : Matrix (Fin 3) (Fin 1) RegRing⟦X⟧ :=
  Matrix.of ![![1], ![algebraMap RegRing RegRing⟦X⟧ (MvPolynomial.X 1 - MvPolynomial.X 0)],
    ![PowerSeries.X]]

/-- The projection to the last two coordinates. -/
def regProj : Matrix (Fin 2) (Fin 3) RegRing :=
  Matrix.of ![![0, 1, 0], ![0, 0, 1]]

/-- The image column `(c - y, X)`. -/
theorem regImage : regProj.map (algebraMap RegRing RegRing⟦X⟧) * regColumn =
    Matrix.of ![![algebraMap RegRing RegRing⟦X⟧ (MvPolynomial.X 1 - MvPolynomial.X 0)],
      ![PowerSeries.X]] := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [regProj, regColumn, Matrix.mul_apply, Fin.sum_univ_three]

/-- No `2`-minors: the image has one column. -/
theorem reg_rank {L : Type} [Field L] (φ : RegRing →+* L) (I' : Fin 2 → Fin 2)
    (J' : Fin 2 → Fin 1) :
    PowerSeries.map φ (minor (regProj.map (algebraMap RegRing RegRing⟦X⟧) * regColumn) I' J') =
      0 := by
  rw [minor_eq_zero_of_not_injective_cols _ _ fun h => absurd (h (Subsingleton.elim _ _))
    (by decide : (0 : Fin 2) ≠ 1), map_zero]

/-- Off `c = y`: `sp` of the image is spanned by `(1, 0)`. -/
example {L : Type} [Field L] (φ : RegRing →+* L)
    (h : φ (MvPolynomial.X 1) ≠ φ (MvPolynomial.X 0)) (F : ModuleFlag L⸨X⸩ (Fin 3)) (i : ℤ)
    (hF : F i = Submodule.span L⸨X⸩ (Set.range fun t a => spec φ regColumn a t)) :
    (ModuleFlag.map (castL (regProj.map φ)) F).sp i = Submodule.span L {![1, 0]} := by
  have hp : φ (MvPolynomial.X 1) - φ (MvPolynomial.X 0) ≠ 0 := sub_ne_zero.mpr h
  rw [sp_map_step φ regProj regColumn F i hF (k := 1) (ν := 0) (I := ![0]) (J := ![0])
    ⟨reg_rank φ, fun _ _ j hj => absurd hj (Nat.not_lt_zero j), by
      rw [minor_one, regImage]; simpa using hp⟩, regImage]
  congr 1
  rw [← Set.range_const (ι := Fin 1)]
  congr 1
  funext t a
  fin_cases t
  fin_cases a
  · simp [pivotVec, minor_one, hp]
  · simp [pivotVec, minor_one]

/-- On `c = y`: `sp` of the image is spanned by `(0, 1)`. -/
example {L : Type} [Field L] (φ : RegRing →+* L)
    (h : φ (MvPolynomial.X 1) = φ (MvPolynomial.X 0)) (F : ModuleFlag L⸨X⸩ (Fin 3)) (i : ℤ)
    (hF : F i = Submodule.span L⸨X⸩ (Set.range fun t a => spec φ regColumn a t)) :
    (ModuleFlag.map (castL (regProj.map φ)) F).sp i = Submodule.span L {![0, 1]} := by
  have low : ∀ (I' : Fin 1 → Fin 2) (J' : Fin 1 → Fin 1), ∀ j < 1,
      φ (coeff j (minor (regProj.map (algebraMap RegRing RegRing⟦X⟧) * regColumn) I' J')) =
        0 := by
    intro I' J' j hj
    obtain rfl : j = 0 := by omega
    rw [minor_one, Subsingleton.elim (J' 0) 0, regImage]
    generalize I' 0 = x
    fin_cases x
    · simp [h]
    · simp
  rw [sp_map_step φ regProj regColumn F i hF (k := 1) (ν := 1) (I := ![1]) (J := ![0])
    ⟨reg_rank φ, low, by rw [minor_one, regImage]; simp⟩, regImage]
  congr 1
  rw [← Set.range_const (ι := Fin 1)]
  congr 1
  funext t a
  fin_cases t
  fin_cases a
  · simp [pivotVec, minor_one]
  · simp [pivotVec, minor_one]

end Regression

end SectionConjecture.LogBound.SeedCategory.Pivot
