import OAI.AlgebraicGeometry.ZilberPink.Availability.CenterProgram
import OAI.AlgebraicGeometry.ZilberPink.Availability.Symbol
import OAI.AlgebraicGeometry.ZilberPink.Availability.Shift
import OAI.AlgebraicGeometry.ZilberPink.Availability.DiagramMaps

/-!
# Doubt 3 (S2): the output case at the still node

Part of #2721 and of doubt 3 in #3672. The central case of the moving disk at the still `sp`
node is OAI's `scene Y G.sp E p`, with the gauge dilated by `2 ^ (-b.move (w ^ 2))`: active the
specialized flag pushed by the period matrix at the pick, dormant the quiescent flag of the
node, gauge `E p`. The disk (`MovingInput.costs`) and the comparison with the installed
display (`Measure.stable`) need its costs.

* `scene_costs`: one budget for the output case at every pick, from the horizontal data of the
  node: `Fits` of the specialized flag (`fits_of_good`, `fits_scale`), the casts of the Hodge
  matrices (`Sound.casts`) and the admissible gauge.
* `sp_maps`: specialization respects filtered maps by constant matrices (one inclusion).
* `scene_maps`: one Laurent step, the two flags separately: the rational Betti matrix maps the
  active flag of the output case into the active flag of the image (through the
  specializations) and the dormant flag into the dormant flag (through the Hodge matrices).
* `push_quiescent`: an equivariant surjection between gradings with casts maps the quiescent
  flag onto the quiescent flag (in adapted bases it only connects equal weights).
* `pull_quiescent`: the same for the preimage under an equivariant injection.
* `scene_map_eq`, `scene_comap_eq`: one central quotient, resp. restriction, after
  specialization carries both flags exactly (images, resp. preimages, under the rational
  Betti matrix).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport
open FlagInterpolation hiding ht
open scoped LaurentSeries PowerSeries

/-- Specialization respects filtered maps by constant matrices: if the constant matrix `f`
maps the Laurent flag `F` into `G`, it maps the specialization of `F` into that of `G`. Only
this inclusion holds in general (`(F.map f).sp` can be larger than the image of `F.sp`). -/
theorem sp_maps {K : Type} [Field K] {n m : Type} [Fintype n] {F : ModuleFlag K⸨X⸩ n}
    {G : ModuleFlag K⸨X⸩ m} {f : Matrix m n K} (h : Maps F G (castL f)) :
    Maps F.sp G.sp f := by
  intro i v hv
  obtain ⟨w, hw, rfl⟩ := ModuleFlag.mem_sp.mp hv
  refine ModuleFlag.mem_sp.mpr ⟨f.map (algebraMap K K⟦X⟧) *ᵥ w, ?_, ?_⟩
  · rw [latticeCoord_mulVec]
    have e : (f.map (algebraMap K K⟦X⟧)).map (algebraMap K⟦X⟧ K⸨X⸩) = castL f := by
      exact Matrix.ext fun a b => (IsScalarTower.algebraMap_apply K K⟦X⟧ K⸨X⸩ _).symm
    rw [e]
    exact h hw
  · rw [centerCoord_mulVec]
    congr 1

section Grading

variable {K : Type} [Field K] [CharZero K] {i j : Type} [Fintype i] [DecidableEq i]
    [Fintype j] [DecidableEq j]

/-- In bases adapted to two diagonal gradings, an equivariant matrix only connects
coordinates of the same weight. -/
theorem DiagonalGrading.block {X : GL i K} {Y : GL j K} {g : GL i K} {h : GL j K}
    {p : i → ℤ} {q : j → ℤ} (hx : DiagonalGrading X g p) (hy : DiagonalGrading Y h q)
    {f : Matrix j i K} (e : f * X.val = Y.val * f) (r : j) (c : i) (hrc : q r ≠ p c) :
    (h⁻¹.val * f * g.val) r c = 0 := by
  have t := hx.zoom hy f r c
  rw [← e, Matrix.mul_assoc f, Units.mul_inv, Matrix.mul_one] at t
  by_contra hn
  have eq : ((2 ^ (q r - p c) : ℚ) : K) = 1 := mul_right_cancel₀ hn (by rw [← t, one_mul])
  rw [← Rat.cast_one (α := K), Rat.cast_inj] at eq
  have z := zpow_right_injective₀ (a := (2 : ℚ)) (by norm_num) (by norm_num)
    (eq.trans (zpow_zero 2).symm)
  exact hrc (by omega)

omit [CharZero K] [DecidableEq i] [Fintype j] [DecidableEq j] in
/-- A matrix connecting only coordinates of equal weight maps each coordinate tape into the
coordinate tape. -/
theorem maps_std {p : i → ℤ} {q : j → ℤ} {M : Matrix j i K}
    (hM : ∀ r c, q r ≠ p c → M r c = 0) : Maps (std p) (std q) M := by
  intro t x hx
  rw [mem_std] at hx ⊢
  intro r hr
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : p c < t
  · exact mul_eq_zero_of_right _ (hx c hc)
  · exact mul_eq_zero_of_left (hM r c (by omega)) _

omit [CharZero K] [DecidableEq i] [Fintype j] [DecidableEq j] in
/-- If it is moreover surjective, the image of the coordinate tape is the coordinate tape. -/
theorem push_std {p : i → ℤ} {q : j → ℤ} {M : Matrix j i K}
    (hM : ∀ r c, q r ≠ p c → M r c = 0) (hs : Function.Surjective M.mulVec) :
    push M (std p) = std q := by
  refine le_antisymm (push_le.mpr (maps_std hM)) fun t y hy => ?_
  obtain ⟨x, rfl⟩ := hs y
  refine Submodule.mem_map.mpr ⟨fun c => if t ≤ p c then x c else 0, ?_, ?_⟩
  · rw [mem_std]
    intro c hc
    simp only [show ¬ t ≤ p c by omega, ↓reduceIte]
  · rw [mem_std] at hy
    funext r
    change ∑ c, M r c * (if t ≤ p c then x c else 0) = ∑ c, M r c * x c
    by_cases hr : t ≤ q r
    · refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hc : t ≤ p c
      · simp only [hc, ↓reduceIte]
      · simp only [hc, ↓reduceIte, hM r c (by omega), zero_mul]
    · rw [show ∑ c, M r c * x c = 0 from hy r (by omega)]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : t ≤ p c
      · rw [hM r c (by omega), zero_mul]
      · simp only [hc, ↓reduceIte, mul_zero]

/-- **The dormant flag through a central quotient.** An equivariant surjection between two
gradings with casts maps the quiescent flag onto the quiescent flag. -/
theorem push_quiescent {X : GL i K} {Y : GL j K} {m n : ℕ} (cx : Casts X m) (cy : Casts Y n)
    {f : Matrix j i K} (e : f * X.val = Y.val * f) (hs : Function.Surjective f.mulVec) :
    push f (quiescent X) = quiescent Y := by
  obtain ⟨g, p, hx, -⟩ := cx
  obtain ⟨h, q, hy, -⟩ := cy
  rw [hx.read, hy.read]
  have hM : Function.Surjective (h⁻¹.val * f * g.val).mulVec := by
    intro y
    obtain ⟨z, hz⟩ := hs (h.val *ᵥ y)
    refine ⟨g⁻¹.val *ᵥ z, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Matrix.mul_one, ← Matrix.mulVec_mulVec, hz,
      Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  have hf : f * g.val = h.val * (h⁻¹.val * f * g.val) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mul]
  change push f (push g.val (std p)) = push h.val (std q)
  rw [← push_mul, hf, push_mul, push_std (DiagonalGrading.block hx hy e) hM]

omit [CharZero K] [DecidableEq i] [Fintype j] [DecidableEq j] in
/-- If it is moreover injective, the preimage of the coordinate tape is the coordinate tape. -/
theorem pull_std {p : i → ℤ} {q : j → ℤ} {M : Matrix j i K}
    (hM : ∀ r c, q r ≠ p c → M r c = 0) (hi : Function.Injective M.mulVec) :
    pull M (std q) = std p := by
  refine le_antisymm (fun t x hx => ?_) (le_pull.mpr (maps_std hM))
  have hx' : M *ᵥ x ∈ std q t := hx
  let x₁ : i → K := fun c => if t ≤ p c then x c else 0
  let x₂ : i → K := fun c => if t ≤ p c then 0 else x c
  have split : x = x₁ + x₂ := by
    funext c
    by_cases hc : t ≤ p c <;> simp [x₁, x₂, hc]
  have h₂ : M *ᵥ x₂ = 0 := by
    funext r
    by_cases hr : t ≤ q r
    · refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : t ≤ p c
      · simp only [x₂, hc, ↓reduceIte, mul_zero]
      · exact mul_eq_zero_of_left (hM r c (by omega)) _
    · have h₁ : (M *ᵥ x₁) r = 0 := Finset.sum_eq_zero fun c _ => by
        by_cases hc : t ≤ p c
        · exact mul_eq_zero_of_left (hM r c (by omega)) _
        · simp only [x₁, hc, ↓reduceIte, mul_zero]
      have hr' : (M *ᵥ x) r = 0 := (mem_std.mp hx') r (by omega)
      rw [split, Matrix.mulVec_add, Pi.add_apply, h₁, zero_add] at hr'
      exact hr'
  have z : x₂ = 0 := hi (by rw [h₂, Matrix.mulVec_zero])
  rw [mem_std]
  intro c hc
  simpa [x₂, show ¬ t ≤ p c by omega] using congr_fun z c

omit [CharZero K] [Fintype j] [DecidableEq j] in
/-- The image of a tape under an invertible matrix is its preimage under the inverse. -/
theorem push_gl (g : GL i K) (F : Tape K i) : push g.val F = pull g⁻¹.val F := by
  funext t
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change g⁻¹.val *ᵥ (g.val *ᵥ y) ∈ F t
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec]
  · intro hx
    refine ⟨g⁻¹.val *ᵥ x, hx, ?_⟩
    change g.val *ᵥ (g⁻¹.val *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec]

/-- **The dormant flag through a central restriction.** The preimage of the quiescent flag
under an equivariant injection between gradings with casts is the quiescent flag. -/
theorem pull_quiescent {X : GL i K} {Y : GL j K} {m n : ℕ} (cx : Casts X m) (cy : Casts Y n)
    {f : Matrix j i K} (e : f * X.val = Y.val * f) (hi : Function.Injective f.mulVec) :
    pull f (quiescent Y) = quiescent X := by
  obtain ⟨g, p, hx, -⟩ := cx
  obtain ⟨h, q, hy, -⟩ := cy
  rw [hx.read, hy.read]
  have hM : Function.Injective (h⁻¹.val * f * g.val).mulVec := by
    intro u v huv
    have e₁ := congrArg (fun w => h.val *ᵥ w) huv
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.one_mul] at e₁
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at e₁
    have e₂ := congrArg (fun w => g⁻¹.val *ᵥ w) (hi e₁)
    simpa only [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec] using e₂
  change pull f (push h.val (std q)) = push g.val (std p)
  rw [push_gl h, push_gl g, ← pull_std (DiagonalGrading.block hx hy e) hM, ← pull_mul,
    ← pull_mul, Matrix.mul_assoc (h⁻¹.val * f), ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.mul_one]

end Grading

variable [M : World] [Arith M] [BandRules M] [AutWorld M] [TwoAdic M]
    {S : Transport.Scale} {J : Type} [Fintype J] [DecidableEq J]
    {Y : ComparisonFamily S.diagram J} {G : ModuleFlag S.K⸨X⸩ J} {E : S.Pick → GL J (★ℝ)}

/-- **The costs of the output case.** One budget for all picks: the specialized flag fits
since the Laurent flag is good, the quiescent flag since the Hodge matrices have casts, and
the gauge is admissible. -/
theorem scene_costs (a : S.HorizontalData Y G E) :
    ∃ m : ℕ, ∀ p : S.Pick, (Availability.scene Y G.sp E p).Costs S.k m := by
  obtain ⟨n, gauge⟩ := a.admissible
  obtain ⟨w, active⟩ := fits_of_good a.good
  obtain ⟨r, dormant⟩ := a.sound.casts
  refine ⟨max (max n w) r, fun p => ⟨?_, ?_, ?_⟩⟩
  · have u : Fits w (G.sp.vecScale (S.twist p)) := (fits_scale _).mpr
      ⟨(good_of_fits active).sp.anti, ModuleFlag.sp_top active.lo, ModuleFlag.sp_bot active.hi⟩
    exact (u.mono (by omega)).push (Units.isUnit _)
  · exact (dormant p).fits.mono (by omega)
  · exact (gauge p).relax (.cost (Nat.cast_le.mpr (by omega)))

variable {I : Type} [Fintype I] [DecidableEq I] {X : ComparisonFamily S.diagram I}
    {F : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}

/-- **One Laurent step, the two flags separately.** Along a realized map `f` from `X` to `Y`
which maps the Laurent flag `F` into `G`, the rational Betti matrix at the pick maps the
active flag of the output case of `X` into that of `Y` (`Realizes.P` and `sp_maps`), and the
dormant flag into the dormant flag (`Realizes.H`, `Casts.maps`). The dormant flags are
carried by the Hodge matrices alone. The active flags only through the specializations. -/
theorem scene_maps {f : Matrix J I S.K} {b : S.Pick → Matrix J I ℚ} {d : Matrix J I S.diagram.D}
    (e : X.Realizes Y f b d) (hF : Maps F G (castL f)) {m n : ℕ}
    (cX : ∀ p, Casts (X.H p) m) (cY : ∀ p, Casts (Y.H p) n) (p : S.Pick) :
    Maps (Availability.scene X F.sp D p).F (Availability.scene Y G.sp E p).F
        ((b p).map (Rat.castHom _)) ∧
      Maps (Availability.scene X F.sp D p).G (Availability.scene Y G.sp E p).G
        ((b p).map (Rat.castHom _)) := by
  refine ⟨?_, (cX p).maps (cY p) (e.H p)⟩
  intro r x hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  have hz := (maps_scale (σ := S.twist p)).mpr (sp_maps hF) hy
  refine Submodule.mem_map.mpr ⟨_, hz, ?_⟩
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  rw [e.P p]

omit [BandRules M] in
/-- Along a realized surjection the rational Betti matrix at each pick is surjective. -/
theorem surjective_betti {f : Matrix J I S.K} {b : S.Pick → Matrix J I ℚ}
    {d : Matrix J I S.diagram.D} (e : X.Realizes Y f b d) (hs : Function.Surjective f.mulVec)
    (p : S.Pick) : Function.Surjective ((b p).map (Rat.castHom S.diagram.C)).mulVec := by
  rwa [e.betti, ComparisonFamily.msurj_betti]

omit [BandRules M] in
/-- Along a realized injection the rational Betti matrix at each pick is injective. -/
theorem injective_betti {f : Matrix J I S.K} {b : S.Pick → Matrix J I ℚ}
    {d : Matrix J I S.diagram.D} (e : X.Realizes Y f b d) (hi : Function.Injective f.mulVec)
    (p : S.Pick) : Function.Injective ((b p).map (Rat.castHom S.diagram.C)).mulVec := by
  rwa [e.betti, ComparisonFamily.minj_betti]

/-- **One central quotient, both flags exactly.** After specialization, along a realized
surjection `f` the output case of the image has as active and dormant flags the images of
those of `X` under the rational Betti matrix (`scale_map` and `Realizes.P`; `push_quiescent`
and `Realizes.H`). Before specialization only inclusions hold (`scene_maps`). -/
theorem scene_map_eq {F₀ : ModuleFlag S.K I} {f : Matrix J I S.K} {b : S.Pick → Matrix J I ℚ}
    {d : Matrix J I S.diagram.D} (e : X.Realizes Y f b d) (hs : Function.Surjective f.mulVec)
    {m n : ℕ} (cX : ∀ p, Casts (X.H p) m) (cY : ∀ p, Casts (Y.H p) n) (p : S.Pick) :
    (Availability.scene Y (F₀.map f) E p).F =
        push ((b p).map (Rat.castHom S.diagram.C)) (Availability.scene X F₀ D p).F ∧
      (Availability.scene Y (F₀.map f) E p).G =
        push ((b p).map (Rat.castHom S.diagram.C)) (Availability.scene X F₀ D p).G := by
  refine ⟨?_, (push_quiescent (cX p) (cY p) (e.H p) (surjective_betti e hs p)).symm⟩
  have h1 : (F₀.map f).vecScale (S.twist p) = push (f.map (S.twist p)) (F₀.vecScale (S.twist p)) :=
    ModuleFlag.scale_map ..
  change push (Y.P p).val ((F₀.map f).vecScale (S.twist p)) =
    push _ (push (X.P p).val (F₀.vecScale (S.twist p)))
  rw [h1, ← push_mul, ← push_mul, e.P p]

/-- **One central restriction, both flags exactly.** After specialization, along a realized
injection `f` the output case of the source has as active and dormant flags the preimages of
those of `Y` under the rational Betti matrix (`scale_comap` and `Realizes.P`; `pull_quiescent`
and `Realizes.H`). -/
theorem scene_comap_eq {G₀ : ModuleFlag S.K J} {f : Matrix J I S.K}
    {b : S.Pick → Matrix J I ℚ} {d : Matrix J I S.diagram.D} (e : X.Realizes Y f b d)
    (hi : Function.Injective f.mulVec) {m n : ℕ} (cX : ∀ p, Casts (X.H p) m)
    (cY : ∀ p, Casts (Y.H p) n) (p : S.Pick) :
    (Availability.scene X (G₀.comap f) D p).F =
        pull ((b p).map (Rat.castHom S.diagram.C)) (Availability.scene Y G₀ E p).F ∧
      (Availability.scene X (G₀.comap f) D p).G =
        pull ((b p).map (Rat.castHom S.diagram.C)) (Availability.scene Y G₀ E p).G := by
  refine ⟨?_, (pull_quiescent (cX p) (cY p) (e.H p) (injective_betti e hi p)).symm⟩
  have h1 : (G₀.comap f).vecScale (S.twist p) =
      pull (f.map (S.twist p)) (G₀.vecScale (S.twist p)) :=
    ModuleFlag.scale_comap ..
  change push (X.P p).val ((G₀.comap f).vecScale (S.twist p)) =
    pull _ (push (Y.P p).val (G₀.vecScale (S.twist p)))
  rw [h1, push_gl, push_gl, ← pull_mul, ← pull_mul]
  congr 1
  have hP := e.P p
  calc f.map (S.twist p) * (X.P p)⁻¹.val
      = (Y.P p)⁻¹.val * ((Y.P p).val * f.map (S.twist p)) * (X.P p)⁻¹.val := by
        rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    _ = (Y.P p)⁻¹.val * ((b p).map (Rat.castHom S.diagram.C) * (X.P p).val) *
          (X.P p)⁻¹.val := by erw [hP]
    _ = (Y.P p)⁻¹.val * (b p).map (Rat.castHom S.diagram.C) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.mul_one]

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed
