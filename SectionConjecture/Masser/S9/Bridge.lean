import SectionConjecture.Masser.S9.Bridge.Assembly
import OAI.NumberTheory.ShaAV.Statement.Points

/-!
# S9a, M7: heights, degrees and `exists_embedded`

The embedded group `E` has `G = A(ℂ)` (over `F̄ → ℂ`), `ι = PS.mk ∘ (s i)`. Heights of
`φ y` are those of the `F̄`-coordinates (`Arith.projectiveHeight_map` and invariance under
algebraic scalars); the ratios of the coordinates of a `K`-point lie in the image of `K`.
-/

open scoped SectionConjecture.Masser.PS
open scoped SectionConjecture.Masser.Hilbert
open scoped SectionConjecture.Masser.Bridge

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence
open SectionConjecture MvPolynomial

noncomputable section

namespace SectionConjecture.Masser

variable {p : ℕ} [Fact p.Prime] {F : IntermediateField ℚ ℂ_[p]}

local notation "F̄" => algebraicClosure F ℂ_[p]

namespace Bridge

variable {A : AbVar F} {σ : Type} {L : A.sch.left.Line} {s : σ → A.sch.left.Raw}

theorem eval_schemePt_map {R S : Type} [Field R] [Field S] [Algebra F R] [Algebra F S]
    (g : R →ₐ[F] S) (y : A.Point R) (r : A.sch.left.Raw) :
    (AV.schemePt (A.map g y)).eval r = g ((AV.schemePt y).eval r) := by
  have : IsLocalHom g.toRingHom :=
    ⟨fun a ha => isUnit_iff_ne_zero.mpr fun h => by simp [h] at ha⟩
  exact (AV.schemePt y).eval_map g.toRingHom r

variable [FiniteDimensional ℚ F]

theorem height_embedPt_toC [Finite σ] (hs : L.Generates s) (y : A.Point F̄) :
    PS.height (embedPt hs (toC y)) = AV.weilHeight s (A.map F̄.val y) := by
  have h := isAlgPt_embedPt_toC hs y
  simp only [PS.height, h, ↓reduceDIte]
  rw [Standard.weilHeight_map]
  obtain ⟨hv, halg, hmk⟩ := h.choose_spec
  obtain ⟨a, ha⟩ := (PS.mk_eq_mk_iff _ _).mp (hmk.trans rfl :
    PS.mk h.choose hv = PS.mk _ (coords_ne_zero hs (pv (toC y))))
  rw [projectiveHeight_eq_of_smul a ha.symm halg fun i => by
    rw [eval_toC]; exact isAlgebraic_embed _, coords_toC]
  exact Arith.projectiveHeight_map _ _

theorem degree_embedPt_le (hs : L.Generates s) (P : CPt A) {K : Type} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] (ψ : K →+* ℂ) (c : σ → K)
    (hc : (fun i => (pv P).eval (s i)) = fun i => ψ (c i)) :
    PS.degree (embedPt hs P) ≤ Module.finrank ℚ K := by
  obtain ⟨u, hu⟩ := PS.exists_rep_eq_smul (v := fun i => (pv P).eval (s i))
    (x := embedPt hs P) rfl
  rw [hc] at hu
  have hsub : PS.ratios (embedPt hs P) ⊆ ψ.toRatAlgHom.fieldRange := by
    rintro _ ⟨i, j, hj, rfl⟩
    rw [hu] at hj ⊢
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul] at hj ⊢
    rw [mul_div_mul_left _ _ u.ne_zero, ← map_div₀]
    exact ⟨c i / c j, rfl⟩
  have hle := IntermediateField.adjoin_le_iff.mpr hsub
  have e := AlgEquiv.ofInjectiveField ψ.toRatAlgHom
  have : FiniteDimensional ℚ ψ.toRatAlgHom.fieldRange := e.toLinearEquiv.finiteDimensional
  calc PS.degree _ ≤ Module.finrank ℚ ψ.toRatAlgHom.fieldRange :=
        IntermediateField.finrank_le_of_le_right hle
    _ = Module.finrank ℚ K := e.toLinearEquiv.finrank_eq.symm

theorem degree_embedPt_toC_le (hs : L.Generates s) (K : IntermediateField F ℂ_[p])
    [FiniteDimensional F K] (hK : K ≤ F̄) (y : A.Point K) :
    PS.degree (embedPt hs (toC (A.map (IntermediateField.inclusion hK) y))) ≤
      Module.finrank ℚ F * Module.finrank F K := by
  have : FiniteDimensional ℚ K := Module.Finite.trans F K
  have : Module.Free F K := Module.Free.of_divisionRing F K
  rw [Module.finrank_mul_finrank ℚ F K]
  refine degree_embedPt_le hs _ ((embed F).comp (IntermediateField.inclusion hK).toRingHom)
    (fun i => (AV.schemePt y).eval (s i)) ?_
  funext i
  rw [eval_toC, eval_schemePt_map]
  rfl

end Bridge

open Bridge

/-- **S9a.** The complex points of `A`, embedded by `s`, form an abelian `ProjGroup σ`
defined over `ℚ̄` with an algebraic model; `A(F̄)` gives exactly its algebraic points,
with the same heights and degrees at most `[K : ℚ]`. -/
theorem exists_embedded [FiniteDimensional ℚ F] (A : AbVar F) {σ : Type} [Finite σ]
    {L : A.sch.left.Line} {s : σ → A.sch.left.Raw} (hs : L.Generates s)
    (hi : IsClosedImmersion (prod.lift A.sch.hom hs.hom)) :
    ∃ (_ : Fintype σ) (E : ProjGroup σ) (φ : A.Point F̄ →+ E.G),
      Function.Injective φ ∧ E.IsAbelian ∧ E.IsDefinedOverQbar ∧ E.HasModel ∧
      (∀ P : E.G, PS.IsAlgPt (E.ι P) ↔ ∃ y, φ y = P) ∧
      (∀ y, PS.height (E.ι (φ y)) = AV.weilHeight s (A.map F̄.val y)) ∧
      ∀ (K : IntermediateField F ℂ_[p]) [FiniteDimensional F K] (hK : K ≤ F̄)
        (y : A.Point K),
        PS.degree (E.ι (φ (A.map (IntermediateField.inclusion hK) y))) ≤
          Module.finrank ℚ F * Module.finrank F K := by
  let : Fintype σ := Fintype.ofFinite σ
  have hadd := exists_addLaw hs hi
  obtain ⟨d, hneg⟩ := exists_negLaw hs hi
  let E : ProjGroup σ :=
    { G := CPt A
      ι := embedPt hs
      injective := embedPt_injective hs hi
      isLocallyClosed := (isClosed_range_embedPt hs hi).isLocallyClosed
      isIrreducible := isIrreducible_range_embedPt hs
      addLaw := by
        obtain ⟨J, hJ, a, b, G, -, h2, h3, h4⟩ := hadd
        exact ⟨J, hJ, a, b, G, fun _ _ _ => trivial, h2, h3, h4⟩
      negLaw := by
        obtain ⟨J, hJ, G, -, h2, h3, h4⟩ := hneg
        exact ⟨d, J, hJ, G, fun _ _ _ => trivial, h2, h3, h4⟩ }
  refine ⟨inferInstance, E, toC, toC_injective, isClosed_range_embedPt hs hi,
    ⟨?_, ?_, hadd, d, hneg⟩, ?_, fun P => ⟨exists_toC_of_isAlgPt hs hi, ?_⟩,
    height_embedPt_toC hs, fun K _ hK y => degree_embedPt_toC_le hs K hK y⟩
  · obtain ⟨T, hT, hTz⟩ := exists_finset_eqns hs
    refine ⟨T, fun q hq m => ?_, fun q hq => eqns_homogeneous hs q (hT hq), ?_⟩
    · obtain ⟨q₀, -, rfl⟩ := hT hq
      rw [coeff_map]
      exact isAlgebraic_φ₀ _
    · change closure (Set.range (embedPt hs)) = _
      rw [(isClosed_range_embedPt hs hi).closure_eq, range_embedPt hs hi, hTz]
  · change PS.IsAlgPt (embedPt hs 0)
    rw [← map_zero (toC (A := A))]
    exact isAlgPt_embedPt_toC hs 0
  · exact ⟨F, inferInstance, model A, model_abVar A, s₀ F, L, s, hs, AddEquiv.refl _,
      fun x => ⟨coords_ne_zero hs (pv x), rfl⟩⟩
  · rintro ⟨y, rfl⟩
    exact isAlgPt_embedPt_toC hs y

namespace Bridge

variable [FiniteDimensional ℚ F] {A : AbVar F} {σ : Type} [Finite σ] {L : A.sch.left.Line}
  {s : σ → A.sch.left.Raw}

/-- The quadratic part of the Néron–Tate height is quadratic: `q(m y) = m² q(y)`. -/
theorem neronTate_nsmul (hs : L.Generates s) (y : A.Point F̄) (m : ℕ) :
    AV.neronTate s (A.map F̄.val (m • y)) = (m : ℝ) ^ 2 * AV.neronTate s (A.map F̄.val y) := by
  have h0 : AV.neronTate s (0 : A.Point ℂ_[p]) = 0 := by
    have := Standard.neronTate_parallelogram A hs 0 0
    simp only [map_zero, add_zero, sub_zero] at this
    linarith
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => simp [h0]
    | 1, _ => simp
    | n + 2, ih =>
      have h := Standard.neronTate_parallelogram A hs ((n + 1) • y) y
      have e1 : A.map F̄.val ((n + 1) • y) + A.map F̄.val y = A.map F̄.val ((n + 2) • y) := by
        rw [← map_add, ← succ_nsmul]
      have e2 : A.map F̄.val ((n + 1) • y) - A.map F̄.val y = A.map F̄.val (n • y) := by
        rw [← map_sub, succ_nsmul, add_sub_cancel_right]
      rw [e1, e2, ih n (by omega), ih (n + 1) (by omega)] at h
      push_cast at h ⊢
      linear_combination h

end Bridge

namespace Bridge

variable [FiniteDimensional ℚ F] {A : AbVar F} {σ : Type} [Fintype σ] {s : σ → A.sch.left.Raw}

/-- The last step of `masser`: from the lower bound for `q` on the embedded group to the
lower bound for the Néron–Tate height of a nontorsion `K`-point. -/
theorem le_neronTate_of_embedded (E : ProjGroup σ) (φ : A.Point F̄ →+ E.G)
    (hφ : Function.Injective φ) (q : E.G → ℝ)
    (hq : ∀ y, q (φ y) = AV.neronTate s (A.map F̄.val y))
    (halg : ∀ P : E.G, PS.IsAlgPt (E.ι P) ↔ ∃ y, φ y = P)
    (hdeg : ∀ (K : IntermediateField F ℂ_[p]) [FiniteDimensional F K] (hK : K ≤ F̄)
      (y : A.Point K), PS.degree (E.ι (φ (A.map (IntermediateField.inclusion hK) y))) ≤
        Module.finrank ℚ F * Module.finrank F K)
    {c : ℝ} {κ : ℕ} (hmain : ∀ D : ℕ, 1 ≤ D → ∀ P : E.G, PS.IsAlgPt (E.ι P) →
      PS.degree (E.ι P) ≤ D → ¬IsOfFinAddOrder P → c / (D : ℝ) ^ κ ≤ q P)
    (K : IntermediateField F ℂ_[p]) [FiniteDimensional F K] (y : A.Point K)
    (hy : ¬IsOfFinAddOrder y) :
    c / (Module.finrank ℚ F : ℝ) ^ κ / (Module.finrank F K : ℝ) ^ κ ≤
      AV.neronTate s (A.map K.val y) := by
  have hK : K ≤ F̄ := fun x hx => mem_algebraicClosure_iff.mpr
    (IntermediateField.isAlgebraic_iff.mp (Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : K)))
  have hy' : ¬IsOfFinAddOrder (φ (A.map (IntermediateField.inclusion hK) y)) := by
    rw [← addOrderOf_pos_iff, addOrderOf_injective φ hφ,
      addOrderOf_injective _ (A.map_injective (IntermediateField.inclusion hK)),
      addOrderOf_pos_iff]
    exact hy
  have hD : 1 ≤ Module.finrank ℚ F * Module.finrank F K :=
    Nat.mul_pos Module.finrank_pos Module.finrank_pos
  have h := hmain _ hD _ ((halg _).2 ⟨_, rfl⟩) (hdeg K hK y) hy'
  have e : A.map F̄.val (A.map (IntermediateField.inclusion hK) y) = A.map K.val y := by
    rw [← A.map_comp]
    exact congrArg (fun f => A.map f y) (AlgHom.ext fun _ => rfl)
  rw [hq, e] at h
  calc c / (Module.finrank ℚ F : ℝ) ^ κ / (Module.finrank F K : ℝ) ^ κ
      = c / ((Module.finrank ℚ F * Module.finrank F K : ℕ) : ℝ) ^ κ := by
        push_cast
        rw [mul_pow, div_div]
    _ ≤ _ := h

end Bridge

open Bridge in
/-- Masser's theorem in the form of the final target `SectionConjecture.Standard.masser`.
Glue: `exists_embedded`, `masser_embedded` (S8c) with `q = neronTate ∘ φ⁻¹` and the
inputs `exists_abs_two_mul_neronTate_sub_le`, `neronTate_parallelogram` (S3e);
`K ≤ F̄` since `K/F` is finite; torsion is preserved by the injective maps. -/
theorem masser [FiniteDimensional ℚ F] (A : AbVar F) {σ : Type} [Finite σ]
    {L : A.sch.left.Line} {s : σ → A.sch.left.Raw} (hs : L.Generates s)
    (hi : IsClosedImmersion (prod.lift A.sch.hom hs.hom)) :
    ∃ c : ℝ, 0 < c ∧ ∃ κ : ℕ, ∀ (K : IntermediateField F ℂ_[p]) [FiniteDimensional F K]
      (y : A.Point K), ¬IsOfFinAddOrder y →
        c / (Module.finrank F K : ℝ) ^ κ ≤ AV.neronTate s (A.map K.val y) := by
  obtain ⟨_, E, φ, hφ, hab, hQ, hM, halg, hht, hdeg⟩ := exists_embedded A hs hi
  let q : E.G → ℝ := fun P => AV.neronTate s (A.map F̄.val (Function.invFun φ P))
  have hq (y : A.Point F̄) : q (φ y) = AV.neronTate s (A.map F̄.val y) := by
    simp only [q, Function.leftInverse_invFun hφ y]
  obtain ⟨C, hC⟩ := Standard.exists_abs_two_mul_neronTate_sub_le A hs
  obtain ⟨c, hc, κ, hmain⟩ := masser_embedded E hab hQ hM q C
    (fun m P hP => by
      obtain ⟨y, rfl⟩ := (halg P).1 hP
      rw [← map_nsmul, hq, hq, neronTate_nsmul hs])
    (fun P hP => by
      obtain ⟨y, rfl⟩ := (halg P).1 hP
      rw [hht, hq]
      have h1 := (abs_le.mp (hC y)).1
      have h2 := AV.weilHeight_nonneg s (-A.map F̄.val y)
      linarith)
  have hF : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  exact ⟨c / (Module.finrank ℚ F : ℝ) ^ κ, by positivity, κ, fun K _ y hy =>
    le_neronTate_of_embedded E φ hφ q hq halg hdeg hmain K y hy⟩

end SectionConjecture.Masser

end
