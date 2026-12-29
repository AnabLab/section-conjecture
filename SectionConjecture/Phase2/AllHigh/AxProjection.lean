import SectionConjecture.Phase2.AllHigh.AxLog

/-! # Differentiating a projection from a logarithmic chart -/

set_option autoImplicit false

open SAV AlgebraicGeometry CategoryTheory
namespace SectionConjecture.Phase2.AllHigh

open AV HighProjection

/-- Apply an algebraic homomorphism to a family with known logarithmic
differential. Its translated derivatives are given by the induced Lie map. -/
theorem represented_fderiv_raw {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {P A : AbVar ℂ} {f : P.Point ℂ →+ A.Point ℂ} (hf : Represented f)
    {q : X → P.Point ℂ} {y : X} {d : X → LieC P}
    (h : ∀ b : P.sch.left.Raw, P.sch.left.RegAt (image (0 : P.Point ℂ)) b →
      ∀ u, fderiv ℂ (fun t => (schemePt (q t - q y)).eval b) y u = (d u).raw b)
    (b : A.sch.left.Raw) (hb : A.sch.left.RegAt (image (0 : A.Point ℂ)) b) (u : X) :
    fderiv ℂ (fun t => (schemePt (f (q t) - f (q y))).eval b) y u =
      (lieMap hf (d u)).raw b := by
  have hzero : hf.choose.left (image (0 : P.Point ℂ)) = image (0 : A.Point ℂ) := by
    have he := hf.choose_spec 0
    rw [map_zero] at he
    unfold image
    rw [he]
    rfl
  have hreg : P.sch.left.RegAt (image (0 : P.Point ℂ)) (hf.choose.left.rawMap b) :=
    (hzero.symm ▸ hb).map _ _
  have he (t : X) : hf.choose.left.pt (schemePt (q t - q y)) =
      schemePt (f (q t) - f (q y)) := by
    rw [← map_sub]
    apply Scheme.pt.ext
    exact congrArg Over.Hom.left (hf.choose_spec _).symm
  have heval (t : X) : (schemePt (q t - q y)).eval (hf.choose.left.rawMap b) =
      (schemePt (f (q t) - f (q y))).eval b := by
    rw [← Scheme.pt.eval_pt, he]
  rw [lieMap_raw hf hf.choose_spec, ← h _ hreg]
  simp only [heval]

private theorem derivative_coordinate {P A : AbVar ℂ} {f : P.Point ℂ →+ A.Point ℂ}
    (hf : Represented f) {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {q : X → P.Point ℂ} {y : X} {d : X → LieC P}
    (h : ∀ b : P.sch.left.Raw, P.sch.left.RegAt (image (0 : P.Point ℂ)) b →
      ∀ u, fderiv ℂ (fun t => (schemePt (q t - q y)).eval b) y u = (d u).raw b)
    (π : X → Y) (hπ : ∃ l : X →L[ℂ] Y, π = l) (a : Y → A.Point ℂ) (w : A.Point ℂ)
    (ha : ∀ t, f (q t) = a (π t) - w) (L : Y → LieC A)
    (hL : ∀ b : A.sch.left.Raw, A.sch.left.RegAt (image (0 : A.Point ℂ)) b →
      AnalyticAt ℂ (fun t => (schemePt (a t - a (π y))).eval b) (π y) ∧
        ∀ u, fderiv ℂ (fun t => (schemePt (a t - a (π y))).eval b) (π y) u = (L u).raw b)
    (u : X) : lieMap hf (d u) = L (π u) := by
  apply Scheme.Hom.Tangent.ext_regAt
  intro b hb
  have he : (schemePt (0 : A.Point ℂ)).support = image (0 : A.Point ℂ) :=
    congrArg (Additive.toMul (0 : A.Point ℂ)).left (Subsingleton.elim (α := PrimeSpectrum ℂ) _ _)
  have hreg : A.sch.left.RegAt (image (0 : A.Point ℂ)) b := he ▸ hb
  obtain ⟨hb₁, hb₂⟩ := hL b hreg
  rw [← represented_fderiv_raw hf h b hreg, ← hb₂]
  have hsub (t : X) : f (q t) - f (q y) = a (π t) - a (π y) := by
    rw [ha, ha, sub_sub_sub_cancel_right]
  simp only [hsub]
  obtain ⟨l, rfl⟩ := hπ
  exact DFunLike.congr_fun (hb₁.differentiableAt.hasFDerivAt.comp y l.hasFDerivAt).fderiv u

private theorem range_of_coordinate_equiv {ι : Type} {X : ι → Type} {V : Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)] [AddCommGroup V] [Module ℂ V]
    (F : (∀ i, X i) →ₗ[ℂ] ι → V) (T : ι → Submodule ℂ V)
    (L : ∀ i, X i ≃ₗ[ℂ] T i) (h : ∀ u i, F u i = (L i (u i)).val) :
    LinearMap.range F = Submodule.pi Set.univ T := by
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩ i _
    rw [h]
    exact (L i (u i)).property
  intro v hv
  refine ⟨fun i => (L i).symm ⟨v i, hv i (Set.mem_univ _)⟩, ?_⟩
  ext i
  rw [h, LinearEquiv.apply_symm_apply]

private theorem range_of_pi_comp {ι : Type} {X : ι → Type} {V W : Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (D : W →ₗ[ℂ] ι → V) (F : ι → W →ₗ[ℂ] V)
    (hD : D = LinearMap.pi F) (d : (∀ i, X i) →ₗ[ℂ] W)
    (T : ι → Submodule ℂ V) (L : ∀ i, X i ≃ₗ[ℂ] T i)
    (h : ∀ i u, F i (d u) = (L i (u i)).val) :
    LinearMap.range (D.comp d) = Submodule.pi Set.univ T := by
  subst D
  exact range_of_coordinate_equiv _ _ L fun u i => h i u

-- Name the family once. Inlining the Lie maps in the range calculation forces expensive
-- comparisons of the module structures on scheme tangents during kernel checking.
private noncomputable def coordinateMaps {P A : AbVar ℂ} {s : ℕ}
    (pr : Fin s → P.Point ℂ →+ A.Point ℂ) (hpr : ∀ i, Represented (pr i)) :
    Fin s → LieC P →ₗ[ℂ] LieC A := fun i => lieMap (hpr i)

private theorem coordinateMaps_apply {P A : AbVar ℂ} {s : ℕ}
    (pr : Fin s → P.Point ℂ →+ A.Point ℂ) (hpr : ∀ i, Represented (pr i)) (i : Fin s) :
    coordinateMaps pr hpr i = lieMap (hpr i) := rfl

private theorem power_differential_eval {P A : AbVar ℂ} {s : ℕ} {X : Fin s → Type}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (pr : Fin s → P.Point ℂ →+ A.Point ℂ) (hpr : ∀ i, Represented (pr i))
    {q : (∀ i, X i) → P.Point ℂ} {y : ∀ i, X i}
    (d : (∀ i, X i) → LieC P)
    (h : ∀ b : P.sch.left.Raw,
      P.sch.left.RegAt (image (0 : P.Point ℂ)) b →
      ∀ u, fderiv ℂ (fun t => (schemePt (q t - q y)).eval b) y u = (d u).raw b)
    (a : ∀ i, X i → A.Point ℂ) (w : Fin s → A.Point ℂ)
    (ha : ∀ i t, pr i (q t) = a i (t i) - w i)
    (T : Fin s → Submodule ℂ (LieC A)) (L : ∀ i, X i ≃ₗ[ℂ] T i)
    (hL : ∀ i, ∀ b : A.sch.left.Raw, A.sch.left.RegAt (image (0 : A.Point ℂ)) b →
      AnalyticAt ℂ (fun t => (schemePt (a i t - a i (y i))).eval b) (y i) ∧
        ∀ u, fderiv ℂ (fun t => (schemePt (a i t - a i (y i))).eval b) (y i) u =
          (L i u).val.raw b) :
    ∀ i u, coordinateMaps pr hpr i (d u) = (L i (u i)).val := by
  intro i u
  rw [coordinateMaps_apply]
  exact derivative_coordinate (hpr i) (q := q) (y := y) (d := d)
    h (fun t => t i) ⟨ContinuousLinearMap.proj i, rfl⟩ (a i) (w i) (ha i) (fun u => (L i u).val) (hL i) u

private theorem range_projection_log {P A : AbVar ℂ} {s : ℕ} {X : Fin s → Type}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (F : Fin s → LieC P →ₗ[ℂ] LieC A)
    (D : LieC P →ₗ[ℂ] Fin s → LieC A) (hD : D = LinearMap.pi (fun i => F i))
    (d : (∀ i, X i) →ₗ[ℂ] LieC P)
    (T : Fin s → Submodule ℂ (LieC A)) (L : ∀ i, X i ≃ₗ[ℂ] T i)
    (hh : ∀ i u, F i (d u) = (L i (u i)).val) :
    LinearMap.range (D.comp d) = Submodule.pi Set.univ T :=
  range_of_pi_comp D (fun i => F i) hD d T L hh

/-- For a product of local parametrizations the image of the logarithmic differential,
in the coordinates given by the projections, is the product of the tangent spaces. -/
theorem range_powerDifferential_log {A : AbVar ℂ} {s : ℕ} {X : Fin s → Type}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    {q : (∀ i, X i) → (ambientPower A s).Point ℂ} {y : ∀ i, X i}
    (d : (∀ i, X i) →ₗ[ℂ] LieC (ambientPower A s))
    (h : ∀ b : (ambientPower A s).sch.left.Raw,
      (ambientPower A s).sch.left.RegAt (image (0 : (ambientPower A s).Point ℂ)) b →
      ∀ u, fderiv ℂ (fun t => (schemePt (q t - q y)).eval b) y u = (d u).raw b)
    (a : ∀ i, X i → A.Point ℂ) (w : Fin s → A.Point ℂ)
    (ha : ∀ i t, powerProjection A ℂ i (q t) = a i (t i) - w i)
    (T : Fin s → Submodule ℂ (LieC A)) (L : ∀ i, X i ≃ₗ[ℂ] T i)
    (hL : ∀ i, ∀ b : A.sch.left.Raw, A.sch.left.RegAt (image (0 : A.Point ℂ)) b →
      AnalyticAt ℂ (fun t => (schemePt (a i t - a i (y i))).eval b) (y i) ∧
        ∀ u, fderiv ℂ (fun t => (schemePt (a i t - a i (y i))).eval b) (y i) u =
          (L i u).val.raw b) :
    LinearMap.range ((powerDifferential A s).comp d) = Submodule.pi Set.univ T := by
  exact range_projection_log (P := ambientPower A s)
    (coordinateMaps (fun i => powerProjection A ℂ i) (fun i => represented_powerProjection A i))
    (powerDifferential A s) rfl d T L
    (power_differential_eval (fun i => powerProjection A ℂ i)
      (fun i => represented_powerProjection A i) (q := q) (y := y) d h a w ha T L hL)

end SectionConjecture.Phase2.AllHigh
