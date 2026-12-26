import SectionConjecture.LogBound.KummerPanel.Arithmetic
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The Kummer panel of a unit

Parts K0 and K1 of the Kummer panel of `y′` on #2721 (statements in comment 8094427059 there).
Let `H` be a marked base of openai/math (`Hall`) and `y` a unit of its ring `H.A`.

* (K0) `exists_log`: `y` has a continuous logarithm `z` on the marking space `H.Mark`, with
  any prescribed value at the base marking. The marking space is simply connected and
  `exp` is a covering map.
* (K1) `exists_panel`: with the dyadic Kummer system of `y` (`system hz`, part K2 in
  `KummerPanel.Arithmetic`), the rank-two Kummer panel. In the Betti basis (loop, path):
  - the fibre at `s` is the mixed Hodge structure `kummerMHS (z s)` of weights `0` and `2`;
    its weight-zero line is the path line, and its `F¹` is spanned by `(2πi, z s)`;
  - the period matrix from the de Rham basis `(dlog y, 1)` is `!![2πi, 0; z s, 1]`;
  - the connection form is `dlog y` in the lower left corner (`form y`);
  - the panel is sound, and the weight-zero line is a unit sub-panel `ℚ(0) → M`.

The fibre structure is an extension of `ℚ(-1)` by `ℚ(0)`, so its opposedness follows from
openai/math's `isOpposed_extension_cut`. The derivative of the period matrix is the derivative
of `z`, which is `dy / y`: locally `z` is a branch of `log y`.
-/

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open Matrix KaehlerDifferential

namespace SectionConjecture.LogBound.KummerPanel

/-! ### The fibre: a mixed Hodge structure of weights `0` and `2` -/

/-- The weight-zero line: Betti vectors with vanishing loop coordinate. -/
def lineW : Submodule ℂ (Fin 2 → ℂ) := LinearMap.ker (LinearMap.proj 0)

/-- Membership in the weight-zero line: the loop coordinate vanishes. -/
lemma mem_lineW {v : Fin 2 → ℂ} : v ∈ lineW ↔ v 0 = 0 := Iff.rfl

/-- The weight-zero line is spanned by the path vector. -/
lemma lineW_eq_span : lineW = ℂ ∙ (Pi.single 1 1 : Fin 2 → ℂ) := by
  ext v
  rw [mem_lineW, Submodule.mem_span_singleton]
  refine ⟨fun h => ⟨v 1, ?_⟩, ?_⟩
  · ext i; fin_cases i <;> simp [h]
  · rintro ⟨a, rfl⟩; simp

/-- The weight filtration of the Kummer structure (weights `0` and `2`). -/
def kW (n : ℤ) : Submodule ℂ (Fin 2 → ℂ) := if n < 0 then ⊥ else if n < 2 then lineW else ⊤

/-- The Hodge filtration of the Kummer structure at the logarithm `z`, in Betti coordinates. -/
def kF (z : ℂ) (p : ℤ) : Submodule ℂ (Fin 2 → ℂ) :=
  if p ≤ 0 then ⊤ else if p = 1 then ℂ ∙ ![tatePeriod, z] else ⊥

/-- The weight filtration is increasing. -/
lemma kW_mono : Monotone kW := by
  intro a b h
  unfold kW
  split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega

/-- The Hodge filtration is decreasing. -/
lemma kF_anti (z : ℂ) : Antitone (kF z) := by
  intro a b h
  unfold kF
  split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | omega

/-- The inclusion of the weight-zero line. -/
private abbrev ι : ℂ →ₗ[ℂ] (Fin 2 → ℂ) := LinearMap.single ℂ (fun _ => ℂ) 1

/-- The projection to the loop coordinate. -/
private abbrev π : (Fin 2 → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 0

private lemma range_ι : LinearMap.range ι = LinearMap.ker π := by
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.proj_apply]
  refine ⟨fun ⟨c, hc⟩ => by rw [← hc]; simp, fun h => ⟨v 1, ?_⟩⟩
  ext i; fin_cases i <;> simp [h]

private lemma tatePeriod_ne : tatePeriod ≠ 0 := tatePeriod_ne_zero

private lemma comap_span (z : ℂ) : (ℂ ∙ ![tatePeriod, z]).comap ι = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hc
  have h0 : a * tatePeriod = 0 := by simpa using congrFun ha 0
  have h1 : a * z = c := by simpa using congrFun ha 1
  have ha0 : a = 0 := (mul_eq_zero.mp h0).resolve_right tatePeriod_ne
  rw [Submodule.mem_bot, ← h1, ha0, zero_mul]

private lemma comap_conj_span (z : ℂ) : (conjSub (ℂ ∙ ![tatePeriod, z])).comap ι = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  rw [Submodule.mem_comap, mem_conjSub] at hc
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hc
  have h0 : a * tatePeriod = 0 := by simpa using congrFun ha 0
  have h1 : a * z = star c := by simpa using congrFun ha 1
  have ha0 : a = 0 := (mul_eq_zero.mp h0).resolve_right tatePeriod_ne
  rw [ha0, zero_mul, eq_comm, star_eq_zero] at h1
  exact (Submodule.mem_bot ℂ).mpr h1

private lemma map_span (z : ℂ) : (ℂ ∙ ![tatePeriod, z]).map π = ⊤ := by
  rw [eq_top_iff]
  intro c _
  refine ⟨(c / tatePeriod) • ![tatePeriod, z],
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
  simp [div_mul_cancel₀ _ tatePeriod_ne]

private lemma map_conj_span (z : ℂ) : (conjSub (ℂ ∙ ![tatePeriod, z])).map π = ⊤ := by
  rw [eq_top_iff]
  intro c _
  refine ⟨star ((star c / tatePeriod) • ![tatePeriod, z]), ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_conjSub, star_star]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · simp [div_mul_cancel₀ _ tatePeriod_ne]

private lemma comap_ι_bot : (⊥ : Submodule ℂ (Fin 2 → ℂ)).comap ι = ⊥ := by
  rw [Submodule.comap_bot]
  exact LinearMap.ker_eq_bot.mpr fun a b h => by simpa using congrFun h 1

private lemma map_π_top : (⊤ : Submodule ℂ (Fin 2 → ℂ)).map π = ⊤ := by
  rw [Submodule.map_top, LinearMap.range_eq_top]
  exact fun c => ⟨Pi.single 0 c, by simp⟩

private lemma comap_ι_kW (n : ℤ) : (kW n).comap ι = stepW ℂ (0 + 0) n := by
  unfold kW stepW
  split_ifs
  all_goals first | omega | exact comap_ι_bot | exact Submodule.comap_top ι | skip
  rw [eq_top_iff]
  intro c _
  simp [mem_lineW]

private lemma map_π_kW (n : ℤ) : (kW n).map π = stepW ℂ (1 + 1) n := by
  unfold kW stepW
  split_ifs
  all_goals first | omega | exact Submodule.map_bot π | exact map_π_top | skip
  rw [eq_bot_iff]
  rintro c ⟨v, hv, rfl⟩
  exact hv

private lemma comap_ι_kF (z : ℂ) (p : ℤ) : (kF z p).comap ι = stepF ℂ 0 p := by
  unfold kF stepF
  split_ifs
  all_goals first | omega | exact comap_ι_bot | exact Submodule.comap_top ι | exact comap_span z

private lemma comap_ι_conj_kF (z : ℂ) (p : ℤ) : (conjSub (kF z p)).comap ι = stepF ℂ 0 p := by
  unfold kF stepF
  split_ifs
  all_goals first | omega | (rw [conjSub.map_bot]; exact comap_ι_bot) |
    (rw [conjSub.map_top]; exact Submodule.comap_top ι) | exact comap_conj_span z

private lemma map_π_kF (z : ℂ) (p : ℤ) : (kF z p).map π = stepF ℂ 1 p := by
  unfold kF stepF
  split_ifs
  all_goals first | omega | exact Submodule.map_bot π | exact map_π_top | exact map_span z

private lemma map_π_conj_kF (z : ℂ) (p : ℤ) : (conjSub (kF z p)).map π = stepF ℂ 1 p := by
  unfold kF stepF
  split_ifs
  all_goals first | omega | (rw [conjSub.map_bot]; exact Submodule.map_bot π) |
    (rw [conjSub.map_top]; exact map_π_top) | exact map_conj_span z

private lemma isRationalPoint_e₁ : IsRationalPoint ℚ (Pi.single 1 1 : Fin 2 → ℂ) := by
  rw [isRationalPoint_pi_iff]
  intro i
  rw [isRationalPoint_iff]
  fin_cases i
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

private lemma definedOver_lineW : DefinedOver ℚ (SetLike.coe lineW) := by
  rw [lineW_eq_span]
  exact isRationalPoint_e₁.definedOver_span

/-- The Kummer mixed Hodge structure with logarithm `z`, in Betti coordinates (loop, path). -/
def kummerMHS (z : ℂ) : MHS (Fin 2) where
  W := kW
  F := kF z
  defined_W n := by
    unfold kW
    split_ifs
    · exact definedOver_sub_bot
    · exact definedOver_lineW
    · exact definedOver_sub_top
  opposed := by
    refine isOpposed_extension_cut range_ι kW_mono (kF_anti z)
      (fun a b h => conjSub.monotone (kF_anti z h)) ?_ ?_ ?_
    · rw [show (fun n => (kW n).comap ι) = stepW ℂ (0 + 0) from funext comap_ι_kW,
        show (fun p => (kF z p).comap ι) = stepF ℂ 0 from funext (comap_ι_kF z),
        show (fun p => (conjSub (kF z p)).comap ι) = stepF ℂ 0 from funext (comap_ι_conj_kF z)]
      exact isOpposed_step ℂ 0 0
    · rw [show (fun n => (kW n).map π) = stepW ℂ (1 + 1) from funext map_π_kW,
        show (fun p => (kF z p).map π) = stepF ℂ 1 from funext (map_π_kF z),
        show (fun p => (conjSub (kF z p)).map π) = stepF ℂ 1 from funext (map_π_conj_kF z)]
      exact isOpposed_step ℂ 1 1
    · intro n
      rw [← range_ι, range_ι]
      unfold kW
      split_ifs
      · exact .inr bot_le
      · exact .inl le_rfl
      · exact .inl le_top


/-- The Hodge filtration is everything in degrees `≤ 0`. -/
lemma kF_of_nonpos {w : ℂ} {p : ℤ} (h : p ≤ 0) : kF w p = ⊤ := by
  simp [kF, h]

/-- `F¹` is spanned by `(2πi, w)`, the image of `dlog y`. -/
lemma kF_one (w : ℂ) : kF w 1 = ℂ ∙ ![tatePeriod, w] := by simp [kF]

/-- The Hodge filtration vanishes in degrees `≥ 2`. -/
lemma kF_of_two_le {w : ℂ} {p : ℤ} (h : 2 ≤ p) : kF w p = ⊥ := by
  unfold kF
  split_ifs <;> first | rfl | omega

/-- The weight filtration of the Kummer structure. -/
lemma kummerMHS_W (w : ℂ) : (kummerMHS w).W = kW := rfl

/-- The Hodge filtration of the Kummer structure. -/
lemma kummerMHS_F (w : ℂ) : (kummerMHS w).F = kF w := rfl

/-! ### An analytic lemma -/

/-- A continuous logarithm of a differentiable function is differentiable, with derivative
`f' / f`. -/
lemma hasDerivAt_of_exp_eq {u f : ℂ → ℂ} {f' : ℂ} (hu : ContinuousAt u 0)
    (hf : HasDerivAt f f' 0) (h : ∀ w, Complex.exp (u w) = f w) :
    HasDerivAt u (f' / f 0) 0 := by
  have hf0 : f 0 ≠ 0 := by rw [← h 0]; exact Complex.exp_ne_zero _
  set v := fun w => u w - u 0 with hvdef
  have hv : ContinuousAt v 0 := hu.sub continuousAt_const
  have hv0 : v 0 = 0 := sub_self _
  have hsmall : ∀ᶠ w in nhds 0, ‖v w‖ < Real.pi :=
    hv.norm.eventually (gt_mem_nhds (by
      show ‖v 0‖ < Real.pi
      rw [hv0, norm_zero]
      exact Real.pi_pos))
  have hev : v =ᶠ[nhds 0] fun w => Complex.log (f w / f 0) := by
    filter_upwards [hsmall] with w hw
    have him := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hw)
    rw [← Complex.log_exp (x := v w) (by linarith) (by linarith)]
    congr 1
    rw [hvdef, Complex.exp_sub, h, h]
  have hlog := (hf.div_const (f 0)).clog (by rw [div_self hf0]; exact Complex.one_mem_slitPlane)
  rw [div_self hf0, div_one] at hlog
  simpa [hvdef] using (hlog.congr_of_eventuallyEq hev).add_const (u 0)

/-! ### The logarithm (K0) -/

variable {H : Hall}

/-- (K0) **A continuous logarithm of a unit on the marking space**, with a prescribed value at
the base marking. -/
theorem exists_log (y : H.Aˣ) (c : ℂ) (hc : Complex.exp c = H.eval H.zero y) :
    ∃ z : C(H.Mark, ℂ), z H.zero = c ∧ ∀ s, Complex.exp (z s) = H.eval s y := by
  have hne (s : H.Mark) : H.eval s y ≠ 0 := ((y.isUnit).map (H.eval s)).ne_zero
  let f : C(H.Mark, {w : ℂ // w ≠ 0}) :=
    ⟨fun s => ⟨H.eval s y, hne s⟩,
      ((Sol.continuous_apply (y : H.A)).comp H.loc.continuous).subtype_mk _⟩
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ :=
    Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f H.zero c (Subtype.ext hc)
  exact ⟨F, hF0, fun s => congrArg Subtype.val (congrFun hF s)⟩

/-! ### The period matrix and the connection -/

/-- The period matrix `!![2πi, 0; z, 1]`, from the de Rham basis `(dlog y, 1)` to the Betti
basis (loop, path). -/
def periodGL (z : ℂ) : GL (Fin 2) ℂ := lowerUnit tatePeriodUnit z

/-- The matrix of `periodGL z`. -/
@[simp] lemma val_periodGL (z : ℂ) :
    (periodGL z : Matrix (Fin 2) (Fin 2) ℂ) = !![tatePeriod, 0; z, 1] := rfl

/-- The period matrix applied to a de Rham vector. -/
lemma mulVec_periodGL (z : ℂ) (v : Fin 2 → ℂ) :
    (periodGL z : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = ![tatePeriod * v 0, z * v 0 + v 1] := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- The connection form: `dlog y = y⁻¹ dy` in the lower left corner. -/
def form (y : H.Aˣ) : Matrix (Fin 2) (Fin 2) Ω[H.A⁄ℚ] :=
  !![0, 0; ((y⁻¹ : H.Aˣ) : H.A) • D ℚ H.A (y : H.A), 0]

/-- The column `(0, 1)`: the path vector. -/
def pathCol (R : Type*) [Zero R] [One R] : Matrix (Fin 2) Unit R :=
  of fun i _ => if i = 1 then 1 else 0

/-- The path column is defined over every ring. -/
lemma map_pathCol {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    (pathCol R).map f = pathCol S := by
  ext i j; fin_cases i <;> simp [pathCol]

variable {y : H.Aˣ} {z : C(H.Mark, ℂ)} (hz : ∀ s, Complex.exp (z s) = H.eval s y)
include hz

/-- Along a plot, the derivative of the logarithm is `dy / y`. -/
lemma hasDerivAt_log (g : Plot H) :
    HasDerivAt (fun w => z (g.pt w)) (g.hit (((y⁻¹ : H.Aˣ) : H.A) • D ℚ H.A (y : H.A))) 0 := by
  have h := hasDerivAt_of_exp_eq (u := fun w => z (g.pt w))
    (z.continuous.continuousAt.comp g.cont) (g.der (y : H.A)) (fun w => hz (g.pt w))
  convert h using 1
  rw [LinearMap.map_smulₛₗ, map_units_inv, smul_eq_mul, div_eq_inv_mul]

/-- Over one point, the Betti coordinate change carries `(2πi, z s)` to `(2πi, z t)`. -/
lemma bettiShift_mulVec (s t : H.Mark) (e : H.loc s = H.loc t) :
    ((bettiShift hz s t e : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ ℂ)) *ᵥ
      ![tatePeriod, z s] = ![tatePeriod, z t] := by
  rw [val_bettiShift, deck_spec hz s t e]
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Over one point, the Betti coordinate change maps the Kummer structure at `z s` to the one
at `z t`. -/
lemma morph_kummer (s t : H.Mark) (e : H.loc s = H.loc t) :
    (kummerMHS (z s)).IsHom (kummerMHS (z t))
      ((bettiShift hz s t e : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ ℂ)) := by
  refine ⟨isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩, fun n => ?_, fun p => ?_⟩
  · change (kW n).map _ ≤ kW n
    rintro _ ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe] at hv
    unfold kW at hv ⊢
    split_ifs at hv ⊢
    · rw [Submodule.mem_bot] at hv ⊢
      simp [hv]
    · rw [mem_lineW] at hv ⊢
      rw [val_bettiShift]
      simp [mulVec, dotProduct, Fin.sum_univ_two, hv]
    · exact Submodule.mem_top
  · change (kF (z s) p).map _ ≤ kF (z t) p
    unfold kF
    split_ifs
    · exact le_top
    · rw [Submodule.map_le_iff_le_comap, Submodule.span_singleton_le_iff_mem,
        Submodule.mem_comap, Matrix.mulVecLin_apply, bettiShift_mulVec hz]
      exact Submodule.mem_span_singleton_self _
    · rw [Submodule.map_bot]

/-- Over one point, the Betti coordinate change carries the period matrix at `z s` to the one
at `z t`. -/
lemma periodGL_eq (s t : H.Mark) (e : H.loc s = H.loc t) :
    periodGL (z t) =
      GeneralLinearGroup.map (algebraMap ℚ ℂ) (bettiShift hz s t e) * periodGL (z s) := by
  refine Units.ext ?_
  rw [Units.val_mul]
  change _ = (bettiShift hz s t e : Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ ℂ) * _
  rw [val_bettiShift, val_periodGL, val_periodGL, deck_spec hz s t e]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-! ### The panel (K1) -/

/-- **The Kummer panel of `y`** with logarithm `z`: the dyadic Kummer system, the fibres
`kummerMHS (z s)` and the period matrices `periodGL (z s)`. -/
def kummerPanel : Panel 2 H (Fin 2) where
  toArithmeticSystem := system hz
  fiber s := kummerMHS (z s)
  weight s t := (kummerMHS_W (z s)).trans (kummerMHS_W (z t)).symm
  morph s t e := morph_kummer hz s t e
  P s := periodGL (z s)
  P_eq s t e := periodGL_eq hz s t e

/-- The period matrices of the Kummer panel. -/
lemma kummerPanel_P (s : H.Mark) : (kummerPanel hz).P s = periodGL (z s) := rfl

/-- The fibres of the Kummer panel. -/
lemma kummerPanel_fiber (s : H.Mark) : (kummerPanel hz).fiber s = kummerMHS (z s) := rfl

/-- The dyadic transports of the Kummer panel are `dyadicTr`. -/
lemma kummerPanel_tr (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) :
    ((kummerPanel hz).tr s t r : Matrix (Fin 2) (Fin 2) ℚ_[2]) =
      dyadicTr (y := y) (z := z) s t r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kummerPanel, system, intTr, dyadicTr, Matrix.GeneralLinearGroup.map_apply,
      PadicInt.algebraMap_apply]
  exact (eq_inv_of_mul_eq_one_left
    (by rw [← PadicInt.coe_mul, Units.inv_mul, PadicInt.coe_one])).symm

/-- **The connection of the Kummer panel** is `form y`: `dP = P · dlog y` in the lower left
corner. -/
theorem fits : (kummerPanel hz).Fits (form y) := by
  intro g i j
  simp only [kummerPanel_P, val_periodGL]
  fin_cases i <;> fin_cases j
  · simpa [form, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const (0 : ℂ) tatePeriod
  · simpa [form, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
  · convert hasDerivAt_log hz g using 1 <;> simp [form, Matrix.mul_apply, Fin.sum_univ_two]
  · simpa [form, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const (0 : ℂ) (1 : ℂ)

/-- **The Kummer panel is sound**: continuous, with connection, algebraic Hodge filtration and
Griffiths transversality. -/
theorem sound : (kummerPanel hz).Sound where
  cont := continuous_lowerUnit continuous_const z.continuous
  fits := ⟨form y, fits hz⟩
  alg i := by
    rcases le_or_gt i 0 with h | h
    · refine ⟨1, IsIdempotentElem.one, fun s => ?_⟩
      change kF (z s) i = _
      rw [kF_of_nonpos h, eq_comm, LinearMap.range_eq_top]
      intro v
      refine ⟨((periodGL (z s))⁻¹ : GL (Fin 2) ℂ).val *ᵥ v, ?_⟩
      simp [kummerPanel_P, mulVec_mulVec]
    rcases eq_or_lt_of_le (show 1 ≤ i by omega) with h1 | h1
    · subst h1
      refine ⟨!![1, 0; 0, 0], ?_, fun s => ?_⟩
      · change _ * _ = _
        ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      have hM : ((kummerPanel hz).P s : Matrix (Fin 2) (Fin 2) ℂ) *
          (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) H.A).map (H.eval s) =
          !![tatePeriod, 0; z s, 0] := by
        rw [kummerPanel_P, val_periodGL]
        ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      change kF (z s) 1 = _
      rw [hM, kF_one]
      ext v
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨![a, 0], ?_⟩
        ext k; fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
      · rintro ⟨w, rfl⟩
        refine ⟨w 0, ?_⟩
        ext k; fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    · refine ⟨0, IsIdempotentElem.zero, fun s => ?_⟩
      change kF (z s) i = _
      rw [kF_of_two_le (by omega), eq_comm, eq_bot_iff]
      rintro _ ⟨v, rfl⟩
      simp
  griff g i v v' hv hev := by
    change v' ∈ kF (z (g.pt 0)) (i - 1)
    change ∀ᶠ w in nhds 0, v w ∈ kF (z (g.pt w)) i at hev
    by_cases hi : i ≤ 1
    · rw [kF_of_nonpos (by omega)]
      exact Submodule.mem_top
    · have h0 : v =ᶠ[nhds 0] fun _ => 0 := hev.mono fun w hw => by
        rwa [kF_of_two_le (by omega), Submodule.mem_bot] at hw
      have hv0 : v' = 0 :=
        hv.unique ((hasDerivAt_const (0 : ℂ) (0 : Fin 2 → ℂ)).congr_of_eventuallyEq h0)
      rw [hv0]
      exact Submodule.zero_mem _

/-- The unit sub-panel `ℚ(0) → M`: the path line. -/
def unitMap : (Panel.tate 2 H 0).Map (kummerPanel hz) where
  β := pathCol ℚ
  ar s t r := by
    have h1 : ((Panel.tate 2 H 0).tr s t r : Matrix Unit Unit ℚ_[2]) = 1 := by
      show ((scalarPadic Unit (H.chi 2 r ^ (0 : ℤ)) : GL Unit ℚ_[2]) : Matrix Unit Unit ℚ_[2]) = 1
      rw [zpow_zero, map_one, Units.val_one]
    rw [h1, Matrix.mul_one, kummerPanel_tr, map_pathCol]
    ext i j; fin_cases i <;> simp [dyadicTr, pathCol, Matrix.mul_apply]
  morph s := by
    rw [map_pathCol]
    refine ⟨isRationalPoint_matrix_iff_range.mpr ⟨pathCol ℚ, map_pathCol _⟩, fun w => ?_,
      fun p => ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      change _ ∈ kW w
      by_cases hw : w < 0
      · rw [SetLike.mem_coe] at hv
        change v ∈ stepW _ _ w at hv
        rw [stepW] at hv
        split_ifs at hv
        · omega
        · rw [Submodule.mem_bot] at hv
          simp [hv]
      · have hle : lineW ≤ kW w := by
          unfold kW
          split_ifs <;> first | omega | exact le_rfl | exact le_top
        apply hle
        simp [mem_lineW, pathCol, mulVec, dotProduct]
    · rintro _ ⟨v, hv, rfl⟩
      change _ ∈ kF (z s) p
      by_cases hp : p ≤ 0
      · rw [kF_of_nonpos hp]; exact Submodule.mem_top
      · rw [SetLike.mem_coe] at hv
        change v ∈ stepF _ _ p at hv
        rw [stepF] at hv
        split_ifs at hv
        · omega
        · rw [Submodule.mem_bot] at hv
          simp [hv]
  dR := pathCol H.A
  comm s := by
    have h1 : ((Panel.tate 2 H 0).P s : Matrix Unit Unit ℂ) = 1 := by
      show ((GeneralLinearGroup.scalar Unit (tatePeriodUnit ^ (-0 : ℤ)) : GL Unit ℂ) :
        Matrix Unit Unit ℂ) = 1
      rw [neg_zero, zpow_zero, map_one, Units.val_one]
    rw [h1, Matrix.mul_one, map_pathCol, map_pathCol, kummerPanel_P, val_periodGL]
    ext i j; fin_cases i <;> simp [pathCol, Matrix.mul_apply]

/-- The unit sub-panel is injective. -/
lemma unitMap_mono : (unitMap hz).Mono := by
  intro v w h
  funext u
  have := congrFun h 1
  simpa [unitMap, pathCol, mulVec, dotProduct] using this

/-- (K1) **The rank-two Kummer panel of `y`.** Over the dyadic Kummer system of `y` with
logarithm `z` (K2), there is a sound panel with period matrices `!![2πi, 0; z s, 1]`, weights `0`
and `2`, `F¹` spanned by the image of `dlog y`, connection form `dlog y`, and the path line as a
unit sub-panel. -/
theorem exists_panel :
    ∃ M : Panel 2 H (Fin 2), M.toArithmeticSystem = system hz ∧
      (∀ s, (M.P s).val = !![tatePeriod, 0; z s, 1]) ∧
      (∀ s i v, v ∈ (M.fiber s).W i ↔ (i < 2 → v 0 = 0) ∧ (i < 0 → v 1 = 0)) ∧
      (∀ s i v, (M.P s).val *ᵥ v ∈ (M.fiber s).F i ↔ (1 < i → v 0 = 0) ∧ (0 < i → v 1 = 0)) ∧
      M.Fits (form y) ∧ M.Sound ∧ ∃ u : (Panel.tate 2 H 0).Map M, u.Mono := by
  refine ⟨kummerPanel hz, rfl, fun _ => rfl, fun s i v => ?_, fun s i v => ?_, fits hz,
    sound hz, unitMap hz, unitMap_mono hz⟩
  · change v ∈ kW i ↔ _
    unfold kW
    split_ifs with h1 h2
    · simp [h1, show i < 2 by omega, funext_iff, Fin.forall_fin_two]
    · simp [mem_lineW, h1, h2]
    · simp [h1, h2]
  · change (periodGL (z s) : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v ∈ kF (z s) i ↔ _
    rw [mulVec_periodGL]
    rcases le_or_gt i 0 with h | h
    · rw [kF_of_nonpos h]
      simp [show ¬ 1 < i by omega, show ¬ 0 < i by omega]
    rcases eq_or_lt_of_le (show 1 ≤ i by omega) with h1 | h1
    · subst h1
      rw [kF_one, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨a, ha⟩
        have e0 : a * tatePeriod = tatePeriod * v 0 := by simpa using congrFun ha 0
        have e1 : a * z s = z s * v 0 + v 1 := by simpa using congrFun ha 1
        have hav : a = v 0 := mul_right_cancel₀ tatePeriod_ne (e0.trans (mul_comm _ _))
        subst hav
        exact ⟨fun h => absurd h (lt_irrefl 1), fun _ => by linear_combination -e1⟩
      · rintro ⟨-, hv1⟩
        refine ⟨v 0, ?_⟩
        ext k; fin_cases k <;> simp [hv1 zero_lt_one, mul_comm]
    · rw [kF_of_two_le (by omega), Submodule.mem_bot]
      simp only [h1, h, true_implies]
      constructor
      · intro hv
        have e0 : tatePeriod * v 0 = 0 := by simpa using congrFun hv 0
        have e1 : z s * v 0 + v 1 = 0 := by simpa using congrFun hv 1
        have hv0 : v 0 = 0 := (mul_eq_zero.mp e0).resolve_left tatePeriod_ne
        exact ⟨hv0, by rw [hv0, mul_zero, zero_add] at e1; exact e1⟩
      · rintro ⟨hv0, hv1⟩
        ext k; fin_cases k <;> simp [hv0, hv1]

end SectionConjecture.LogBound.KummerPanel
