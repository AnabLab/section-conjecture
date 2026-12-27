import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Complex

/-!
# Substituting an analytic parameter into a Laurent germ

Separate the order from the analytic factor. The substitution on
the latter is the ordinary Taylor substitution, while the power of
the parameter is allowed to have either sign.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence Filter LaurentSeries PowerSeries
open scoped Topology

private theorem pow_atZero {s : ℂ⸨X⸩} {f : ℂ → ℂ} (hs : AtZero s f) (n : ℕ) :
    AtZero (s ^ n) (fun z => f z ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact AtZero.one
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hs

private theorem zpow_atZero {s : ℂ⸨X⸩} {f : ℂ → ℂ} (hs : AtZero s f) (n : ℤ) :
    AtZero (s ^ n) (fun z => f z ^ n) := by
  cases n with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact pow_atZero hs n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact (pow_atZero hs (n+1)).inv

local notation "ι" => algebraMap ℂ⟦X⟧ ℂ⸨X⸩

theorem laurent_change {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (h₀ : g 0 = 0)
    (ht : Tendsto g (𝓝[≠] 0) (𝓝[≠] 0))
    (j : ℂ⸨X⸩ →+* ℂ⸨X⸩)
    (hj : ∀ p, j (ι p) = ι (PowerSeries.subst (taylorSeries 0 g) p))
    {s : ℂ⸨X⸩} {f : ℂ → ℂ} (hs : AtZero s f) :
    AtZero (j s) (f ∘ g) := by
  obtain ⟨h, hh, eq, _⟩ := hs.normal
  have xid : AtZero (ι X) id := by
    have t := AtZero.taylor (analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ)))
    simpa using t
  have es : s = ι X ^ s.order * ι (taylorSeries 0 h) :=
    (hs.congr eq).unique ((zpow_atZero xid _).mul (AtZero.taylor hh))
  have hx : j (ι X) = ι (taylorSeries 0 g) := by
    have ha : constantCoeff (taylorSeries 0 g) = 0 := by simp [h₀]
    rw [hj, subst_X (HasSubst.of_constantCoeff_zero ha)]
  have ej := congrArg j es
  rw [map_mul, map_zpow₀, hx, hj, ← taylorSeries_comp_zero hh hg h₀] at ej
  rw [ej]
  exact ((zpow_atZero (AtZero.taylor hg) _).mul
    (AtZero.taylor (hh.comp_of_eq hg h₀))).congr (eq.comp_tendsto ht).symm

/-- Choose the change on the formal and punctured discs together.
On the punctured disc this change also represents analytic composition. -/
theorem exists_laurent_change {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (h₀ : g 0 = 0)
    (ht : Tendsto g (𝓝[≠] 0) (𝓝[≠] 0)) (hu : IsUnit (ι (taylorSeries 0 g))) :
    ∃ (i : ℂ⟦X⟧ →+* ℂ⟦X⟧) (j : ℂ⸨X⸩ →+* ℂ⸨X⸩),
      i X = taylorSeries 0 g ∧ (∀ a, i (C a) = C a) ∧
      (∀ a, constantCoeff (i a) = constantCoeff a) ∧
      (∀ a, j (ι a) = ι (i a)) ∧
      ∀ ⦃s : ℂ⸨X⸩⦄ ⦃f : ℂ → ℂ⦄, AtZero s f → AtZero (j s) (f ∘ g) := by
  have h : constantCoeff (taylorSeries 0 g) = 0 := by simp [h₀]
  let i : ℂ⟦X⟧ →ₐ[ℂ] ℂ⟦X⟧ := substAlgHom (HasSubst.of_constantCoeff_zero h)
  have hi : i X = taylorSeries 0 g := substAlgHom_X _
  have hw : IsUnit (((ι).comp i.toRingHom) X) := by
    change IsUnit (ι (i X))
    rwa [hi]
  let j : ℂ⸨X⸩ →+* ℂ⸨X⸩ := IsLocalization.Away.lift X hw
  have hj (a : ℂ⟦X⟧) : j (ι a) = ι (i a) := IsLocalization.Away.lift_eq X hw a
  refine ⟨i.toRingHom, j, hi, i.commutes, fun a => ?_, hj,
    fun _ _ hs => laurent_change hg h₀ ht j (fun p => ?_) hs⟩
  · change constantCoeff (i a) = _
    rw [show i a = PowerSeries.subst (taylorSeries 0 g) a from
      congrFun (coe_substAlgHom (HasSubst.of_constantCoeff_zero h)) a]
    exact constantCoeff_subst_of_constantCoeff_zero h a
  · rw [hj, show i p = PowerSeries.subst (taylorSeries 0 g) p from
      congrFun (coe_substAlgHom (HasSubst.of_constantCoeff_zero h)) p]

end SectionConjecture.LogBound.KummerPanel
