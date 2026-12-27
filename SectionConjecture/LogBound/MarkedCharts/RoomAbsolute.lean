import SectionConjecture.LogBound.MarkedCharts.Restrict

/-!
# A common polydisk for a room lift and its markings

Step P2 of H9 of the log bound (issue #3233; it feeds the endpoint estimate of #2885).
A room lift `L` (`MarkedChart.RoomLift`) sends every element of the room to a power series in
the mixed variables `(u, z^{1/e})`. Suppose that each of these series has geometrically bounded
coefficients, and that such a series converges absolutely on some polydisk. Then *one* polydisk
works for all room elements, with room for an outer corner, and for all mixed markings at the
points off the root divisor `z^{1/e} = 0` (`absolute_roomLift`).

The room is a `ℚ`-algebra of finite type, so the least radius of finitely many generators
serves for all elements: absolutely convergent series form a ring. A marking is a room series
divided by a power of the root variable (openai/math's `Room.sweep`).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.Convergence

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux

namespace RoomAbsolute

/-- Absolute summability of a power series is absolute convergence of its Puiseux series, also
at points with vanishing coordinates. -/
theorem absolute_sew {J K : Type*} [Fintype J] [Field K] (σ : K →+* ℂ) (w : J → ℂ)
    (f : MvPowerSeries J K)
    (h : Summable fun n : J →₀ ℕ =>
      ‖MvPowerSeries.coeff n (MvPowerSeries.map σ f)‖ * ∏ i, ‖w i‖ ^ n i) :
    Absolute σ w (sew J K f) where
  regular i hi j _ := by
    by_contra hj
    exact hi (coeff_sew_of_not_nonneg f fun h0 => hj (h0 j))
  summable := by
    refine (Sew.extend_injective.summable_iff fun i hi => ?_).1 (h.congr fun n => ?_)
    · rw [term, coeff_sew_of_not_nonneg f (mt (Sew.mem_range_extend i).2 hi), map_zero, zero_mul,
        norm_zero]
    · rw [Function.comp_apply, term, coeff_sew, norm_mul, MvPowerSeries.coeff_map, mon, norm_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      change _ = ‖w j ^ ((n j : ℕ) : ℤ)‖
      rw [zpow_natCast, norm_pow]

/-- A ring map from a `ℚ`-algebra of finite type to Puiseux series converges absolutely on one
polydisk if each of its values converges absolutely on some polydisk. -/
theorem exists_radius {J K E : Type*} [Fintype J] [Field K] [CommRing E]
    (i : ℚ →+* E) (hi : i.FiniteType) (σ : K →+* ℂ) (φ : E →+* Puiseux J K)
    (h : ∀ x, ∃ r > 0, ∀ w : J → ℂ, (∀ i, ‖w i‖ < r) → Absolute σ w (φ x)) :
    ∃ r > 0, ∀ w : J → ℂ, (∀ i, ‖w i‖ < r) → ∀ x, Absolute σ w (φ x) := by
  classical
  let _ := i.toAlgebra
  obtain ⟨s, hs⟩ := (show Algebra.FiniteType ℚ E from hi).out
  choose ρ hρ hw using h
  obtain ⟨r, hr, hrs⟩ : ∃ r > 0, ∀ x ∈ s, r ≤ ρ x := by
    refine ⟨(insert 1 (s.image ρ)).min' (Finset.insert_nonempty _ _), ?_, fun x hx =>
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ρ hx))⟩
    rw [gt_iff_lt, Finset.lt_min'_iff]
    intro y hy
    obtain rfl | hy := Finset.mem_insert.1 hy
    · exact one_pos
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
      exact hρ x
  refine ⟨r, hr, fun w hwr x => ?_⟩
  have hx : x ∈ Algebra.adjoin ℚ (s : Set E) := hs ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hw x w fun i => (hwr i).trans_le (hrs x hx)
  | algebraMap a =>
    have : CharZero K := (RingHom.charZero_iff σ.injective).2 inferInstance
    have e : φ.comp (algebraMap ℚ E) = HahnSeries.C.comp (algebraMap ℚ K) :=
      RingHom.ext_rat _ _
    have ea : φ (algebraMap ℚ E a) = HahnSeries.C (algebraMap ℚ K a) := RingHom.congr_fun e a
    rw [ea]
    exact absolute_C _
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy

/-- The room of a room lift is of finite type over `ℚ`: it is étale over polynomials over the
smooth chart. -/
theorem finiteType_room {S : Bottom} {M : MarkedChart S} {U : Coords S} (L : M.RoomLift U) :
    (L.r.rail.comp (algebraMap ℚ (Polynomial S.A))).FiniteType := by
  have h1 : Algebra.FiniteType ℚ S.A := inferInstance
  have h2 : Algebra.FiniteType ℚ (Polynomial S.A) := h1.trans inferInstance
  have h3 : L.r.rail.FiniteType := by
    let _ := L.r.rail.toAlgebra
    have : Algebra.Etale (Polynomial S.A) L.r.E := L.r.rail_etale
    exact (inferInstance : Algebra.FiniteType (Polynomial S.A) L.r.E)
  exact h3.comp ((RingHom.finiteType_algebraMap).2 h2)

/-- Off the root divisor, a marking converges absolutely where the room series do: it is a room
series times a power of the inverse of the root variable. -/
theorem absolute_marking {S : Bottom} {M : MarkedChart S} {U : Coords S} (L : M.RoomLift U)
    (σ₀ : qbar →+* ℂ) (w : U.Var → ℂ) (hw : w none ≠ 0)
    (h : ∀ x, Absolute σ₀ w ((sew U.Var qbar).comp L.δ x)) (f : M.F.A) :
    Absolute σ₀ w (L.marking f) := by
  obtain ⟨x, n, -, hx⟩ := L.r.sweep (L.r.take f)
  have hm : L.marking f * U.zRoot ^ n = (sew U.Var qbar).comp L.δ x :=
    hx (U.baseSeries M.q) U.zRoot L.sew_comp_lift L.pass_algebraMap
  have e : L.marking f = (sew U.Var qbar).comp L.δ x *
      HahnSeries.single (-Pi.single none (n : ℤ)) 1 := by
    rw [← hm, U.zRoot_pow, mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, mul_one]
    exact (mul_one _).symm
  rw [e]
  refine (h x).mul (absolute_single _ fun j hj => ?_)
  have hne : j ≠ none := by
    rintro rfl
    exact hw hj
  simp [hne]

end RoomAbsolute

variable {S : Bottom} {M : MarkedChart S} {U : Coords S}

/-- One polydisk gives absolute convergence for the lift, with room for an outer
corner, and for the mixed markings off the root divisor. -/
theorem absolute_roomLift (L : M.RoomLift U) (σ₀ : qbar →+* ℂ)
    (hLift : ∀ x : L.r.E, (∃ C R : ℝ, 0 < R ∧ ∀ n,
        ‖MvPowerSeries.coeff n (MvPowerSeries.map σ₀ (L.δ x))‖ ≤ C * R ^ Finsupp.degree n))
    (hsum : ∀ {f : MvPowerSeries U.Var ℂ}, (∃ C R : ℝ, 0 < R ∧ ∀ n,
        ‖MvPowerSeries.coeff n f‖ ≤ C * R ^ Finsupp.degree n) →
      ∃ r > 0, ∀ w : U.Var → ℂ, (∀ i, ‖w i‖ < r) →
        Summable fun n : U.Var →₀ ℕ => ‖MvPowerSeries.coeff n f‖ * ∏ i, ‖w i‖ ^ n i) :
    ∃ r > 0, ∀ w : U.Var → ℂ, (∀ i, ‖w i‖ < r) →
      (∀ x, ∃ b : U.Var → ℂ, Absolute σ₀ b ((sew U.Var qbar).comp L.δ x) ∧
        ∀ i, ‖w i‖ < ‖b i‖) ∧
      (∀ x, Absolute σ₀ w ((sew U.Var qbar).comp L.δ x)) ∧
      (w none ≠ 0 → ∀ f, Absolute σ₀ w (L.marking f)) := by
  obtain ⟨R, hR, h⟩ := RoomAbsolute.exists_radius _ (RoomAbsolute.finiteType_room L) σ₀
    ((sew U.Var qbar).comp L.δ) fun x => by
      obtain ⟨r, hr, hs⟩ := hsum (hLift x)
      exact ⟨r, hr, fun w hw => RoomAbsolute.absolute_sew σ₀ w (L.δ x) (hs w hw)⟩
  refine ⟨R / 2, half_pos hR, fun w hw => ?_⟩
  have hb : ‖((R / 2 : ℝ) : ℂ)‖ = R / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hR).le]
  have hwR := h w fun i => (hw i).trans (half_lt_self hR)
  exact ⟨fun x => ⟨fun _ => ((R / 2 : ℝ) : ℂ), h _ (fun _ => hb.trans_lt (half_lt_self hR)) x,
    fun i => (hw i).trans_eq hb.symm⟩, hwR, fun h0 => RoomAbsolute.absolute_marking L σ₀ w h0 hwR⟩

end SectionConjecture.LogBound.MarkedCharts.Convergence
