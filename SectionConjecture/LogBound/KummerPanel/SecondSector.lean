import SectionConjecture.LogBound.KummerPanel.SectorComparison
import SectionConjecture.LogBound.KummerPanel.LaurentChange
import SectionConjecture.LogBound.KummerPanel.BentSector

/-!
# Analytic reading of the second normalized frame

Both marks in the finite comparison are now identified on the
original sector. The second one uses the branch set by the specified
logarithm and the logarithm of the Möbius denominator near 1.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open Matrix PowerSeries LaurentSeries PeriodLemmas.Kummer

attribute [local instance] hall_smooth

variable {H : Hall} {B : Type} [CommRing B]
  {n : Type} [Fintype n] [DecidableEq n] {b : ℕ} {N : Matrix n n (ZMod (2 ^ b))}
  {hn : N * N = 0} {F : Torsor B (GL n (ZMod (2 ^ b)))}
  {φ : B →+* ℂ⸨X⸩} {a : CuspFrame φ F (rotation hn 1)}
  {D E : Tab H.A} {f : B →+* D.L} {g : B →+* E.L} {y : H.Aˣ} {z : C(H.Mark, ℂ)}

local notation "ι" => algebraMap ℂ⟦X⟧ ℂ⸨X⸩

/-- At each mark, one disk works for all the functions on the frame cover. -/
theorem Panel.second_sector (p : Panel hn F a D f E g y z) (t : H.Mark) :
    ∃ l : F →+* ℂ⸨X⸩,
      Specializes E g (E.jet (H.port (H.loc t)).rv 1) (p.v t).toRingHom l ∧
      ∃ δ : ℝ, 0 < δ ∧ ∃ he : ∀ w : Puiseux.sector δ, bent (H.eval t y) (z t) w.val ∈ Puiseux.sector a.r,
        Sheet l (order b) (fun w => (a.frame ⟨_, he w⟩).toRingHom) := by
  obtain ⟨l, hl, hs⟩ := p.sector t
  obtain ⟨l', q, u, hu, he, ha, hw, hq, ht⟩ := p.compatible t
  refine ⟨l', ht, ?_⟩
  let m := order b
  let v := H.eval t y
  have eu : u = taylorSeries 0 (unitRoot v m) := by
    apply (mobius_root m.pos.ne' (isUnit_iff_ne_zero.mpr
      (Nat.cast_ne_zero.mpr m.pos.ne' : ((m : ℕ) : ℂ) ≠ 0)) v).unique
    · rw [port_rv] at he
      exact ⟨hu, he⟩
    · exact unitRoot_series v m
  have ep : taylorSeries 0 (parameter v (z t) m) = q D.w := by
    rw [parameter_series, hw, eu]
    have hβ : Complex.exp (z t / (m : ℕ)) = fraction 2 b (z t) := by
      rw [fraction, show (m : ℕ) = 2 ^ b from rfl, Nat.cast_pow]
    rw [hβ]
  have hw' : IsUnit (ι (taylorSeries 0 (parameter v (z t) m))) := by
    rw [ep, hw, map_mul, map_mul]
    have hβ : IsUnit (fraction 2 b (z t)) := isUnit_iff_ne_zero.mpr (Complex.exp_ne_zero _)
    have hu' : IsUnit u := isUnit_iff_constantCoeff.mpr (hu ▸ isUnit_one)
    exact (((hβ.map C).map _).mul (IsLocalization.Away.algebraMap_isUnit X)).mul (hu'.map _)
  obtain ⟨i, j, hi, hc, h₀, hj, hsum⟩ := exists_laurent_change (parameter_analytic v (z t) m)
    (parameter_zero ..) (parameter_lim ..) hw'
  have eq : i.comp (D.jet (H.port (H.loc t)).rv 1) = q := by
    apply D.extR <;> simp [hc, hi, ha, ep]
  have h := hl.subst i j h₀ hj
  rw [eq] at h
  rw [← h.laurent p.first hq]
  exact hs.change a.pos v (z t) j hsum

end SectionConjecture.LogBound.KummerPanel
