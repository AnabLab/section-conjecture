import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Convergence
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.LogCoordinates
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.InertiaTest
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Torsor

/-!
# Identifying formal frames with analytic sheets on a sector

Read the Laurent expansion at the logarithm divided by its denominator.
A formal solution of a finite étale cover then agrees on the entire
sector with any continuous lift having the same value at one point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux LaurentSeries

variable {A B : Type} [CommRing A] [CommRing B] {r : ℝ} {n : ℕ+}

/-- A single expansion for the marked sheet on a whole sector. -/
def Sheet (l : B →+* ℂ⸨X⸩) (n : ℕ+) (p : sector r → B →+* ℂ) : Prop :=
  ∀ z b, HasSumAt (l b) (q (z.val / (n : ℕ))) (p z b)

theorem Sheet.rescale_eq {l l' : B →+* ℂ⸨X⸩} {p p' : sector r → B →+* ℂ}
    (hr : 0 < r) (h : Sheet l n p) (h' : Sheet l' n p')
    (k : ℕ) (hk : ∀ z, p (skyStep^[k] z) = p' z) (b : B) :
    rescale (qUnit ((k : ℂ) / (n : ℕ))) (l b) = l' b := by
  let ρ := rootRad r n
  have make (w : ℂ) (hw : w ∈ LaurentSeries.punctured ρ) :
      ∃ z : sector r, q (z.val / (n : ℕ)) = w := by
    obtain ⟨v, hv⟩ := surj_lid (⟨w, hw⟩ : LaurentSeries.punctured ρ)
    refine ⟨scale hr n v, ?_⟩
    change q (v.val * (n : ℕ) / (n : ℕ)) = _
    rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr n.pos.ne')]
    exact congrArg Subtype.val hv
  have he (w : ℂ) (hw : w ∈ LaurentSeries.punctured ρ) :
      HasSumAt (rescale (qUnit ((k : ℂ) / (n : ℕ))) (l b)) w ((l' b).sumAt w) ∧
      HasSumAt (l' b) w ((l' b).sumAt w) := by
    obtain ⟨z, rfl⟩ := make w hw
    rw [(h' z b).sumAt, hasSumAt_rescale]
    refine ⟨?_, h' z b⟩
    have e := h (skyStep^[k] z) b
    rw [coe_skyStep_iterate, add_div, q_add, mul_comm, hk] at e
    exact e
  exact Represents.unique (fun w h0 hw => (he w ⟨h0, hw⟩).1)
    (fun w h0 hw => (he w ⟨h0, hw⟩).2) (rootRad_pos hr n)

theorem sheet_of_branch [Algebra A B] [Algebra.Etale A B] [Module.Finite A B]
    (hr : 0 < r) {φ : A →+* ℂ⸨X⸩} {x : sector r → A →+* ℂ}
    (hφ : Ready φ r) (hx : ∀ z a, HasSumAt (φ a) (q z.val) (x z a))
    (l : B →+* ℂ⸨X⸩) (hl : ∀ a, l (algebraMap A B a) = expand n (φ a)) :
    ∃ y : ∀ z, Sol (x z) B, (∀ b : B, Continuous (fun z => y z b)) ∧
      Sheet l n (fun z => (y z).toRingHom) := by
  have h : Branch ⟨φ, 0⟩ n l := hl
  have hready := h.ready hr hφ
  let w (z : sector r) : LaurentSeries.punctured (rootRad r n) :=
    ⟨_, punctured_q_div n z.property⟩
  have hw : Continuous w := (continuous_q.comp
    (continuous_subtype_val.div_const ((n : ℕ) : ℂ))).subtype_mk _
  have hs (z : sector r) (a : A) : hready.eval (w z) (algebraMap A _ a) = x z a := by
    apply (hready.sum_eval _ _).unique
    rw [hl, hasSumAt_expand]
    change HasSumAt _ (q (z.val / (n : ℕ)) ^ (n : ℕ)) _
    rw [q_div_pow]
    exact hx z a
  exact ⟨fun z => ⟨hready.eval (w z), hs z⟩,
    fun b => (hready.continuous_eval b).comp hw, fun z => hready.sum_eval (w z)⟩

variable {G : Type} [Group G] (F : Torsor A G)

/-- Identify the entire sheet by the action on a single fibre. -/
theorem sheet_of_frame (hr : 0 < r) {φ : A →+* ℂ⸨X⸩} {x : sector r → A →+* ℂ}
    (hφ : Ready φ r) (hx : ∀ z a, HasSumAt (φ a) (q z.val) (x z a))
    (p : ∀ z, Sol (x z) F) (cont : ∀ b : F, Continuous (fun z => p z b))
    (l : F →+* ℂ⸨X⸩) (hl : ∀ a, l (algebraMap A F a) = expand n (φ a)) :
    ∃ k : G, Sheet l n (fun z => ((p z).comp (F.act k)).toRingHom) := by
  have := sector_simplyConnected hr
  obtain ⟨y, cy, hy⟩ := sheet_of_branch hr hφ hx l hl
  obtain ⟨z⟩ := sector_nonempty hr |>.to_subtype
  obtain ⟨k, hk, _⟩ := F.unique (x z) (p z) (y z)
  have eq : (fun z => (p z).comp (F.act k⁻¹)) = y :=
    unique_family (fun b => cont _) cy z hk
  exact ⟨k⁻¹, by rw [← eq] at hy; exact hy⟩

end SectionConjecture.LogBound.KummerPanel
