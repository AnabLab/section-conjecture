import SectionConjecture.LogBound.KummerPanel.SectorSheet
import SectionConjecture.LogBound.MarkedCharts.RootLaw

/-!
# Killing inertia using the order of the turn on a sector

The turn on the chosen frame determines all sheets by simple
transitivity. A power killing that one element therefore kills
inertia on the torsor, even when the group exponent is larger.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux LaurentSeries

variable {A B G : Type} [CommRing A] [CommRing B] [Group G]
  {D : Tab A} {f : B →+* D.L} {x : A →+* ℂ} {F : Torsor B G} {g : G}

/-- A continuous choice of frames on a sector, with its coordinate
change under the positive turn expressed in the right action. -/
structure CuspFrame (φ : B →+* ℂ⸨X⸩) (F : Torsor B G) (g : G) where
  r : ℝ
  pos : 0 < r
  ready : Ready φ r
  loc : sector r → B →+* ℂ
  sums : ∀ z b, HasSumAt (φ b) (q z.val) (loc z b)
  frame : ∀ z, Sol (loc z) F
  cont : ∀ b : F, Continuous (fun z => frame z b)
  turn : ∀ z b, frame (skyStep z) b = frame z (F.act g b)

namespace CuspFrame

variable {φ : B →+* ℂ⸨X⸩} (a : CuspFrame φ F g)

theorem step (z : sector a.r) (k : ℕ) (b : F) :
    a.frame (skyStep^[k] z) b = a.frame z (F.act (g ^ k) b) := by
  induction k generalizing b with
  | zero => simp; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', a.turn, ih, pow_succ, map_mul]
    rfl

/-- Every formal frame has a single label, independent of sector
parameter. -/
theorem label {n : ℕ+} (l : F →+* ℂ⸨X⸩)
    (hl : ∀ b, l (algebraMap B F b) = expand n (φ b)) :
    ∃ k : G, Sheet l n (fun z => ((a.frame z).comp (F.act k)).toRingHom) :=
  sheet_of_frame F a.pos a.ready a.sums a.frame a.cont l hl

/-- It is enough to kill the observed turn on a single sector. -/
theorem bound (p : CuspFrame ((D.mer x 1).comp f) F g) (e : ℕ+)
    (he : g ^ (e : ℕ) = 1) : D.HasInertiaBoundAt f F x e := by
  intro n u b
  obtain ⟨k, hk⟩ := p.label (n := n) u.toRingHom (fun t => by
    rw [Sol.coe_toRingHom, u.commutes, RingHom.comp_apply, RingHom.comp_apply,
      Tab.mer_expand, mul_one])
  apply Sheet.rescale_eq p.pos hk hk (e : ℕ) _ b
  intro z
  apply RingHom.ext
  intro c
  change p.frame _ (F.act k c) = p.frame _ (F.act k c)
  rw [p.step, he, map_one]
  rfl

/-- On a domain it suffices to perform this calculation at one
injective complex realization of the base. -/
theorem healed [Algebra ℚ A] [Algebra.Smooth ℚ A] [IsDomain A]
    (p : CuspFrame ((D.mer x 1).comp f) F g) (hx : Function.Injective x)
    (e : ℕ+) (he : g ^ (e : ℕ) = 1) :
    (D.pow e).Healed ((D.toPow e).comp f) F := by
  have := MarkedCharts.rootLaw
  apply RootLaw.heal_pow
  intro I hI
  refine ⟨x, ?_, p.bound e he⟩
  rw [(RingHom.injective_iff_ker_eq_bot x).mp hx]
  exact le_antisymm bot_le (hI.2 ⟨inferInstance, le_rfl⟩ bot_le)

end CuspFrame

end SectionConjecture.LogBound.KummerPanel
