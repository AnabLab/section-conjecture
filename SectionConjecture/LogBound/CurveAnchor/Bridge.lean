import SectionConjecture.LogBound.CurveAnchor.Cut
import SectionConjecture.LogBound.CurveAnchor.Follow

/-!
# Corrected transport from interpolation on short rays

Only the ambient points and the parameter logarithms need to be
interpolated. The open path is forced by localization. At the two
ends use the actual shifts to the continuing markings, even if the
given lifts are defined on much longer rays.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.CurveAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Matrix Filter
open scoped unitInterval Topology

variable {D U J : Hall} {e : Edge D.A U.A} {x y : D.Pt}
    {W : Type} [CommRing W] {E : Edge D.A W}

/-- An interpolation over the face path. The logarithms only
have to be continuous away from the start of each ray. -/
structure Bridge (E : Edge D.A W) (p : Path x y) (l : I → Ray E.A) : Prop where
  start (i : I) : (l i).point 0 = (p i).toRingHom.comp E.base
  cont : Continuous (fun v : I × I => (l v.1).point v.2)
  arg : ContinuousOn (fun v : I × I => (l v.1).z v.2) {v | 0 < v.2}
  exp (i j : I) (hj : 0 < j) : Puiseux.q ((l i).z j) = (l i).point j E.t

variable {p : Path x y} {l : I → Ray E.A} (h : Bridge E p l)
include h in
private lemma pos (i j : I) (hj : (l i).point j E.t ≠ 0) : 0 < j := by
  by_contra! h'
  have hj0 : j = 0 := le_antisymm h' bot_le
  apply hj
  rw [hj0, h.start, RingHom.comp_apply, E.zero, map_zero]

variable [Current] (a : MarkedRay U e x.toRingHom) (b : MarkedRay U e y.toRingHom)
    (f : Pass U J)

include h in
/-- Project a bridge to a marking. No choice of a continuous
family of lifts on the auxiliary open is needed. -/
theorem Bridge.follows (F : e.Square E) (face : F.face = RingHom.id _)
    (g : J.A →+* W) (proj : F.openMap.comp g = f.ψ)
    (ha : F.Sends a.ray (l 0)) (hb : F.Sends b.ray (l 1))
    (m : I → J.Mark) (cm : Continuous m)
    (eq : ∀ (i : I) (v : W →+* ℂ), v.comp E.loc = (l i).point 1 →
      v.comp g = J.eval (m i)) :
    Follows J (f.sendLift _ _ (a.up b (D.sail ⟦p⟧))) m := by
  have un (i) : IsUnit ((l i).point 1 E.t) := by
    rw [← h.exp i 1 zero_lt_one]
    exact isUnit_iff_ne_zero.mpr (Puiseux.q_ne _)
  let q (i) := E.unlock _ (un i)
  have uq (i) : (q i).comp E.loc = (l i).point 1 := E.unlock_comp _ _
  have fam : E.Family l := ⟨h.cont, h.arg.mono (fun v hv => pos h _ _ hv)⟩
  refine follows_of_square a b _ f F face g proj l q m ha hb ?_ fam ?_ cm
    (fun i => eq i _ (uq i))
  · exact fun i => ⟨h.start i, (uq i).symm,
      h.cont.comp (continuous_const.prodMk continuous_id),
      fam.arg.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ht),
      fun j hj => h.exp i j (pos h _ _ hj)⟩
  apply E.loc_cont
  simp_rw [uq]
  exact h.cont.comp (continuous_id.prodMk continuous_const)

variable {k : ℕ} [Fact k.Prime] {n : Type} [Fintype n] [DecidableEq n]
    (V : ArithmeticSystem k J n)

omit [Current] in
private theorem cut_shift {m : I → J.Mark} {A : GL n ℚ}
    (h : ∀ᶠ r in 𝓝[>] (0 : I), ∃ d, V.shift (f.lift (a.lift r)) (m r) d = A) :
    ∀ᶠ r in 𝓝[>] (0 : I), ∀ hr : 0 < r, ∃ d,
      V.shift (f.lift ((cut a r hr).lift 1)) (m r) d = A := by
  filter_upwards [h] with r h hr
  simpa only [cut, mul_one] using h

/-- To check the transport law it suffices to interpolate the
prescribed markings for all sufficiently short cuts of the two rays. -/
theorem tr_of_short {m u : I → J.Mark} {A B : GL n ℚ} (r : D.Route x y)
    (ha : ∀ᶠ i in 𝓝[>] (0 : I), ∃ d, V.shift (f.lift (a.lift i)) (m i) d = A)
    (hb : ∀ᶠ i in 𝓝[>] (0 : I), ∃ d, V.shift (f.lift (b.lift i)) (u i) d = B)
    (path : ∀ᶠ i in 𝓝[>] (0 : I), ∀ hi : 0 < i, ∃ z : I → J.Mark,
      z 0 = m i ∧ z 1 = u i ∧
      Follows J (f.sendLift _ _ ((cut a i hi).up (cut b i hi) r)) z) :
    GeneralLinearGroup.map (algebraMap ℚ ℚ_[k]) B * (V.pull f).tr _ _ (a.up b r) =
      GeneralLinearGroup.map (algebraMap ℚ ℚ_[k]) A := by
  have := nhdsGT_neBot_of_exists_gt ⟨1, (zero_lt_one : (0 : I) < 1)⟩
  have H : ∀ᶠ i in 𝓝[>] (0 : I), 0 < i := self_mem_nhdsWithin
  obtain ⟨i, hi, h, d, e⟩ := (H.and (path.and
    ((cut_shift a f V ha).and (cut_shift b f V hb)))).exists
  obtain ⟨z, h0, h1, l⟩ := h hi
  have d' := d hi
  have e' := e hi
  rw [← h0] at d'
  rw [← h1] at e'
  obtain ⟨v, rfl⟩ := d'
  obtain ⟨w, rfl⟩ := e'
  rw [tr_cuts a b (V.pull f) i i hi hi]
  exact l.shifts V v w

/-- Increase the stored logarithm by one turn without changing the lift. -/
def turned : MarkedRay U e x.toRingHom :=
  ⟨a.ray.turn 1, a.lift, a.cont, a.loc, a.runs.turn 1⟩

/-- Moving to the rotated logarithm contributes the inverse of
the positive shift in the corrected marking. -/
theorem inertia_of_short {m u : I → J.Mark} {A T : GL n ℚ}
    (ha : ∀ᶠ i in 𝓝[>] (0 : I), ∃ d, V.shift (f.lift (a.lift i)) (m i) d = A)
    (ht : ∀ᶠ i in 𝓝[>] (0 : I), ∃ d, V.shift (m i) (u i) d = T)
    (path : ∀ᶠ i in 𝓝[>] (0 : I), ∀ hi : 0 < i, ∃ z : I → J.Mark,
      z 0 = m i ∧ z 1 = u i ∧
      Follows J (f.sendLift _ _ ((cut a i hi).up (cut (turned a) i hi) (.refl _))) z) :
    GeneralLinearGroup.map (algebraMap ℚ ℚ_[k]) A * (V.pull f).tr _ _ a.inertia =
      GeneralLinearGroup.map (algebraMap ℚ ℚ_[k]) T⁻¹ *
      GeneralLinearGroup.map (algebraMap ℚ ℚ_[k]) A := by
  have hb : ∀ᶠ i in 𝓝[>] (0 : I), ∃ d,
      V.shift (f.lift ((turned a).lift i)) (u i) d = T * A := by
    filter_upwards [ha, ht] with i ai ti
    obtain ⟨d,rfl⟩ := ai
    obtain ⟨b',rfl⟩ := ti
    exact ⟨d.trans b', V.shift_trans _ _ _ _ _⟩
  have v := tr_of_short a (turned a) f V (.refl _) ha hb path
  rw [map_inv, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← map_mul]
  exact v

end SectionConjecture.LogBound.CurveAnchor
