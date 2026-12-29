import SectionConjecture.LogBound.PlaneAnchor.StripRoute
import SectionConjecture.LogBound.PlaneAnchor.StripPatch

/-!
# Transport in the actual ray markings

The lift followed through the strip can differ from the periods' prescribed
marking at either end. Pass through the common marking at each end, using
the correction found on the whole turn. For a positive logarithmic turn the
inertia operator in the corrected coordinates is the inverse turn.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.MarkedStrip

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Filter Matrix CurveAnchor
open scoped Topology unitInterval

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n] {V : Panel 2 H n}

local notation "ι" => GeneralLinearGroup.map (n := n) (algebraMap ℚ ℚ_[2])

/-- Compare two marks through the same period marking. -/
theorem via_mark {p q m : H.Mark} {A B : GL n ℚ}
    (hp : ∃ e, V.shift p m e = A) (hq : ∃ e, V.shift q m e = B) :
    ∃ e, V.shift p q e = B⁻¹ * A := by
  obtain ⟨d, rfl⟩ := hp
  obtain ⟨e, rfl⟩ := hq
  refine ⟨d.trans e.symm, ?_⟩
  rw [eq_inv_mul_iff_mul_eq, ← V.shift_trans]

variable [Current] {D U : Hall} {e : Edge D.A U.A} {s t : D.Pt}

/-- Pass from the two ray corrections to transport in the markings
prescribed by the period expansions at the ends of the strip. -/
theorem strip_transport (a : MarkedRay U e s.toRingHom) (b : MarkedRay U e t.toRingHom)
    (f : Pass U H) (r : D.Route s t) (p q : I → H.Mark) (m : I → I → H.Mark)
    (A B C E : GL n ℚ)
    (ha : ∀ᶠ i in 𝓝[>] (0 : I), ∃ d, V.shift (f.lift (a.lift i)) (p i) d = A)
    (hb : ∀ᶠ i in 𝓝[>] (0 : I), ∃ d, V.shift (f.lift (b.lift i)) (q i) d = B)
    (hc : ∀ᶠ i in 𝓝[>] (0 : I), ∃ d, V.shift (m i 0) (p i) d = C)
    (he : ∀ᶠ i in 𝓝[>] (0 : I), ∃ d, V.shift (m i 1) (q i) d = E)
    (path : ∀ᶠ i in 𝓝[>] (0 : I), ∀ hi : 0 < i,
      Follows H (f.sendLift _ _ ((cut a i hi).up (cut b i hi) r)) (m i)) :
    ι B * (V.toArithmeticSystem.pull f).tr _ _ (a.up b r) = ι (E * C⁻¹) * ι A := by
  have tr := tr_of_short a b f V.toArithmeticSystem r
    (m := fun i => m i 0) (u := fun i => m i 1)
    ((ha.and hc).mono fun _ h => via_mark h.1 h.2)
    ((hb.and he).mono fun _ h => via_mark h.1 h.2)
    (path.mono fun i h hi => ⟨m i, rfl, rfl, h hi⟩)
  rw [map_mul, map_inv, mul_assoc, inv_mul_eq_iff_eq_mul, map_mul, ← mul_assoc, ← map_mul] at tr
  exact tr

variable {X : Type*} [TopologicalSpace X] {x : X} {w : X → ℂ} (S : MarkedStrip V x w)

/-- A lifted turn gives the *inverse* of the positive Betti shift on inertia.
The rational change B is the one used in the ray period formula. -/
theorem ray_inertia (a : MarkedRay U e s.toRingHom) (f : Pass U H)
    {y : I → X} {z : I → ℂ} (hy : Tendsto y (𝓝[>] 0) (𝓝 x))
    (hq : ∀ᶠ i in 𝓝[>] (0 : I), Puiseux.q (z i) = w (y i))
    (m : I → I → H.Mark) (B C : GL n ℚ)
    (hb : ∀ᶠ i in 𝓝[>] (0 : I), ∃ d,
      V.shift (f.lift (a.lift i)) (S.mark (y i) (z i)) d = B)
    (hc : ∀ᶠ i in 𝓝[>] (0 : I),
      (∃ d, V.shift (m i 0) (S.mark (y i) (z i)) d = C) ∧
      (∃ d, V.shift (m i 1) (S.mark (y i) (z i + 1)) d = C))
    (path : ∀ᶠ i in 𝓝[>] (0 : I), ∀ hi : 0 < i,
      Follows H (f.sendLift _ _ ((cut a i hi).up (cut (turned a) i hi) (.refl _))) (m i)) :
    ∃ T : GL n ℚ, T.val = 1 + S.N ∧
      ι B * (V.toArithmeticSystem.pull f).tr _ _ a.inertia = ι T⁻¹ * ι B := by
  have := nhdsGT_neBot_of_exists_gt ⟨1, (zero_lt_one : (0 : I) < 1)⟩
  obtain ⟨i, hi, h⟩ := (hq.and (hy.eventually S.positive_turn)).exists
  obtain ⟨e', ht⟩ := h _ hi
  let T := V.shift _ _ e'
  have ht' : T.val = 1 + S.N := ht
  have hb' : ∀ᶠ i in 𝓝[>] (0 : I), ∃ d,
      V.shift (f.lift ((turned a).lift i)) (S.mark (y i) (z i + 1)) d = T * B := by
    filter_upwards [S.corrected_turn hy hq _ B hb] with j hj
    obtain ⟨d, hd⟩ := hj
    exact ⟨d, Units.ext (hd.trans (by rw [Units.val_mul, ht']))⟩
  have tr := strip_transport a (turned a) f (.refl _) _ _ m B (T * B) C C hb hb'
    (hc.mono fun _ h => h.1) (hc.mono fun _ h => h.2) path
  rw [mul_inv_cancel, map_one, one_mul, map_mul, mul_assoc] at tr
  exact ⟨T, ht', by rw [map_inv, eq_inv_mul_iff_mul_eq]; exact tr⟩

end SectionConjecture.LogBound.PlaneAnchor.MarkedStrip
