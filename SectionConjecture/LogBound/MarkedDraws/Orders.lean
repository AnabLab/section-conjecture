import SectionConjecture.LogBound.SpecializedProjection.Readings
import SectionConjecture.LogBound.SpecializedProjection.Supply
import SectionConjecture.LogBound.ReceiverCost.Requests

/-!
# The reduced order of the actual marked sample

Proposition 12.1, (12.2)–(12.4). The level held by
SpecializedProjection.Selected includes the fixed binary cost
of the field and multiple.
-/

namespace SectionConjecture.LogBound.MarkedDraws

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ} (S : r.Selected E D B W t i)

/-- The full order together with its two retained levels
determines the reduced order. -/
theorem same {u v : Tower} (h : u.T = v.T) (hN : u.N = v.N) (hM : u.M = v.M) :
    u = v := by
  have hD : u.D = v.D := by
    apply Nat.eq_of_mul_eq_mul_left u.index
    rw [← u.factors, h, v.factors, hM]
  cases u
  cases v
  congr

include S in
/-- A chosen sample has the correct binary divisibility. -/
theorem feasible : (r.increase t).feasible i := by
  change 2 ^ (f.s (r.round.index i) + t) ∣ (2 : ℕ) ^ r.level i
  rw [← S.index, ← S.longLevel, S.T.factors]
  exact dvd_mul_right _ _

/-- Identify all fields of the prescribed tower without
reselecting the closed sample. -/
theorem tower : S.T = (r.increase t).tower i (feasible S) :=
  same S.longLevel S.shortLevel S.index

/-- One lower bound for every marked sample at the given stage.
The box and the binary index precede the stage. -/
theorem large (q : ℕ) :
    ∀ᶠ i in atTop, 1 < (r.round.k i : ℝ) ∧
      ∀ S : r.Selected E D B W t i, 2 * (q + 1) ≤ S.T.D := by
  have hk : Tendsto (fun i => (r.round.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp r.round.increasing.tendsto_atTop
  have hp := half_pos r.window.positive
  have he := (tendsto_rpow_atTop (show 0 < r.window.lambda₀ - r.window.lambda₀ / 2 by
    linarith)).comp hk
  filter_upwards [hk.eventually_gt_atTop 1,
    he.eventually_ge_atTop (↑(2 * (q + 1) : ℕ) : ℝ),
    (r.increase t).quotient _ hp] with i hi hd hm
  refine ⟨hi, fun S => ?_⟩
  rw [tower S]
  exact_mod_cast hd.trans (hm (feasible S))

set_option maxHeartbeats 380000 in
/-- The specialized family used for all requests, before a
cloud index, a replica number, or any exponents of losses
are specified. The width parameter q belongs to a fixed box. -/
structure Packet (r : Stages f C₁) (E : IntermediateField f.π.F ℂ_[p])
    (D : s.Ring c) (B : Disk l.T ℂ_[p]) (W : Set (D.S → ℂ_[p])) (t i q : ℕ) where
  point : r.Selected E D B W t i
  size : 1 < (r.round.k i : ℝ)
  large : 2 * (q + 1) ≤ point.T.D
  [ground : Algebra f.π.F point.C.sample.s.L]
  [tower : IsScalarTower f.π.F (Stages.fixedField f E) point.C.sample.s.L]
  readings : point.Readings

/-- Use the two canonical roots at one point, without changing
the height bound or the closed sample field. -/
theorem packet [FiniteDimensional f.π.F E] {q : ℕ}
    (hk : 1 < (r.round.k i : ℝ)) (hd : 2 * (q + 1) ≤ S.T.D) :
    Nonempty (Packet r E D B W t i q) := by
  let _ : Algebra f.π.F S.C.sample.s.L :=
    Algebra.compHom _ (algebraMap f.π.F (Stages.fixedField f E))
  have : IsScalarTower f.π.F (Stages.fixedField f E) S.C.sample.s.L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨R⟩ := S.readings
  exact ⟨⟨S, hk, hd, R⟩⟩

/-- One fixed field and binary index suffice for every fixed
open condition and every fixed box. All late stages then have
a packet. No exponent loss occurs in its construction. -/
theorem supply [CharZero k] [Algebra.IsAlgebraic ℚ k] (ha : r.Affine)
    {σ α : Type} {u : σ → l.T.R} {T : Division.Tower l.sectionAtZero u}
    {z : α → l.T.R} {J : Finset (PadicAlgCl p)} {A : Patch T (PadicAlgCl p)}
    (h : Counterexample.Original.Charts.Nested A B)
    (a : Counterexample.Original.Charts.LocalData A z J s)
    (E₀ : IntermediateField f.π.F ℂ_[p]) [FiniteDimensional f.π.F E₀] :
    ∃ (D : s.Ring c) (E : IntermediateField f.π.F ℂ_[p]) (t : ℕ),
      FiniteDimensional f.π.F E ∧ E₀ ≤ E ∧
      ∀ W ∈ 𝓝 (D.localPoint : D.S → ℂ_[p]), ∀ q : ℕ,
        ∀ᶠ i in atTop, Nonempty (Packet r E D B W t i q) := by
  obtain ⟨D, E, t, hE, h₀, hp⟩ := ha.supply h a E₀
  refine ⟨D, E, t, hE, h₀, fun W hW q => ?_⟩
  filter_upwards [hp W hW, large (r := r) (E := E) (B := B) (D := D)
    (W := W) (t := t) q] with i hS hq
  obtain ⟨S⟩ := hS
  exact packet S hq.1 (hq.2 S)

end
end SectionConjecture.LogBound.MarkedDraws
