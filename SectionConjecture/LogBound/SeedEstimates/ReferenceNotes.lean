import SectionConjecture.LogBound.SeedEstimates.ReferenceSheets
import SectionConjecture.LogBound.SeedEstimates.ExcursionOrder

/-!
# The reference column from a single horizontal sample

Trcal 238–246. The auxiliary shear is given in the issued marking at
one horizontal sample. Compare that sample to the tip of the reference
excursion by a deck transformation on the half-plane. Its integral
monodromy transports the auxiliary vector, and its reduction acts on
the main labels of the same wire.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds SurfaceMetric Transport PeriodCalibration MarkedCharts
open Schanuel Circuit Arena MumfordTate.Spec VolumeComparison AnnularComparison
open DiagramBounds FourierGates Adapter Puiseux MovingGates Filter Matrix
open scoped Grid Alphabet UpperHalfPlane

variable {b : TensorBand} {S : Bottom} {M : MarkedChart S}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {t : T}

/-- It suffices to identify the arithmetic row at one sample on the
auxiliary section. The reference path can end at a different lift. -/
theorem Reads.of_sample (s : HyperbolicMarking P t) (B : MarkedBlock P b.n)
    (m : MarkedLine M s.p b) (main : M.G →* Equiv.Perm b.X) (τ : Equiv.Perm b.X)
    (rep : m.action.comp m.δ = (PeriodCalibration.labels b).comp (s.mon B))
    (action : ∀ g, main g = τ⁻¹ * m.action g * τ)
    {y z : ℍ} {δ : M.F.A →+* ℂ} {row : Token b} (i : b.n) (u : B.gen.Name)
    (lands : s.loft.mark y ∈ P.landing) (sample : m.β z = δ)
    (hit : row = (left b τ)⁻¹ *
      (flick b false i (B.gen.note u (s.loft.mark z)))⁻¹ * left b τ) :
    Reads m main τ y δ row i (B.gen.note u (s.loft.mark y)) := by
  intro g hg
  have base : s.p y = s.p z := by
    apply Subtype.ext
    rw [← m.coord, ← m.coord, sample, ← hg, M.F.push_apply, Jet.coord, AlgEquiv.commutes]
  have := Hull.holds
  have reg : Reg s.p := Hull.model_reg m.cover.toModel
  obtain ⟨γ, rfl⟩ := reg.transitive base
  have same : g = m.δ γ := by
    have h := PadicMatch.existsUnique_push_eq M (y := m.β y) (z := m.β (γ.val y))
      (fun x => RingHom.congr_fun ((m.fixed _).trans (m.fixed _).symm) x)
      ((m.coord y).trans ((congrArg Subtype.val base).trans (m.coord _).symm))
    exact h.unique (hg.trans sample.symm) (m.act γ y)
  have act : m.action g = PeriodCalibration.labels b (s.mon B γ) := by
    rw [same]
    exact DFunLike.congr_fun rep γ
  have vec := B.gen_move u _ _ (s.co_deck γ y) lands
  rw [← s.mon_eq B γ y] at vec
  have change : left b (τ * (main g)⁻¹) =
      (left b (PeriodCalibration.labels b (s.mon B γ)))⁻¹ * left b τ := by
    rw [action, act, map_mul, map_inv, map_mul, map_mul, map_inv]
    group
  rw [change, hit, vec, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, inv_inv,
    ← mul_assoc, mul_inv_cancel_right, ← mul_assoc, ← mul_assoc _ _ (left b τ)]
  apply congrArg (· * left b τ)
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, bypass, mul_inv_cancel_right]

variable {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {w : Wire b ℓ σ}
    {u : Letters w} {wet : w.Wet} {x : Circle} {τ : Equiv.Perm b.X}

/-- The row readings at actual auxiliary markings. There is no
requirement on which lifts of the tips supply the readings. -/
def Samples (u : Letters w) (wet : w.Wet) (x : Circle)
    {U : TopologicalSpace.Opens ℂ} {π : ℍ → U} (m : MarkedLine w.M π b)
    (τ : Equiv.Perm b.X) (pos : b.n ↪ Fin w.r.n) (note : b.n → ℍ → b.n → ℤ) : Prop :=
  ∀ i, ∃ z, m.β z = lift wet x 1 (pos i).succ ∧
    u.row (pos i).succ = (left b τ)⁻¹ * (flick b false i (note i z))⁻¹ * left b τ

variable {k : ℝ} {a : ThermalData k} {t' : Therm}
    {W : GridW a t'} {Q : Pairing b.n} {F : Filtration b.n} {D ε : ℝ} {L : ℕ}
    (v : u.Visits wet (pair x 1) τ W Q F D ε L)

/-- Each actual marking is the value at the centre of its horizontal
visit. For each function of the finite cover take the limit along
the same ultrafilter, using only mode count zero. -/
theorem Visits.center_at_one (j : Fin (v.trip.n + 1)) :
    v.m.β (v.trip.v j).center = lift wet x 1 (Fin.cast (congrArg Nat.succ v.length) j) := by
  apply RingHom.ext
  intro f
  have h := ((v.m.cont f).tendsto _).comp ((v.trip.v j).tends 0)
  apply tendsto_nhds_unique h
  apply tendsto_const_nhds.congr'
  filter_upwards [v.samples 0] with l hl
  exact RingHom.congr_fun (hl j) f

/-- Read the auxiliary insertions of one horizontal visit at angle one.
The identification with the named note is needed only at the centre. -/
theorem Visits.samples_at_one (pos : b.n ↪ Fin w.r.n) (note : b.n → ℍ → b.n → ℤ)
    (hits : ∀ i j, Fin.cast (congrArg Nat.succ v.length) j = (pos i).succ →
      v.trip.shear j = flick b false i (note i (v.trip.v j).center)) :
    v.m.base = foot wet x ∧ u.Samples wet x v.m τ pos note := by
  constructor
  · have h := v.m.fixed (v.trip.v 0).center
    rw [v.center_at_one, Fin.cast_zero] at h
    exact h.symm
  intro i
  let j := Fin.cast (congrArg Nat.succ v.length).symm (pos i).succ
  have hj : Fin.cast (congrArg Nat.succ v.length) j = (pos i).succ := Fin.ext rfl
  refine ⟨(v.trip.v j).center, ?_, ?_⟩
  · rw [v.center_at_one, hj]
  · simpa only [hj, hits i j hj] using v.rows j

/-- Identify the marking used by the visits with the integral marked
block. The projection and monodromy are compared together because the
domain of the latter is the deck group of the former. -/
theorem Visits.auxiliary (s : HyperbolicMarking P t) (B : MarkedBlock P b.n)
    (pos : b.n ↪ Fin w.r.n) (name : b.n → B.gen.Name)
    (joint : (⟨v.U, v.π, v.trip.ρ⟩ : Σ U : TopologicalSpace.Opens ℂ,
      Σ p : ℍ → U, SurfaceMetric.deck p →* GL b.n ℤ) = ⟨P.U t, s.p, s.mon B⟩)
    (hits : ∀ i j, Fin.cast (congrArg Nat.succ v.length) j = (pos i).succ →
      v.trip.shear j = flick b false i (B.gen.note (name i) (s.loft.mark (v.trip.v j).center))) :
    ∃ m : MarkedLine w.M s.p b, m.base = foot wet x ∧
      m.action.comp m.δ = (PeriodCalibration.labels b).comp (s.mon B) ∧
      (∀ g, u.main g = τ⁻¹ * m.action g * τ) ∧
      u.Samples wet x m τ pos (fun i z => B.gen.note (name i) (s.loft.mark z)) := by
  let note := fun i z => B.gen.note (name i) (s.loft.mark z)
  obtain ⟨base, aux⟩ := v.samples_at_one pos note hits
  let R := fun d : Σ U : TopologicalSpace.Opens ℂ, Σ p : ℍ → U, SurfaceMetric.deck p →* GL b.n ℤ =>
    ∃ m : MarkedLine w.M d.2.1 b, m.base = foot wet x ∧
      m.action.comp m.δ = (PeriodCalibration.labels b).comp d.2.2 ∧
      (∀ g, u.main g = τ⁻¹ * m.action g * τ) ∧ u.Samples wet x m τ pos note
  change R ⟨P.U t, s.p, s.mon B⟩
  rw [← joint]
  exact ⟨v.m, base, v.trip.rep, v.action, aux⟩

end

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters
