import SectionConjecture.LogBound.TateSeeds.ScalarPool
import SectionConjecture.LogBound.TraceCharts.ArcPrice
import SectionConjecture.LogBound.SeedEstimates.IssuedWire
import OAI.AlgebraicGeometry.ZilberPink.Transport.Gate.FrequencyRates
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

/-!
# One charged scalar pool for an entire diagram

Trchoice 89–104 and Proof-SeedSquare §4. A single price for a
surjective vertex list already pays for all sheets of all fitted
routes. Reuse that price on the cusp slot. The lift of the origin
ranges over a fixed finite set, so only the two logarithms of the
frame order in the route cost vary with the level.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith
open TorusCharts SAV AV Vertical MarkedCharts MovingGates Transport Adapter SeedEstimates
open Real (log)
open scoped Classical

namespace MovingGates.Ink

variable {A : Type} (w : Ink A) (e : ℕ+) (jets : ℕ)

/-- Both scalar slopes use the price of the full vertex list. -/
def cuspPool : Pool :=
  ⟨e, ⟨w.s, w.s, fun _ => le_rfl, w.lamp⟩, 10 * (jets + 1)⟩

theorem cuspPool_charged {B H : ℝ} {d N : ℕ} (hb : Emb.Budget w.s.val B)
    (hH : 1 ≤ H) (hB : B ≤ N * H) (hn : 2 * (2 ^ d * (10 * (jets + 1))) ≤ N) :
    (w.cuspPool e jets).Charged d H N :=
  ⟨hn, hH, hb.cost.trans hB⟩

theorem cuspPool_aired {τ : qbar →+* ℂ} {D : ℝ} {S : Bool → ℝ}
    (h : w.s (Emb.ofCompleted none τ) ≤ D) (hd : ∀ j, D < S j) :
    (w.cuspPool e jets).Aired τ S :=
  fun j => h.trans_lt (hd j)

end MovingGates.Ink

namespace TraceCharts.OverSpread

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {S : Bottom} {W : Coords S} {C : D.OnCover s z σ}
  (X : OverSpread S W C) {M : MarkedChart S} {d : ℕ} (u : Fin (d + 1) → J)

/-- A scalar wire before issuing its tensor band. -/
def scalarRoute (h : (X.route u (fun _ => Equiv.refl Unit)).Fit M)
    (g : J → M.G) (jets : ℕ) : CuspRoute Unit where
  S := S
  U := W
  M := M
  ρ _ := Equiv.refl Unit
  r := X.route u (fun _ => Equiv.refl Unit)
  fit := h
  γ := X.selected g u _ h
  C := jets

/-- Install any finite list of the scalar wires in the same pool.
Only the offsets must be chosen after specifying this list. -/
theorem install_scalar {w : Ink W.Var}
    (hl : ∀ {l : ℕ} {Y : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Y)
      (γ : (X.route j shear).Markings M W), Lit w (X.route j shear) γ)
    {Z : Type} [Finite Z] {l : Z → ℕ} (j : ∀ z, Fin (l z + 1) → J)
    (h : ∀ z, (X.route (j z) (fun _ => Equiv.refl Unit)).Fit M)
    (g : Z → J → M.G) (c : Z → ℕ) :
    let v := fun z => X.scalarRoute (j z) (h z) (g z) (c z)
    ∃ o : Extras, ∀ jets, (∀ z, c z ≤ jets) →
      ∀ E : Extras, o ≤ E → ∀ m : ℕ, (∀ z, 1 + l z + 1 + 8 ≤ m) →
      ∀ (L : Z → TensorBand) (ρ : ∀ z a i, M.G →* Equiv.Perm ((L z).area a i))
        (s : ∀ z a i, Fin (l z + 1) → Equiv.Perm ((L z).area a i)),
      ∃ r : ∀ z, CuspPath.Family (w.cuspPool M.e jets) E m (L z),
        (∀ z a i, (r z a i).toCuspRoute = (v z).labels (ρ z a i) (s z a i)) ∧
        ∀ τ S, (w.cuspPool M.e jets).Aired τ S →
          ∀ z, MarkedPath.Converges (CuspPath.paths (r z)) τ S := by
  intro v
  obtain ⟨o, ho⟩ := install_cusps v (fun _ => ArchSlice.issuedLaws M) (w := fun _ => w)
    (fun z => hl (j z) (fun _ => Equiv.refl Unit) (v z).γ)
  refine ⟨o, fun jets hc => ho (w.cuspPool M.e jets) (fun _ => rfl) ?_ (fun _ _ => le_rfl)⟩
  exact fun z => Nat.mul_le_mul_left 10 (Nat.add_le_add_right (hc z) 1)

variable [CharZero k]

/-- At a lift of the algebraic origin, the fixed part of the route
cost is uniform in the ground-field embedding, lift and frame torsor. -/
theorem routeCost_level (hc : S.c ∈ S.C.holes) (F : Finset S.A) :
    let r := X.route u (fun _ => Equiv.refl Unit)
    ∃ b : ℝ, 0 ≤ b ∧
    ∀ (χ : k →+* qbar) (x : Sol C.P.zeroPoint (C.P.Cover B.ring))
      {A : Type} [Group A] [Fintype A] (T : Torsor S.C.B A) (hT : Reduces 2 T S.F₀),
      routeCost r F (X.levelAt χ x hc T hT) ≤ b + 2 * log (Nat.card A) := by
  intro r
  let Z := Sol C.P.zeroPoint (C.P.Cover B.ring)
  have : Module.Free (Localization.Away B.chart.h) B.ring := B.M.free
  have := Sol.finite (A := B.ring) B.chart.centre.toRingHom
  have : Finite Z := Finite.of_equiv _ (C.P.fibreEquiv B.ring).symm
  let f (x : Z) := 1 + ∑ y ∈ F, height (x.toRingHom (X.base y)) +
    ∑ i, ∑ a ∈ S.C.holes, height (x.toRingHom (X.base (r.centre i - a))) +
    1 + CompositeHeights.arcCost r.arc
  obtain ⟨b, hb⟩ := (Set.finite_range f).bddAbove
  refine ⟨max b 0, le_max_right _ _, ?_⟩
  intro χ x A _ _ T hT
  have h : f x ≤ max b 0 := (hb (Set.mem_range_self x)).trans (le_max_left _ _)
  change 1 + ∑ y ∈ F, height (χ (x.toRingHom (X.base y))) +
    ∑ i, ∑ a ∈ S.C.holes, height (χ (x.toRingHom (X.base (r.centre i - a)))) +
    log (Nat.card A) + (1 + log (Nat.card A)) + CompositeHeights.arcCost r.arc ≤ _
  simp only [height_map]
  unfold f at h
  linarith

/-- Given the budget for the full traversal, choose the charge before
the level, the jet multipliers and the actual path depths. The same
estimate also applies to a traversal supplied by a finer local price. -/
theorem charge_level (hc : S.c ∈ S.C.holes) (F : Finset S.A)
    {κ : ℝ} (hκ : 1 ≤ κ) (a : ℝ) (jets depth : ℕ) :
    let r := X.route u (fun _ => Equiv.refl Unit)
    ∃ R : ℕ,
    ∀ (χ : k →+* qbar) (x : Sol C.P.zeroPoint (C.P.Cover B.ring))
      {A : Type} [Group A] [Fintype A] (T : Torsor S.C.B A) (hT : Reduces 2 T S.F₀),
      let M := X.levelAt χ x hc T hT
      ∀ w : Ink W.Var, Emb.Budget w.s.val (κ * routeCost r F M) →
      ∀ H : ℝ, 1 ≤ H → log (Nat.card A) ≤ a * H →
      ∀ j ≤ jets, ∀ m ≤ depth, (w.cuspPool M.e j).Charged m H R := by
  intro r
  obtain ⟨b, hb, hcost⟩ := X.routeCost_level u hc F
  obtain ⟨R, hR⟩ := exists_nat_ge (κ * (b + 2 * a))
  let R' := max R (2 * (2 ^ depth * (10 * (jets + 1))))
  refine ⟨R', ?_⟩
  intro χ x A _ _ T hT M w hw H hH ha j hj m hm
  refine w.cuspPool_charged M.e j hw hH ?_ ?_
  · have hR' : (R : ℝ) ≤ R' := by exact_mod_cast (le_max_left R _ : R ≤ R')
    calc
      _ ≤ κ * (b * H + 2 * (a * H)) := by
        refine mul_le_mul_of_nonneg_left ((hcost χ x T hT).trans ?_) (zero_le_one.trans hκ)
        exact add_le_add (le_mul_of_one_le_right hb hH) (mul_le_mul_of_nonneg_left ha (by norm_num))
      _ = κ * (b + 2 * a) * H := by ring
      _ ≤ R' * H := mul_le_mul_of_nonneg_right (hR.trans hR') (zero_le_one.trans hH)
  · refine le_trans ?_ (le_max_right R _)
    gcongr

/-- At each level there is a single chargeable price for every
marking. Both constants are fixed before choosing the embedding,
lift, frame group or number of scalar wires. -/
theorem charged_scalar_level (hu : Function.Surjective u) (hc : S.c ∈ S.C.holes)
    (a : ℝ) (jets depth : ℕ) :
    ∃ (R : ℕ) (D : ℝ), 0 ≤ D ∧
    ∀ (χ : k →+* qbar) (x : Sol C.P.zeroPoint (C.P.Cover B.ring))
      {A : Type} [Group A] [Fintype A] (T : Torsor S.C.B A) (hT : Reduces 2 T S.F₀),
      let M := X.levelAt χ x hc T hT
      ∃ w : Ink W.Var,
        (∀ {l : ℕ} {Y : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Y)
          (γ : (X.route j shear).Markings M W), Lit w (X.route j shear) γ) ∧
        (∀ τ : qbar →+* ℂ, w.s (Emb.ofCompleted none τ) ≤ D) ∧
        ∀ H : ℝ, 1 ≤ H → log (Nat.card A) ≤ a * H →
        ∀ j ≤ jets, ∀ m ≤ depth, (w.cuspPool M.e j).Charged m H R := by
  by_cases h : Nonempty (k →+* qbar)
  case neg => exact ⟨0, 0, le_rfl, fun χ => (h ⟨χ⟩).elim⟩
  obtain ⟨φ⟩ := h
  have := Algebra.IsAlgebraic.of_injective φ.toRatAlgHom φ.injective
  obtain ⟨κ, F, D, hκ, hD, price⟩ := X.lit_arc_all u hu hc
  obtain ⟨R, charge⟩ := X.charge_level u hc F hκ a jets depth
  refine ⟨R, D, hD, ?_⟩
  intro χ x A _ _ T hT M
  obtain ⟨w, hw, hl, hlocal, -⟩ := price χ x T hT
  exact ⟨w, hl, hlocal, charge χ x T hT w hw⟩

end TraceCharts.OverSpread

/-- For the dyadic frame torsor, the band length bound gives the
hypothesis on the frame order in `charged_scalar_level`. -/
theorem dyadic_frame_log (I : Type) [Fintype I] [DecidableEq I]
    {b : ℕ} {a H : ℝ} (hb : (b : ℝ) * log 2 ≤ a * H) :
    log (Nat.card (Matrix.GeneralLinearGroup I (ZMod (2 ^ b)))) ≤
      ((Nat.card I : ℝ) ^ 2 * a) * H := by
  have hc : Nat.card (Matrix.GeneralLinearGroup I (ZMod (2 ^ b))) ≤
      Nat.card (Matrix I I (ZMod (2 ^ b))) :=
    Nat.card_le_card_of_injective Units.val Units.val_injective
  have hp := Nat.card_pos (α := Matrix.GeneralLinearGroup I (ZMod (2 ^ b)))
  refine (Real.log_le_log (by exact_mod_cast hp) (Nat.cast_le.mpr hc)).trans ?_
  change log (Nat.card (I → I → ZMod (2 ^ b))) ≤ _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := ZMod _), ZMod.card,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow,
    Real.log_pow, sq, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)

end SectionConjecture.LogBound
