import SectionConjecture.LogBound.JointPlan.Centres.Retention
import SectionConjecture.LogBound.OrdinaryLevels.Present
import SectionConjecture.LogBound.Division.Realize

/-!
# The smooth chart on the selected ordinary tuple

Lemma 12.2 and trrank 7–38, 207–227. Keep the smooth target of
the division together with the list of cleared generators. The
denominator used on the ordinary row is a unit after embedding in
the complex numbers, so the division pullback supplies the change
of coordinates for these very generators at every jet order.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open SAV MvPolynomial AV Vertical Equations Equations.Jet
open Division Clearing

namespace Equations.Jet.Ambient

variable {σ ι τ : Type} {h i : ℕ} {E : Relations.System ℂ ι h}
    {c : σ → ℂ} {a : ι → ℂ} {g g' : τ → MvPolynomial σ ℂ}

/-- Clearing does not change the ideal in the ambient jet algebra.
The argument works for a different nonzero scalar on each row. -/
theorem ideal_of_clear (i : ℕ) (c : σ → ℂ)
    (hc : ∀ j, ∃ b : ℂ, b ≠ 0 ∧ g' j = C b * g j) :
    Ideal.span (Set.range (taylor i c ∘ g')) = Ideal.span (Set.range (taylor i c ∘ g)) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    obtain ⟨b, _, hb⟩ := hc j
    rw [Function.comp_apply, hb, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  apply Ideal.span_le.mpr
  rintro _ ⟨j, rfl⟩
  obtain ⟨b, h, hb⟩ := hc j
  have eq : g j = C b⁻¹ * g' j := by
    rw [hb, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h, map_one, one_mul]
  rw [Function.comp_apply, eq, map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- The local inverse and its derivative are unchanged by clearing. -/
def clearChange (F : Change i c g E a)
    (hc : ∀ j, ∃ b : ℂ, b ≠ 0 ∧ g' j = C b * g j) : Change i c g' E a where
  value := F.value
  at_centre := F.at_centre
  vanish j := by rw [ideal_of_clear i c hc]; exact F.vanish j
  recover j := by rw [ideal_of_clear i c hc]; exact F.recover j

end Equations.Jet.Ambient

namespace Division.Tower

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G}
    {σ ρ : Type} {n h : ℕ} {V : Family G n} {s : V.Normalized O}
    {u : σ → O.R} (T : Tower s u)
    {E : Relations.System k (Slots σ ρ n) h} (H : Forms E.poly)
    {X Y : Tuple O ρ n k} {r : ℕ}

/-- Change of variables on the actual divided point, with the target
at the original point. The only denominator test is at the source. -/
theorem complex_change (hm : Maps s (2 ^ r) X Y) (hb : T.Allowed r X.q)
    (hy : E.At (Y.entries u)) (v : k →+* ℂ) (i : ℕ) :
    Nonempty (Ambient.Change (i + 1) (v ∘ X.entries u)
      (MvPolynomial.map v ∘ (T.level r).equations H T.chart (2 ^ r))
      (E.baseChange v) (v ∘ Y.entries u)) := by
  let := v.toAlgebra
  let f : k →ₐ[k] ℂ := { v with commutes' := fun _ => rfl }
  have ht : IsUnit (aeval ((X.map f).entries u) ((T.level r).bottom ρ)) := by
    rw [Formula.bottom_eval]
    exact (T.unit_iff r (f.comp X.q)).mpr ((T.extension f r _).mpr hb)
  have he := map_minor hy f
  obtain ⟨graph⟩ := Formula.graph H T.chart (T.works r) (hm.map f) ht he i
  have hchange := graph.change T.chart.generators (by positivity)
  rw [Tuple.map_entries, Tuple.map_entries] at hchange
  exact hchange

variable [CharZero k]

/-- The cleared generators keep the same smooth model for every order
and embedding. The bound on the denominator may depend on the cutoff. -/
theorem cleared_change {A : Set k} (d : Complexity.Ground A) (m : ℕ)
    (q : O.R →ₐ[k] k) (hd : ((2 ^ r : ℕ) : k) ≠ 0)
    (hm : 2 ^ r • O.toChart.point q = O.toChart.point Y.q)
    (hb : T.Allowed r q) (hy : E.At (Y.entries u)) (v : k →+* ℂ) (i : ℕ) :
    Nonempty (Ambient.Change (i + 1) (v ∘ (Y.divide s (2 ^ r) q).entries u)
      (MvPolynomial.map v ∘ (d.clear m ∘ (T.level r).equations H T.chart (2 ^ r)))
      (E.baseChange v) (v ∘ Y.entries u)) := by
  obtain ⟨F⟩ := T.complex_change H (Y.maps_divide s _ hd hm) hb hy v i
  refine ⟨Ambient.clearChange F ?_⟩
  intro j
  refine ⟨v ((d.den : k) ^ m), (map_ne_zero v).mpr (d.nonzero _), ?_⟩
  simp only [Function.comp_apply, Complexity.Ground.clear, map_mul, MvPolynomial.map_C]

end Division.Tower

namespace Counterexample.Original.Charts.Multiple.Ring

open OAI.NumberTheory.Transcendence.Arith
open Projection.Geometry Coordinates Complexity JetHeight

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {c : x.Coordinates}
  {P : Projector G p} {l : o.Charts P} {s : l.Multiple}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {a : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}

attribute [local instance] completedAlgebra

/-- Keep the actual nonvanishing minor on the undivided point
in addition to the height and rank bounds on the divided tuple. -/
def ListOnOpen.Smooth {D : s.Ring c} (H : D.ListOnOpen z a K e) : Prop :=
  ∀ {M : Type} [Field M] [Algebra k M] (g : D.S →ₐ[k] M),
    D.restrict g H.avoid ≠ 0 → H.system.At ((D.evaluate g z).entries u)

/-- Choose the principal open with the smoothness certificate.
As in `on_model`, the field and exponent precede all multiples. -/
theorem smooth_model [Algebra.IsAlgebraic ℚ k] [Fintype σ] [Fintype ρ]
    (T : Tower l.sectionAtZero u) (z : ρ → l.T.R) :
    ∃ (a : Rate T.forms) (K : IntermediateField ℚ k) (e : ℕ),
      FiniteDimensional ℚ K ∧ a.exponent ≤ e ∧
      ∀ (c : x.Coordinates) (s : l.Multiple) (D : s.Ring c),
        ∃ H : D.ListOnOpen z a K e, H.Smooth := by
  obtain ⟨a⟩ := Rate.exists_for T.forms
  obtain ⟨K, hK, field⟩ := fixed_field ρ a
  obtain ⟨e, costs⟩ := RelativeHeight.bounds ρ a
  refine ⟨a, K, max a.exponent e, hK, le_max_left _ _, ?_⟩
  intro c s D
  obtain ⟨E, hE⟩ := rational (D.S.val ∘ D.tuple u z) (D.tuple_admissible u z) s.J.small
  obtain ⟨H, L, hL⟩ := field E
  obtain ⟨d, A, hd, hA, spec⟩ := Specialization.simultaneous D.fg D.input D.field hE
  have smooth {M : Type} [Field M] [Algebra k M] (g : D.S →ₐ[k] M)
      (hg : D.restrict g d ≠ 0) : (E.baseChange (algebraMap ℚ k)).At ((D.evaluate g z).entries u) := by
    obtain ⟨g', _, hu, ht, _⟩ := spec (D.restrict g) hg
    obtain rfl := hu g (fun _ => rfl)
    rwa [D.entries]
  refine ⟨⟨d, hd, _, H, L, hL, L.valid (T.valid H ?_), ?_, ?_, ?_⟩, @smooth⟩
  · rwa [← D.actual z, D.entries]
  · intro M _ _ f hf
    obtain ⟨g, hg, hu, _⟩ := spec f hf
    exact ⟨g, AlgHom.ext hg, fun g' he => hu g' (DFunLike.congr_fun he)⟩
  · exact fun g hg => L.valid (T.valid H (smooth g hg))
  intro R
  obtain ⟨B, hB, h⟩ := costs L R
  refine ⟨B * A, one_le_mul_of_one_le_of_one_le hB hA, ?_⟩
  intro M _ _ _ _ g hg r i X hx hy
  obtain ⟨g', _, hu, _, ht⟩ := spec (D.restrict g) hg
  obtain rfl := hu g (fun _ => rfl)
  have hy' := h r i X (D.evaluate g z) hx hy
  rw [D.entries] at hy'
  refine hy'.trans ?_
  rw [mul_right_comm B A, mul_assoc (B * _)]
  have hc : 0 ≤ B := zero_le_one.trans hB
  have hz := affineHeight_nonneg (g ∘ D.tuple u z)
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (le_max_right _ _)) hc)
    ht (by positivity) (by positivity)

end Counterexample.Original.Charts.Multiple.Ring

namespace JointPlan.Centres

open SAV Filter Topology OAI.NumberTheory.Transcendence
  OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations Equations.Jet
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry MarkedDraws MarkedCentres MarkedAgreement
open OAI.NumberTheory.Transcendence.Groups

attribute [local instance] Counterexample.Coordinates.completedAlgebra Packet.ground Packet.tower
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i q : ℕ}
  {P : Packet r E D B W t i q} {a : P.Label}
  {S : MarkedWires.Shape} {h R : ℕ}

open PeriodBounds PeriodBounds.ExactCosts Arith

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- Smooth change of equations at every marked ordinary representative. -/
theorem marked_change (smooth : H.Smooth) (C : Centre P a H)
    (w : qbar →+* ℂ) (j : Fin R) :
    Nonempty (Ambient.Change (j.val + 1)
      ((w.comp C.ext.toQ) ∘ MarkedJets.entries C.g (r.level i))
      (MvPolynomial.map (w.comp C.ext.toQ) ∘ markedGenerators H (r.level i) R)
      (H.system.baseChange (w.comp C.ext.toQ))
      ((w.comp C.ext.toQ) ∘ (D.evaluate C.v.g z).entries u)) := by
  exact T.cleared_change (r := r.level i) (Y := D.evaluate C.v.g z) (E := H.system)
    H.forms H.list.ground (H.list.order (r.level i) R) (C.g.q (r.level i))
    (Nat.cast_ne_zero.mpr (by positivity)) (C.g.divides (r.level i)) (C.g.allowed (r.level i) (r.level i))
    (smooth C.v.g C.v.avoid) (w.comp C.ext.toQ) j.val

/-- Positions in the four column registers of Lemma 17.1. Only the
ordinary centre, the displacement and the markings vary at a lift. -/
structure LiftLabels (S : MarkedWires.Shape) (ι κ : Type) (h R : ℕ) where
  torusAndLie : (Fin h ⊕ Fin h) ↪ ι
  equationColumns : S.equations.α ≃ Equations.Jet.Labels ι κ R
  inputColumns : S.inputs.α ≃ ScalarInputs ι R
  outputVariables : FI
  outputCoordinates : (ι ⊕ Unit) ↪ outputVariables.α
  outputColumns : S.output.α ≃ {m : outputVariables.α →₀ ℕ // m.degree < 2 * R - 1}

variable [Finite σ] [Finite ρ] (smooth : H.Smooth) (C : Centre P a H)
    (w : qbar →+* ℂ) (hR : 0 < R)
    (cols : LiftLabels S (Slots σ ρ f.π.a) (Fin T.chart.count ⊕ ↥(H.system.freeᶜ))
      (2 * f.π.a) R)
    (δ : Slots σ ρ f.π.a → PowerSeries ℂ)
    (δ₀ : ∀ j, PowerSeries.constantCoeff (δ j) = 0)

/-- Build the chart at the selected embedding. All orders use the
same undivided target and the same nonvanishing minor. -/
def markedChart : LiftChart S (2 * f.π.a) R (Place.ofEmbedding (w.comp C.ext.toQ)) := by
  classical
  letI := Fintype.ofFinite (Slots σ ρ f.π.a)
  exact LiftChart.ofMarkedCentre C w hR cols.torusAndLie cols.equationColumns
    cols.inputColumns δ δ₀ (FI.of (Slots σ ρ f.π.a)) (H.system.baseChange (w.comp C.ext.toQ))
    ((w.comp C.ext.toQ) ∘ (D.evaluate C.v.g z).entries u)
    (H.system.transfer (smooth C.v.g C.v.avoid) _ (w.comp C.ext.toQ).injective)
    (fun j => Classical.choice (marked_change smooth C w j))

variable {ev : Even (2 * f.π.a)} (mks : Bool → PeriodMarking ev)

/-- Each pair of period markings gives the two coefficient systems on
one chart. The output coordinates do not depend on a Hodge reference. -/
def markedGeometry : LiftGeometry S ev R (Place.ofEmbedding (w.comp C.ext.toQ)) where
  chart := markedChart smooth C w hR cols δ δ₀
  marking := mks
  outputVariables := cols.outputVariables
  outputCoordinates := cols.outputCoordinates
  outputColumns := cols.outputColumns

omit [IsAlgClosed k] in
/-- A passing ordinary row works for the chart of every choice of
period markings and displacement at this label and embedding. -/
theorem ordinary_markedGeometry (hp : OrdinarySamples.Passed C R w) :
    (markedGeometry smooth C w hR cols δ δ₀ mks).chart.ReadOrdinary
      r.window.toBand (r.round.k i) :=
  ordinaryAt_markedGenerators C w hp

/-- All embeddings give the same equation rank, by the algebraic
pivot of the original list (Lemma 12.2). -/
theorem rank_span_embeddings {k σ τ : Type} [Field k] [Finite σ] [Finite τ]
    (x : σ → k) (g : τ → MvPolynomial σ k) (n R : ℕ) (v w : k →+* ℂ) :
    Module.finrank ℂ (Ambient.span n R (v ∘ x) (MvPolynomial.map v ∘ g)) =
      Module.finrank ℂ (Ambient.span n R (w ∘ x) (MvPolynomial.map w ∘ g)) := by
  have := Equations.Jet.labels_finite (σ := σ) (τ := τ) R
  have he (e : k →+* ℂ) :
      images n e x (Equations.Jet.equations R g) =
        Ambient.span n R (e ∘ x) (MvPolynomial.map e ∘ g) := by
    unfold images Ambient.span
    congr 2
    funext j
    rw [Equations.Jet.equations, map_mul, map_monomial, map_one]
    rfl
  obtain ⟨_, h⟩ := JetHeight.pivot n x (Equations.Jet.equations R g)
  rw [← he, ← he, ← h, ← h]

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- In particular, the rank of the cleared equations at a marked centre
does not depend on the complex embedding of its finite extension. -/
theorem marked_equation_rank (w' : qbar →+* ℂ) (j : Fin R) :
    Module.finrank ℂ (Ambient.span (j.val + 1) R
      ((w.comp C.ext.toQ) ∘ MarkedJets.entries C.g (r.level i))
      (MvPolynomial.map (w.comp C.ext.toQ) ∘ markedGenerators H (r.level i) R)) =
    Module.finrank ℂ (Ambient.span (j.val + 1) R
      ((w'.comp C.ext.toQ) ∘ MarkedJets.entries C.g (r.level i))
      (MvPolynomial.map (w'.comp C.ext.toQ) ∘ markedGenerators H (r.level i) R)) :=
  rank_span_embeddings (MarkedJets.entries C.g (r.level i))
    (markedGenerators H (r.level i) R) (j.val + 1) R (w.comp C.ext.toQ) (w'.comp C.ext.toQ)

end JointPlan.Centres
end
end SectionConjecture.LogBound
