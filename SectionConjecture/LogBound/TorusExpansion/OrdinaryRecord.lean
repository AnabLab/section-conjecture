import SectionConjecture.LogBound.InverseChart.UniformGerm
import SectionConjecture.LogBound.LocalSplitting.ReceiverPullback
import SectionConjecture.LogBound.TorusExpansion.CorrectedRecords

/-!
# Recovering the ordinary point from the marked reading

Trperiod 982–1013. The parameters are the designated slots in the
ordinary group. The marked representative and the point recovered
by specialization have the same ground embedding after conjugation
and are compared within a single separation radius.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback

open OAI.NumberTheory.Transcendence

/-- On either ordinary argument, the specialized point has the same
coefficient embedding as the algebraic lift at the origin. -/
theorem argument_ground {k R A D E I : Type} [Field k] [CommRing R] [Algebra k R]
    [CommRing A] [Algebra k A] [CommRing D] [CommRing E] [Algebra D E]
    {m : D →+* A} (w : I → A) {p : A →ₐ[k] k} {χ : k →+* qbar}
    {a : Sol p.toRingHom (Cover m E)} {qb : Cover m E →+* qbar} (j : R →ₐ[k] A) :
    letI := coordinates (k := k) m E w
    ground (k := k) I (origin m p χ a) = ground I qb →
      ((qb.comp (algebraMap A (Cover m E))).comp j.toRingHom).comp (algebraMap k R) = χ := by
  let := coordinates (k := k) m E w
  intro h
  refine RingHom.ext fun c => ?_
  have hc := RingHom.congr_fun h c
  change χ (a (algebraMap A _ (MvPolynomial.aeval w (MvPolynomial.C c)))) =
    qb (algebraMap A _ (MvPolynomial.aeval w (MvPolynomial.C c))) at hc
  rw [MvPolynomial.aeval_C, Sol.commutes] at hc
  change qb (algebraMap A (Cover m E) (j (algebraMap k R c))) = χ c
  rw [j.commutes, ← hc]
  exact congrArg χ (p.commutes c)

end SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback

namespace SectionConjecture.LogBound.TorusExpansion.Interpolation

noncomputable section

open SAV OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TorusCharts Counterexample.Original.Charts TorusSamples InverseChart
open PeriodBounds PeriodBounds.ExactCosts MarkedDraws MarkedCentres MarkedAgreement
open Marking AffinePackets Fibres AffinePackets.Graph.Extensions
attribute [local instance] completedAlgebra Packet.ground Packet.tower

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original}
  {c : x.Coordinates} {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ}
  {l : o.Charts f.π.toProjector}
  {σ ρ τ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {B : Disk l.T ℂ_[p]} {ν : Parameters l.T.origin u}
  {E : IntermediateField f.π.F ℂ_[p]}

/-- The field already used for the tape contains all the required
origin values. No further enlargement of the marked field is needed. -/
theorem origin_included {K : IntermediateField ℚ k} {I : Finset (PadicAlgCl p)}
    {F : FixedField K I} {V : Values l.T τ} {A₀ : Patch T (PadicAlgCl p)}
    {hv : V.Fits B} {hw : Nested A₀ B} {n : ℕ} {A : OnTower F hv hw z ν n}
    (hc : A.Centered) (hF : TorusCharts.Contains E F.F) :
    ∀ i, algebraMap k ℂ_[p] (l.T.origin (u i)) ∈ E := by
  intro i
  rw [← hc i]
  exact hF _ (A.expansion.chart.center (.inl (.inl i))).property

variable [Finite σ] [Algebra.IsAlgebraic ℚ k]
  {s : l.Multiple} {r : Stages f C₁} {D : s.Ring c} {W : Set (D.S → ℂ_[p])}
  {t i q : ℕ} {Z : MarkedJets.Preparation T z}
  {H : D.ListOnOpen z Z.rate Z.field Z.exponent}

/-- Once the disk is inside the uniform radius, the comparison at
the selected slots gives the whole ordinary point over qbar. Use
the representative and the single automorphism of the marked record. -/
theorem ordinary_eq (ν : Parameters l.T.origin u)
    (hu : Algebra.adjoin k (Set.range u) = ⊤)
    (hs : ∀ i, u i ∈ B.s) (hr : B.r ≤ (ν.uniform_eq hu ℂ_[p]).choose)
    (hF : ∀ i, algebraMap k ℂ_[p] (l.T.origin (u i)) ∈ E)
    {P : Packet r E D B W t i q} {a : P.Label} (C : Centre P a H)
    (g : qbar ≃ₐ[ℚ] qbar) {μ : Fin (2 * f.π.a) → ℤ} (w : qbar →+* ℂ_[p])
    (he : w.comp (subq P.point.C.sample.s.L) ∈ P.readings.event a μ)
    (j : P.point.C.sample.R.reps)
    (hj : (w.comp C.ext.toQ) ∘ MarkedJets.entries C.g (r.level i) = localEntries P u z j) :
    let χ := g.symm.toRingEquiv.toRingHom.comp C.ext.toQ
    let ω := w.comp g.toRingEquiv.toRingHom
    ∀ v : l.T.R →+* qbar, v.comp (algebraMap k l.T.R) = χ →
      (∀ d, ‖ω (v (u d)) - ω (χ (l.T.origin (u d)))‖ ≤ (ν.uniform_eq hu ℂ_[p]).choose) →
      (∀ d, v (u (ν.index d)) = χ (C.g.q (r.level i) (u (ν.index d)))) →
      v = χ.comp (C.g.q (r.level i)).toRingHom := by
  intro χ ω v hv hnear hslots
  let v₀ := χ.comp (C.g.q (r.level i)).toRingHom
  have hω : ω.comp χ = w.comp C.ext.toQ :=
    RingHom.ext fun x => congrArg w (g.apply_symm_apply (C.ext.toQ x))
  have hv₀ : v₀.comp (algebraMap k l.T.R) = χ :=
    RingHom.ext fun x => congrArg χ ((C.g.q (r.level i)).commutes x)
  have eq : ω.comp v = ω.comp v₀ := by
    refine (ν.uniform_eq hu ℂ_[p]).choose_spec.2 (ω.comp χ) _ _
      (by rw [RingHom.comp_assoc, hv]) (by rw [RingHom.comp_assoc, hv₀]) hnear
      (fun d => ?_) (fun d => congrArg ω (hslots d))
    have h₁ : (w.comp C.ext.toQ) (C.g.q (r.level i) (u d)) =
        (P.point.middle j).val (u d) := congrFun hj (.inl d)
    have h₂ : (w.comp C.ext.toQ) (l.T.origin (u d)) =
        algebraMap k ℂ_[p] (l.T.origin (u d)) :=
      C.on_ground (P := P) (a := a) (ν := μ) w he _
        ((show E ≤ Stages.fixedField f E from le_sup_left) (hF d))
    exact (congrArg₂ (fun a b : ℂ_[p] => ‖a - b‖)
      ((RingHom.congr_fun hω _).trans h₁) ((RingHom.congr_fun hω _).trans h₂)).trans_le
        (((P.point.middle j).property _ (hs d)).trans hr)
  exact RingHom.ext fun x => ω.injective (RingHom.congr_fun eq x)

end

end SectionConjecture.LogBound.TorusExpansion.Interpolation
