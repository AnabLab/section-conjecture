import SectionConjecture.LogBound.TorusExpansion.CorrectedTape
import SectionConjecture.LogBound.MarkedAgreement.Receiver
import SectionConjecture.LogBound.MarkedCentres.Conjugate

/-!
# Root corrections for the actual marked records

Trperiod 982–1013. One conjugation of the fixed tape works for
an entire packet. Recover the designated entries from the original
reading with the same representative at every slot.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion.Interpolation

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry TorusCharts Counterexample.Original.Charts TorusSamples InverseChart
open PeriodBounds LocalSplitting.Receiver
open Real (exp log)
open scoped Classical
attribute [local instance] Counterexample.Coordinates.completedAlgebra FixedField.number

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original}
  {σ ρ τ : Type} [Finite σ] [Finite ρ] [Finite τ]
  {I : Finset (PadicAlgCl p)} {K₀ : IntermediateField ℚ k} {R : ℕ}

open PeriodBounds.ExactCosts MarkedDraws MarkedCentres MarkedTransfer MarkedAgreement
open Marking AffinePackets Fibres AffinePackets.Graph.Extensions
attribute [local instance] Packet.ground Packet.tower

/-- A completed reading of the algebraic numbers comes from a place
over the given prime. -/
theorem lift_reading (ξ₀ : qbar →+* PadicAlgCl p) (w : qbar →+* ℂ_[p]) :
    ∃ ξ : qbar →+* PadicAlgCl p, (localPlace ξ).cHom = w := by
  let s : qbar →+* ℂ_[p] := (localPlace ξ₀).cHom
  let : Algebra qbar ℂ_[p] := s.toAlgebra
  let := IsScalarTower.of_algebraMap_eq fun a => (s.toRatAlgHom.commutes a).symm
  let g := Normal.algHomEquivAut ℚ ℂ_[p] qbar w.toRatAlgHom
  refine ⟨ξ₀.comp g.toRingEquiv.toRingHom, ?_⟩
  ext x
  exact w.toRatAlgHom.restrictNormal_commutes qbar x

variable {c : x.Coordinates} {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ}
variable {l : o.Charts f.π.toProjector}
  {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {V : TorusCharts.Values l.T τ} {A₀ : Patch T (PadicAlgCl p)} {B₀ : Disk l.T ℂ_[p]}
  {hv : V.Fits B₀} {hw : Nested A₀ B₀}
  {ν : Parameters l.T.origin u} {m₀ : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ f.π.a) τ) K₀ I R}
  {A : OnTower Q.ground hv hw z ν m₀}
  {s : l.Multiple} {d : LocalData A₀ z I s} {c₀ : ℕ}
  {r : Stages f C₁} {E : IntermediateField f.π.F ℂ_[p]} {D : s.Ring c}
  {W : Set (D.S → ℂ_[p])} {t i q : ℕ}
  {Z : MarkedJets.Preparation T z} {H : D.ListOnOpen z Z.rate Z.field Z.exponent}

omit [Finite σ] [Finite ρ] in
/-- Align the ground embedding once for the whole packet. -/
theorem common_copy (F : FixedField K₀ I) (hF : TorusCharts.Contains E F.F)
    {P : Packet r E D B₀ W t i q} (C : ∀ a : P.Label, Centre P a H) :
    ∃ g : qbar ≃ₐ[ℚ] qbar, ∀ a x, g (F.φ x) = (C a).ext.toQ x.val := by
  by_cases ha : Nonempty P.Label
  · obtain ⟨a₀⟩ := ha
    obtain ⟨τ, hτ⟩ := Emb.exists_comp_eq F.φ ((C a₀).ext.toQ.comp F.F.val.toRingHom)
    let g := Normal.algHomEquivAut ℚ qbar qbar τ.toRatAlgHom
    refine ⟨g, fun a x => ?_⟩
    have h : g (F.φ x) = τ (F.φ x) := τ.toRatAlgHom.restrictNormal_commutes qbar _
    exact h.trans ((DFunLike.congr_fun hτ x).trans (common_image C a₀ a x hF))
  · exact ⟨AlgEquiv.refl, fun a => (ha ⟨a⟩).elim⟩

omit [Finite σ] [Finite ρ] in
/-- Recover both the ground inclusion and the ordinary values at
precisely the representative used in the record. -/
theorem copy_reading (F : FixedField K₀ I) (hF : TorusCharts.Contains E F.F)
    {P : Packet r E D B₀ W t i q} {a : P.Label} (C : Centre P a H)
    (X : Plan s c Z) (hi : X.Included E) (hg : W ⊆ X.guard D)
    (g : qbar ≃ₐ[ℚ] qbar) (hc : ∀ x, g (F.φ x) = C.ext.toQ x.val)
    {μ : Fin (2 * f.π.a) → ℤ} (w : qbar →+* ℂ_[p])
    (he : w.comp (subq P.point.C.sample.s.L) ∈ P.readings.event a μ) :
    ∃ j, Actual P a μ w j ∧
      (w.comp C.ext.toQ) ∘ MarkedJets.entries C.g (r.level i) = localEntries P u z j ∧
      (w.comp g.toRingEquiv.toRingHom).comp F.φ =
        (algebraMap k ℂ_[p]).comp F.F.val.toRingHom ∧
      ∀ b, (w.comp g.toRingEquiv.toRingHom)
          (g.symm (C.ext.toQ (C.g.q (r.level i) (u b)))) = (P.point.middle j).val (u b) := by
  refine (X.record (P := P) (a := a) (ν := μ) (H := H) C w hi hg he).elim
    fun j hj => ⟨j, hj.1, hj.2, ?_, fun b => ?_⟩
  · refine RingHom.ext fun x => ?_
    exact (congrArg w (hc x)).trans (C.on_ground (P := P) (a := a) (ν := μ) w he x.val
      ((show E ≤ Stages.fixedField f E from le_sup_left) (hF _ x.property)))
  · have hh : w (C.ext.toQ (C.g.q (r.level i) (u b))) =
        (P.point.middle j).val (u b) := congrFun hj.2 (.inl b)
    exact (congrArg w (g.apply_symm_apply (C.ext.toQ (C.g.q (r.level i) (u b))))).trans hh

/-- One transport of all the marked labels and all their receiver
events to the fixed tape coordinates. -/
def CorrectsRecords (Y : Interpolation A c₀ d) (R₀ δ : ℝ)
    {P : Packet r E D B₀ W t i q} (C : ∀ a : P.Label, Centre P a H) : Prop :=
  ∃ g : qbar ≃ₐ[ℚ] qbar, (∀ a x, g (Q.ground.φ x) = (C a).ext.toQ x.val) ∧
  ∀ a (μ : Fin (2 * f.π.a) → ℤ) (w : qbar →+* ℂ_[p]),
    w.comp (subq P.point.C.sample.s.L) ∈ P.readings.event a μ →
    ∃ (ξ : qbar →+* PadicAlgCl p) (j : P.point.C.sample.R.reps),
      (localPlace ξ).cHom = w.comp g.toRingEquiv.toRingHom ∧ Actual P a μ w j ∧
      (w.comp (C a).ext.toQ) ∘ MarkedJets.entries (C a).g (r.level i) =
        localEntries P u z j ∧
      Y.Corrects (r.level i) R₀ (r.round.k i) δ (w.comp g.toRingEquiv.toRingHom)
        (fun b => g.symm ((C a).ext.toQ ((C a).g.q (r.level i) (u (ν.index b)))))

/-- Use the same ordinary record for the identities and corrections.
The ordinary points are in the original tape coordinates via the
inverse of the common conjugation. -/
theorem records (Y : Interpolation A c₀ d) (r : Stages f C₁)
    {R₀ ε δ : ℝ} (hγ : ε < r.window.γ / 8) (hu : ∀ a, u (ν.index a) ∈ B₀.s)
    (htail : ∀ᶠ h : ℝ in atTop, ∀ n, Y.CorrectsAt n R₀ h ε δ)
    (X : Plan s c Z) (hi : X.Included E) (hg : W ⊆ X.guard D)
    (hF : TorusCharts.Contains E Q.ground.F) :
    ∀ᶠ i in atTop, ∀ {t q : ℕ} (P : Packet r E D B₀ W t i q)
      (C : ∀ a : P.Label, Centre P a H),
      Y.CorrectsRecords (P := P) (H := H) R₀ δ C := by
  filter_upwards [Y.selected r hγ hu htail] with i h
  intro t q P C
  refine (common_copy (P := P) (H := H) Q.ground hF C).elim fun g hcopy => ⟨g, hcopy, ?_⟩
  intro a μ w he
  refine (copy_reading (P := P) (a := a) (μ := μ) (H := H) Q.ground hF (C a) X hi hg g
    (hcopy a) w he).elim fun j hj => ?_
  refine (lift_reading Q.ground.ξ (w.comp g.toRingEquiv.toRingHom)).elim
    fun ξ hξ => ⟨ξ, j, hξ, hj.1, hj.2.1, ?_⟩
  let xx : ν.J → qbar := fun b =>
    g.symm ((C a).ext.toQ ((C a).g.q (r.level i) (u (ν.index b))))
  exact @h E D W t P.point j (w.comp g.toRingEquiv.toRingHom) xx hj.2.2.1
    (fun b => hj.2.2.2 (ν.index b))

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
