import SectionConjecture.LogBound.LocalSplitting.CompactControl
import SectionConjecture.LogBound.LocalSplitting.CompactUnits
import SectionConjecture.LogBound.LocalSplitting.ReceiverCompact
import SectionConjecture.LogBound.LocalSplitting.RightData
import SectionConjecture.LogBound.TorusExpansion.ArcSources

/-!
# Uniform control at the origins of the arc lifts

The finite cover above all conjugates of the pair origin is compact.
Choose one bound there for the inverse slope, the endpoint coordinates
and their reciprocals before choosing the lift or the complex embedding.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open SAV Filter AV AV.Local SmallDivision Division TorusCharts
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.Transcendence Arith
open LocalSplitting Receiver LocalSplitting.Receiver.Pullback
open scoped Classical

attribute [local instance] completedAlgebra PairPatch.ring PairPatch.alg

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ : Type} {u : σ → l.T.R} {V : Values l.T τ} {S : ArcSource l u}
  (patch : PairPatch l.T V.den (u ∘ S.b.index) S.b.coord)
  (H : patch.RightData) (E : Type) [CommRing E] [Algebra (Localization.Away V.den) E]

local notation "R₀" => Localization.Away V.den
local notation "R₁" => Cover patch.plus.toRingHom E
local notation "inc" => algebraMap patch.A R₁
local notation "incl" => fromCover patch.plus.toRingHom E

set_option maxHeartbeats 400000 in
/-- The agreement at the pair origin is exactly the one used in
`ArcSource.Matches.receiver_endpoint`. The control may depend on the
observed lift, while the bound applies to all lifts at once. -/
theorem ArcSource.origin_control [Finite τ] [Module.Finite (Localization.Away V.den) E]
    [Algebra.Etale (Localization.Away V.den) E] :
    letI := coordinates (k := k) patch.plus.toRingHom E H.args
    let entry : τ → R₁ := fun j => incl (algebraMap R₀ E (V.coord j).val)
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (q : R₁ →+* qbar)
      (f : Receiver.Lift k q (some : S.b.J ⊕ S.b.J → Option (S.b.J ⊕ S.b.J)))
      (ι : qbar →+* ℂ) (ψ : k →+* ℂ),
      (ι.comp q).comp inc = ψ.comp patch.atOrigin.toRingHom →
      ∃ D : Receiver.Control f.map entry, D.slope (Emb.ofCompleted none ι) ≤ M ∧
        ∀ j, ‖ι (q (entry j))‖ ≤ Real.exp M ∧ ‖(ι (q (entry j)))⁻¹‖ ≤ Real.exp M := by
  let := coordinates (k := k) patch.plus.toRingHom E H.args
  intro entry
  have := cover_etale patch.plus.toRingHom E H.args H.etale
  obtain ⟨T, tT, w, Q, hQ, hw, hit⟩ := compact_origin patch.plus.toRingHom E patch.atOrigin
  have unit (j : τ) : IsUnit (entry j) :=
    ((V.coord j).isUnit.map (algebraMap R₀ E)).map incl
  obtain ⟨C, hc, slope⟩ := Receiver.compact_control (k := k) w hQ hw
    (some : S.b.J ⊕ S.b.J → Option (S.b.J ⊕ S.b.J)) entry
  obtain ⟨M, hM, units⟩ :=
    ((eventually_ge_atTop C).and (eventually_compact_units w hQ hw entry unit)).exists
  refine ⟨M, hc.trans hM, ?_⟩
  intro q f ι ψ origin
  have here := hit (ι.comp q) ψ origin
  obtain ⟨D, hd⟩ := slope q f ι here
  exact ⟨D, hd.trans hM, units (ι.comp q) here⟩

end SectionConjecture.LogBound.TorusExpansion
