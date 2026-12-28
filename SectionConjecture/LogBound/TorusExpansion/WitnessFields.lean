import SectionConjecture.LogBound.TorusExpansion.LevelWitnesses

/-!
# The two substitutions of the level witness

The substitutions of `LevelsAt.witness` are the ones plugged through the Taylor
lifts chosen by `LevelsAt`. Later files conjugate these substitutions, so they
need the two fields as equations rather than by unfolding the witness.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion.Interpolation

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry TorusCharts Counterexample.Original.Charts TorusSamples InverseChart
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux
open MovingGates MarkedCharts Specialize LocalSplitting
open LocalSplitting.Receiver LocalSplitting.Receiver.Pullback
open Real (exp log)
open scoped Classical
attribute [local instance] Counterexample.Coordinates.completedAlgebra FixedField.number

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original}
  {σ ρ τ : Type} [Finite σ] [Finite ρ] [Finite τ]
  {I : Finset (PadicAlgCl p)} {K₀ : IntermediateField ℚ k} {R : ℕ}

variable {c : x.Coordinates} {b : c.Prepared o.I.u} {f : b.Fixed}
variable {l : o.Charts f.π.toProjector}
  {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {V : TorusCharts.Values l.T τ} {A₀ : Patch T (PadicAlgCl p)} {B₀ : Disk l.T ℂ_[p]}
  {hv : V.Fits B₀} {hw : Nested A₀ B₀}
  {ν : Parameters l.T.origin u} {m₀ : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ f.π.a) τ) K₀ I R}
  {A : OnTower Q.ground hv hw z ν m₀}
  {s : l.Multiple} {d : LocalData A₀ z I s} {c₀ : ℕ}

attribute [local instance] PairPatch.ring PairPatch.alg

variable {den : l.T.R} (B : PairPatch l.T den (u ∘ ν.index) ν.coord)
    (E' : Type) [CommRing E'] [Algebra (Localization.Away den) E']

variable (p₀ : Localization.Away den →ₐ[k] k)
    (hp₀ : B.atOrigin.toRingHom.comp B.plus.toRingHom = p₀.toRingHom)
    {right : ν.J → B.A}

variable (Y : Interpolation A c₀ d) (n : ℕ) (v : l.T.R →ₐ[k] k) (χ : k →+* qbar)
  (ξ : qbar →+* PadicAlgCl p) (h : ℝ) {S : Bottom} (Wc : Coords S) (π₀ : S.A →+* E')
  {J L : Type} [Fintype J] [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
  (hE : ∀ x, Q.ground.φ x ∈ E₀) (eJ : J → ℕ+) (eL : L → ℕ+) (t : J) (err : ν.J ↪ J)
  (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b'.free) (E₁ : IntermediateField ℚ qbar)
  (z' : J → ℂ_[p]) (w : Ink Wc.Var) (b₀ : L → ℂ_[p]) (hdv : IsUnit (v den))
  (pair : Sol p₀.toRingHom E' ≃ Sol (Fractions.lift den v hdv).toRingHom E')
  (x : Sol p₀.toRingHom E')

variable {B E' p₀ hp₀ Y n v χ ξ h Wc π₀ hE eJ eL t err Δ hd E₁ z' w b₀ hdv pair x}

/-- The arc substitution of `LevelsAt.witness` is the arc inputs plugged through
the Taylor lift at the arc centre chosen by `LevelsAt`. -/
theorem LevelsAt.witness_s
    (hL : LevelsAt B E' p₀ hp₀ right Y n v χ ξ h Wc π₀ hE eJ eL t err Δ hd E₁ z' w b₀ hdv
      pair x) {hb₀ : ∀ y, b₀ y ≠ 0} {t₀ : J} {order : J → ℕ+} {θ : ℂ_[p]}
    {actual trunc : J → ℂ_[p]} {pow_time : z' t₀ ^ (order t₀ : ℕ) = θ}
    {pow_error : ∀ y, y ≠ t₀ → z' y ^ (order y : ℕ) = actual y - trunc y} {M : MarkedChart S}
    {V : Type} {_iV : Fintype V} {_dV : DecidableEq V} {c : V → S.A}
    {cusp : V → Polynomial qbar} {La Lb : V → Type} {_iLa : ∀ v, Fintype (La v)}
    {_iLb : ∀ v, Fintype (Lb v)} {_nLa : ∀ v, Nonempty (La v)} {_nLb : ∀ v, Nonempty (Lb v)}
    {Fa : ∀ v, FullList M Wc ((χ.comp x.toRingHom).comp π₀) (fun _ : Fin 1 => c v)
      (fun _ => cusp v) M.e (La v)}
    {Fb : ∀ v, FullList M Wc ((χ.comp (pair x).toRingHom).comp π₀) (fun _ : Fin 1 => c v)
      (fun _ => cusp v) M.e (Lb v)}
    {hla : ∀ P : Puiseux Wc.Var qbar → Prop,
      (∀ {Y' : Type} {M' : MarkedChart S} {R : Route S Y'} {γ : R.Markings M' Wc}, Lit w R γ →
        ∀ i a, P ((γ i).1 a)) → ∀ v y i a, P ((Fa v).γ y i a)}
    {hrb : ∀ {K : Type} (s : Subst Wc.Var K qbar), none ∉ s.moved →
      ∀ v y i a, (Fb v).γ y i a ∈ s.Rooted} :
    letI := coverAlgebra B E' right
    (hL.witness hb₀ t₀ order θ actual trunc pow_time pow_error M V c cusp La Lb Fa Fb hla hrb).s =
      (arcInputs Y n h hE eJ eL t err Δ hd).plug
        ((Classical.choose (Classical.choose_spec hL)).increments Wc (bottomMap B E' π₀)) := by
  unfold LevelsAt.witness
  rfl

/-- The common substitution of `LevelsAt.witness` is the common inputs plugged
through the Taylor lift at the common point chosen by `LevelsAt`. -/
theorem LevelsAt.witness_s'
    (hL : LevelsAt B E' p₀ hp₀ right Y n v χ ξ h Wc π₀ hE eJ eL t err Δ hd E₁ z' w b₀ hdv
      pair x) {hb₀ : ∀ y, b₀ y ≠ 0} {t₀ : J} {order : J → ℕ+} {θ : ℂ_[p]}
    {actual trunc : J → ℂ_[p]} {pow_time : z' t₀ ^ (order t₀ : ℕ) = θ}
    {pow_error : ∀ y, y ≠ t₀ → z' y ^ (order y : ℕ) = actual y - trunc y} {M : MarkedChart S}
    {V : Type} {_iV : Fintype V} {_dV : DecidableEq V} {c : V → S.A}
    {cusp : V → Polynomial qbar} {La Lb : V → Type} {_iLa : ∀ v, Fintype (La v)}
    {_iLb : ∀ v, Fintype (Lb v)} {_nLa : ∀ v, Nonempty (La v)} {_nLb : ∀ v, Nonempty (Lb v)}
    {Fa : ∀ v, FullList M Wc ((χ.comp x.toRingHom).comp π₀) (fun _ : Fin 1 => c v)
      (fun _ => cusp v) M.e (La v)}
    {Fb : ∀ v, FullList M Wc ((χ.comp (pair x).toRingHom).comp π₀) (fun _ : Fin 1 => c v)
      (fun _ => cusp v) M.e (Lb v)}
    {hla : ∀ P : Puiseux Wc.Var qbar → Prop,
      (∀ {Y' : Type} {M' : MarkedChart S} {R : Route S Y'} {γ : R.Markings M' Wc}, Lit w R γ →
        ∀ i a, P ((γ i).1 a)) → ∀ v y i a, P ((Fa v).γ y i a)}
    {hrb : ∀ {K : Type} (s : Subst Wc.Var K qbar), none ∉ s.moved →
      ∀ v y i a, (Fb v).γ y i a ∈ s.Rooted} :
    letI := coverAlgebra B E' right
    (hL.witness hb₀ t₀ order θ actual trunc pow_time pow_error M V c cusp La Lb Fa Fb hla hrb).s' =
      (Axes.common E₁ eL Δ hd).plug
        ((Classical.choose (Classical.choose_spec (Classical.choose_spec hL))).increments Wc
          (bottomMap B E' π₀)) := by
  unfold LevelsAt.witness
  rfl

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
