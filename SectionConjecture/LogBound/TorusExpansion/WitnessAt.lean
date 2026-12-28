import SectionConjecture.LogBound.TorusExpansion.WitnessFields
import SectionConjecture.LogBound.LocalSplitting.LiftTransport
import SectionConjecture.LogBound.LocalSplitting.PairRestriction

/-!
# The level witness at the receiver embedding

Trperiod 982–1013 and Proof-InternalSpecialization §1. Move the witness of
`LevelsAt.witness` along `g : qbar →+* qbar` to the place `ω`. The two packet
lifts can be chosen independently of the Taylor lifts used for the
comparison: their substituted readings agree with the conjugated ones, and the
common point is determined by its arguments and its restriction to the cover.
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


local notation "ringC" => Cover B.plus.toRingHom E'
local notation "inc" => algebraMap B.A ringC
local notation "vars" => ν.J ⊕ ν.J
local notation "args" => Sum.elim (B.left ∘ u ∘ ν.index) right

/-- The common point of a level is the one chosen by `LevelsAt`: both have the
same two arguments and the same restriction to the cover (`eq_of_restrictions`). -/
theorem LevelsAt.common_eq
    (hL : LevelsAt B E' p₀ hp₀ right Y n v χ ξ h Wc π₀ hE eJ eL t err Δ hd E₁ z' w b₀ hdv
      pair x)
    (hopen : AlgebraicGeometry.IsOpenImmersion (pairMap l.T B.left B.right))
    (common : ringC →+* qbar)
    (hl : common.comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom)
    (hr : common.comp ((inc).comp B.right.toRingHom) = χ.comp l.T.origin.toRingHom)
    (hi : common.comp (fromCover B.plus.toRingHom E') = χ.comp (pair x).toRingHom) :
    common = Classical.choose hL :=
  letI := coverAlgebra B E' right
  have hh := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hL))
  B.eq_of_restrictions E' χ hopen v hl hh.1 hr hh.2.1 (hi.trans hh.2.2.1.symm)

/-- Conjugating the arc substitution of the chosen Taylor lift by `g` gives the
substitution of any Taylor lift `ℓ₀` at the conjugate arc centre. -/
theorem LevelsAt.arcChange
    (hL : LevelsAt B E' p₀ hp₀ right Y n v χ ξ h Wc π₀ hE eJ eL t err Δ hd E₁ z' w b₀ hdv
      pair x) [Algebra.Etale (Localization.Away den) E']
    (g : qbar →+* qbar) (φ : k →+* qbar) (hφ : φ = g.comp χ)
    (het : (MvPolynomial.aeval (R := k) args).toRingHom.Etale)
    (ℓ₀ : letI := coverAlgebra B E' right;
          Lift k (arcCentre B E' p₀ hp₀ φ x) (some : vars → Option vars)) :
    letI := coverAlgebra B E' right
    CoeffChange g
      ((arcInputs Y n h hE eJ eL t err Δ hd).plug
        ((Classical.choose (Classical.choose_spec hL)).increments Wc (bottomMap B E' π₀)))
      (((arcInputs Y n h hE eJ eL t err Δ hd).transport g).plug
        (ℓ₀.increments Wc (bottomMap B E' π₀))) := by
  let := coverAlgebra B E' right
  have := Pullback.cover_etale B.plus.toRingHom E' args het
  have he₀ : arcCentre B E' p₀ hp₀ φ x = g.comp (arcCentre B E' p₀ hp₀ χ x) := by
    rw [hφ]
    rfl
  exact Lift.plugChange g _ ℓ₀ he₀ Wc _ _ _ (fun _ => rfl)

/-- Conjugating the common substitution of the chosen Taylor lift by `g` gives
the substitution of any Taylor lift `ℓ₁` at the conjugate common point. -/
theorem LevelsAt.commonChange
    (hL : LevelsAt B E' p₀ hp₀ right Y n v χ ξ h Wc π₀ hE eJ eL t err Δ hd E₁ z' w b₀ hdv
      pair x) [Algebra.Etale (Localization.Away den) E'] (g : qbar →+* qbar)
    (het : (MvPolynomial.aeval (R := k) args).toRingHom.Etale)
    (hopen : AlgebraicGeometry.IsOpenImmersion (pairMap l.T B.left B.right))
    (common : ringC →+* qbar)
    (hl : common.comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom)
    (hr : common.comp ((inc).comp B.right.toRingHom) = χ.comp l.T.origin.toRingHom)
    (hi : common.comp (fromCover B.plus.toRingHom E') = χ.comp (pair x).toRingHom)
    (ℓ₁ : letI := coverAlgebra B E' right;
          Lift k (g.comp common) (freeze : vars → Option ν.J)) :
    letI := coverAlgebra B E' right
    CoeffChange g
      ((Axes.common E₁ eL Δ hd).plug
        ((Classical.choose (Classical.choose_spec (Classical.choose_spec hL))).increments Wc
          (bottomMap B E' π₀)))
      ((Axes.common E₁ eL Δ hd).plug (ℓ₁.increments Wc (bottomMap B E' π₀))) := by
  let := coverAlgebra B E' right
  have := Pullback.cover_etale B.plus.toRingHom E' args het
  exact Lift.commonChange g _ ℓ₁
    (congrArg g.comp (LevelsAt.common_eq hL hopen common hl hr hi)) Wc _ E₁ E₁ eL Δ hd

set_option maxHeartbeats 400000 in
/-- **The level witness at the receiver embedding.** The witness of
`LevelsAt.witness`, moved along `g` to the place `ω` (`place ξ = ω ∘ g`). The
two packet lifts `ℓ₀`, `ℓ₁` need not be the Taylor lifts chosen by `LevelsAt`;
the common point is any point with the same two arguments and the same
restriction to the cover. The lists `Fa'`, `Fb'` are the full lists at the
conjugate centres. -/
def LevelsAt.witnessAt
    (hL : LevelsAt B E' p₀ hp₀ right Y n v χ ξ h Wc π₀ hE eJ eL t err Δ hd E₁ z' w b₀ hdv
      pair x) (hb₀ : ∀ y, b₀ y ≠ 0) (t₀ : J) (order : J → ℕ+) (θ : ℂ_[p])
    (actual trunc : J → ℂ_[p]) (pow_time : z' t₀ ^ (order t₀ : ℕ) = θ)
    (pow_error : ∀ y, y ≠ t₀ → z' y ^ (order y : ℕ) = actual y - trunc y) (M : MarkedChart S)
    (V : Type) [Fintype V] [DecidableEq V] (c : V → S.A) (cusp : V → Polynomial qbar)
    (La Lb : V → Type) [∀ v, Fintype (La v)] [∀ v, Fintype (Lb v)] [∀ v, Nonempty (La v)]
    [∀ v, Nonempty (Lb v)]
    (Fa : ∀ v, FullList M Wc ((χ.comp x.toRingHom).comp π₀) (fun _ : Fin 1 => c v)
      (fun _ => cusp v) M.e (La v))
    (Fb : ∀ v, FullList M Wc ((χ.comp (pair x).toRingHom).comp π₀) (fun _ : Fin 1 => c v)
      (fun _ => cusp v) M.e (Lb v))
    (hla : ∀ P : Puiseux Wc.Var qbar → Prop,
      (∀ {Y' : Type} {M' : MarkedChart S} {R : Route S Y'} {γ : R.Markings M' Wc}, Lit w R γ →
        ∀ i a, P ((γ i).1 a)) → ∀ v y i a, P ((Fa v).γ y i a))
    (hrb : ∀ {K : Type} (s : Subst Wc.Var K qbar), none ∉ s.moved →
      ∀ v y i a, (Fb v).γ y i a ∈ s.Rooted)
    [Algebra.Etale (Localization.Away den) E']
    (g : qbar →+* qbar) (φ : k →+* qbar) (hφ : φ = g.comp χ)
    (ω : qbar →+* ℂ_[p]) (hω : place ξ = ω.comp g)
    (het : (MvPolynomial.aeval (R := k) args).toRingHom.Etale)
    (hopen : AlgebraicGeometry.IsOpenImmersion (pairMap l.T B.left B.right))
    (common : ringC →+* qbar)
    (hl : common.comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom)
    (hr : common.comp ((inc).comp B.right.toRingHom) = χ.comp l.T.origin.toRingHom)
    (hi : common.comp (fromCover B.plus.toRingHom E') = χ.comp (pair x).toRingHom)
    (ℓ₀ : letI := coverAlgebra B E' right;
          Lift k (arcCentre B E' p₀ hp₀ φ x) (some : vars → Option vars))
    (ℓ₁ : letI := coverAlgebra B E' right;
          Lift k (g.comp common) (freeze : vars → Option ν.J))
    (hc : ∀ v, (cusp v).map g = cusp v)
    (Fa' : ∀ v, FullList M Wc ((φ.comp x.toRingHom).comp π₀) (fun _ : Fin 1 => c v)
      (fun _ => cusp v) M.e (La v))
    (Fb' : ∀ v, FullList M Wc ((φ.comp (pair x).toRingHom).comp π₀) (fun _ : Fin 1 => c v)
      (fun _ => cusp v) M.e (Lb v)) :
    LevelWitness
      ((rootData (L := L) ξ z' t₀ order θ actual trunc pow_time pow_error).atPlace ω) :=
  letI := coverAlgebra B E' right
  LevelWitness.atPlace
    (hL.witness hb₀ t₀ order θ actual trunc pow_time pow_error M V c cusp La Lb Fa Fb hla hrb)
    ω g hω
    ((φ.comp x.toRingHom).comp π₀) ((φ.comp (pair x).toRingHom).comp π₀)
    (by rw [hφ]; rfl) (by rw [hφ]; rfl)
    (((arcInputs Y n h hE eJ eL t err Δ hd).transport g).plug
      (ℓ₀.increments Wc (bottomMap B E' π₀)))
    ((Axes.common E₁ eL Δ hd).plug (ℓ₁.increments Wc (bottomMap B E' π₀)))
    (by
      rw [LevelsAt.witness_s hL (hla := hla) (hrb := hrb)]
      exact LevelsAt.arcChange hL g φ hφ het ℓ₀)
    (by
      rw [LevelsAt.witness_s' hL (hla := hla) (hrb := hrb)]
      exact LevelsAt.commonChange hL g het hopen common hl hr hi ℓ₁)
    hc Fa' Fb'

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
