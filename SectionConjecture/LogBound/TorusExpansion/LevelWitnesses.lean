import SectionConjecture.LogBound.TorusExpansion.PairedLevels
import SectionConjecture.LogBound.LocalSplitting.FixedConvention

/-!
# The receiver witness at a paired lift

Proof-MarkedFibres, “Equality of germs and weights”, and
Proof-InternalSpecialization §1. Use the roots of the corrected
tape at both centres and keep the level's auxiliary tuple fixed
across all lifts.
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
    [Algebra.Etale (Localization.Away den) E']

variable [IsAlgClosed k] [Module.Free (Localization.Away den) E']
    [Module.Finite (Localization.Away den) E'] [Nontrivial E']
    (p₀ : Localization.Away den →ₐ[k] k)
    (hp₀ : B.atOrigin.toRingHom.comp B.plus.toRingHom = p₀.toRingHom)
    {right : ν.J → B.A}

/-! ### The level witness of one paired lift -/

variable (Y : Interpolation A c₀ d) (n : ℕ) (v : l.T.R →ₐ[k] k) (χ : k →+* qbar)
  (ξ : qbar →+* PadicAlgCl p) (h : ℝ) {S : Bottom} (Wc : Coords S) (π₀ : S.A →+* E')
  {J L : Type} [Fintype J] [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
  (hE : ∀ x, Q.ground.φ x ∈ E₀) (eJ : J → ℕ+) (eL : L → ℕ+) (t : J) (err : ν.J ↪ J)
  (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b'.free) (E₁ : IntermediateField ℚ qbar)
  (z' : J → ℂ_[p]) (w : Ink Wc.Var) (b₀ : L → ℂ_[p]) (hdv : IsUnit (v den))
  (pair : Sol p₀.toRingHom E' ≃ Sol (Fractions.lift den v hdv).toRingHom E')
  (x : Sol p₀.toRingHom E')

/-- Root data at the place `ξ` for the corrected tuple `z'` on the arc axes `J` and common
axes `L`. The time root at `t₀` gives the receiver time and the error roots give the differences
between the actual entries and their truncations. -/
def rootData (t₀ : J) (order : J → ℕ+) (θ : ℂ_[p]) (actual trunc : J → ℂ_[p])
    (pow_time : z' t₀ ^ (order t₀ : ℕ) = θ)
    (pow_error : ∀ y, y ≠ t₀ → z' y ^ (order y : ℕ) = actual y - trunc y) :
    RootData p where
  A := J
  B := L
  σ := place ξ
  time := t₀
  order := order
  θ := θ
  actual := actual
  trunc := trunc
  a := z'
  pow_time := pow_time
  pow_error := pow_error

variable {B E' p₀ hp₀ Y n v χ ξ h Wc π₀ hE eJ eL t err Δ hd E₁ z' w b₀ hdv pair x}

set_option maxHeartbeats 400000 in
/-- **The level witness of one paired lift** (doubt 4b in #3672, Proof-MarkedFibres,
"Equality of germs and weights"). At the point `x`, take the substitutions of the two lifts
chosen by `LevelsAt`. The full lists `Fa` and `Fb` in the same marked chart `M` lie over the arc
centre `χ ∘ x ∘ π₀` and the common centre `χ ∘ pair x ∘ π₀`, respectively.

By `hla` (as supplied by `fullList_of_isVertex_lit`), every property of all markings lit by
`w` holds for the arc sheets. In particular these sheets converge at `(z', b₀)` by the last
clause of `LevelsAt`. The common sheets are rooted for every substitution keeping the cusp
variable by `hrb`. -/
def LevelsAt.witness (hL : LevelsAt B E' p₀ hp₀ right Y n v χ ξ h Wc π₀ hE eJ eL t err Δ hd E₁ z'
      w b₀ hdv pair x) (hb₀ : ∀ y, b₀ y ≠ 0) (t₀ : J) (order : J → ℕ+) (θ : ℂ_[p])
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
      ∀ v y i a, (Fb v).γ y i a ∈ s.Rooted) :
    LocalSplitting.LevelWitness
      (rootData (L := L) ξ z' t₀ order θ actual trunc pow_time pow_error) :=
  letI := coverAlgebra B E' right
  let F := arcInputs Y n h hE eJ eL t err Δ hd
  let b₁ := Axes.common E₁ eL Δ hd
  let π := bottomMap B E' π₀
  let qb := Classical.choose hL
  let f₀ := Classical.choose (Classical.choose_spec hL)
  let f₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec hL))
  have hh := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hL))
  have hqa : (arcCentre B E' p₀ hp₀ χ x).comp π = (χ.comp x.toRingHom).comp π₀ := hh.2.2.2.1
  have hqb : qb.comp π = (χ.comp (pair x).toRingHom).comp π₀ := hh.2.2.2.2.1
  let sa := F.plug (f₀.increments Wc π)
  let sb := b₁.plug (f₁.increments Wc π)
  let ω := place ξ
  have hMove := hh.2.2.2.2.2
  have hBase := hMove.2.2.2
  -- Transport only the base identities, keeping both chosen substitutions fixed.
  have hSpec := (congrArg₂ (fun qa qb : S.A →+* qbar =>
    (∀ j, some j ∈ sa.moved → spec ω z' (sa.U (some j)) =
      HahnSeries.C (ω (qb (Wc.u j)) - ω (qa (Wc.u j))) + up ω (sb.U (some j))) ∧
    (∀ j, some j ∉ sa.moved → qa (Wc.u j) = qb (Wc.u j)) ∧
    ∀ y, (spec ω z' (sa.run (Wc.baseSeries qa y))).coeff 0 = ω (qb y))
    hqa hqb).mp ⟨hBase.1, hBase.2.1, hBase.2.2.1⟩
  { S := S
    M := M
    U := Wc
    qa := (χ.comp x.toRingHom).comp π₀
    qb := (χ.comp (pair x).toRingHom).comp π₀
    s := sa
    s' := sb
    hm := hMove.1
    hι := hMove.2.1
    hnone := hMove.2.2.1
    hU := hSpec.1
    hkept := hSpec.2.1
    hlift := hSpec.2.2
    b₀ := b₀
    hb₀ := hb₀
    V := V
    c := c
    cusp := cusp
    La := La
    Lb := Lb
    Fa := Fa
    Fb := Fb
    hγ := hla _ fun hγ i a => (hγ i).2.rooted _ hMove.2.2.1 a
    hγ' := hrb _ (hMove.1 ▸ hMove.2.2.1)
    hconv₀ := hla _ hBase.2.2.2 }

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
