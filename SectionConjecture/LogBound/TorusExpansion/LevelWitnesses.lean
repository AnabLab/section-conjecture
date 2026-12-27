import SectionConjecture.LogBound.TorusExpansion.PairedLevels
import SectionConjecture.LogBound.LocalSplitting.FixedConvention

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

variable {c : x.Coordinates} {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ}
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

local notation "ringC" => Cover B.plus.toRingHom E'
local notation "inc" => algebraMap B.A ringC
local notation "args" => Sum.elim (B.left ∘ u ∘ ν.index) (B.right ∘ ν.coord)
local notation "vars" => ν.J ⊕ ν.J

variable [IsAlgClosed k] [Module.Free (Localization.Away den) E']
    [Module.Finite (Localization.Away den) E'] [Nontrivial E']
    (p₀ : Localization.Away den →ₐ[k] k)
    (hp₀ : B.atOrigin.toRingHom.comp B.plus.toRingHom = p₀.toRingHom)

local notation "incl" => fromCover B.plus.toRingHom E'


/-! ### The level witness of one paired lift -/

variable (Y : Interpolation A c₀ d) (n : ℕ) (v : l.T.R →ₐ[k] k) (χ : k →+* qbar)
  (ξ : qbar →+* PadicAlgCl p) (h : ℝ) {S : Bottom} (Wc : Coords S) (π₀ : S.A →+* E')
  {J L : Type} [Fintype J] [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
  (hE : ∀ x, Q.ground.φ x ∈ E₀) (eJ : J → ℕ+) (eL : L → ℕ+) (t : J) (err : ν.J ↪ J)
  (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b'.free) (E₁ : IntermediateField ℚ qbar)
  (z' : J → ℂ_[p]) (w : Ink Wc.Var) (b₀ : L → ℂ_[p]) (hdv : IsUnit (v den))
  (pair : Sol p₀.toRingHom E' ≃ Sol (Fractions.lift den v hdv).toRingHom E')
  (x : Sol p₀.toRingHom E')

/-- The root data of a corrected tuple `z'` on the arc axes `J`, with the common axes `L`, at the
place `ξ`: the time axis `t₀`, the root orders, the receiver time, the actual entries and their
truncations, with the time and error powers of `z'`. -/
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
/-- **The level witness of one paired lift** (doubt 4b in #3672; Proof-MarkedFibres, "Equality of
germs and weights"). From the base inputs `LevelsAt` at the point `x`, with a nonzero auxiliary
tuple `b₀`: the arc centre `χ ∘ x ∘ π₀` and the common centre `χ ∘ pair x ∘ π₀`, the
substitutions `s`, `s'` of the lifts chosen there, and the full lists `Fa`, `Fb` over the two
centres in one marked chart `M`. The arc sheets are lit by the ink `w` (`hla`: whatever holds
for every `Lit w` marking holds for them, as `fullList_of_isVertex_lit` gives it), so they
converge at `(z', b₀)` by the last clause of `LevelsAt`; the common sheets are rooted for every
substitution keeping the cusp variable (`hrb`). -/
def LevelsAt.witness (hL : LevelsAt B E' p₀ hp₀ Y n v χ ξ h Wc π₀ hE eJ eL t err Δ hd E₁ z' w b₀
      hdv pair x) (hb₀ : ∀ y, b₀ y ≠ 0) (t₀ : J) (order : J → ℕ+) (θ : ℂ_[p])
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
  letI := coverAlgebra B E'
  let F := arcInputs Y n h hE eJ eL t err Δ hd
  let b₁ := Axes.common E₁ eL Δ hd
  let π := bottomMap B E' π₀
  let qb := Classical.choose hL
  let f₀ := Classical.choose (Classical.choose_spec hL)
  let f₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec hL))
  have hh := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hL))
  have hqa : (arcCentre B E' p₀ hp₀ χ x).comp π = (χ.comp x.toRingHom).comp π₀ := hh.2.2.2.1
  have hqb : qb.comp π = (χ.comp (pair x).toRingHom).comp π₀ := hh.2.2.2.2.1
  { S := S
    M := M
    U := Wc
    qa := (χ.comp x.toRingHom).comp π₀
    qb := (χ.comp (pair x).toRingHom).comp π₀
    s := F.plug (f₀.increments Wc π)
    s' := b₁.plug (f₁.increments Wc π)
    hm := hh.2.2.2.2.2.1
    hι := hh.2.2.2.2.2.2.1
    hnone := hh.2.2.2.2.2.2.2.1
    -- TODO: `exact` times out; likely a `DecidableEq (J ⊕ L)` instance mismatch with `R.dA`/`R.dB`.
    hU := sorry
    hkept := fun j hj => (RingHom.congr_fun hqa (Wc.u j)).symm.trans
      ((hh.2.2.2.2.2.2.2.2.2.1 j hj).trans (RingHom.congr_fun hqb (Wc.u j)))
    -- TODO: as for `hU`.
    hlift := sorry
    b₀ := b₀
    hb₀ := hb₀
    V := V
    c := c
    cusp := cusp
    La := La
    Lb := Lb
    Fa := Fa
    Fb := Fb
    hγ := hla _ fun hγ i a => (hγ i).2.rooted _ hh.2.2.2.2.2.2.2.1 a
    hγ' := hrb _ (hh.2.2.2.2.2.1 ▸ hh.2.2.2.2.2.2.2.1)
    hconv₀ := hla _ hh.2.2.2.2.2.2.2.2.2.2.2 }

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
