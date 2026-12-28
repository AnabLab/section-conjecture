import SectionConjecture.LogBound.LocalSplitting.FixedRoots
import SectionConjecture.LogBound.MarkedCharts.LevelTorsors

/-!
# The fixed marking convention and the deck changes of the receiver matching

Doubt 4b in #3672: two of the premises that `LocalSplitting.FixedRoots` leaves to the producer of
the witnesses (Proof-InternalSpecialization §1; basischange 10–28; trmark 188–220).

* **One chart, two centres.** The marked chart of a level at an algebraic centre
  (`MarkedCharts.markedChart`) uses the centre only for its centre and its clearing data; its
  group, level torsor, root order and frames do not depend on it. So the chart is frozen at the
  designated seed centre, and the vertex markings at an actual centre `qa` are maps out of the same
  algebra. `fullList_of_isVertex` turns such markings, given as vertex markings of the chart at
  `qa`, into a full list over `qa` in the frozen chart, with the base identities at `qa`. The two
  chart objects are never identified.
* **Deck changes fixed in advance.** `FullList.push` re-marks a full list by fixed deck elements;
  `LevelWitness.push` does so at every vertex, independently on the two sides, and gives a level
  witness again. So deck changes chosen before the matching are absorbed into the lists, for all
  visits, windows, strikes and directions at once. Deck changes chosen later act by the same
  elements on both walks (`LevelWitness.arcWalk`, `LevelWitness.commonWalk`).
* **The shared seed.** In `LevelWitness.walk_frozen` the seed route and its markings are one
  datum for both sides, in the frozen chart. On the actual data it is the seed of one
  `TateSeeds.CuspRoute` whose chart is the frozen chart of the level, so that `hγS` is
  `CuspRoute.rooted` and the multiplicity is `C * D`.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds VolumeComparison Puiseux MarkedCharts
open MovingGates Specialize PadicMatch

section Push

variable {S : Bottom} {M : MarkedChart S} {U : Coords S} {q₀ : S.A →+* qbar} {q : ℕ}
  {c : Fin (q + 1) → S.A} {cusp : Fin (q + 1) → Polynomial qbar} {e : ℕ} {L : Type}

/-- **Re-marking a full list by fixed deck elements**, one at each vertex. The base series and
the line coordinate are unchanged, since deck elements act by algebra automorphisms over the
base. -/
def FullList.push (F : FullList M U q₀ c cusp e L) (g : Fin (q + 1) → M.G) :
    FullList M U q₀ c cusp e L where
  γ x i := M.F.push (g i) (F.γ x i)
  inj x x' h := F.inj <| funext fun i => by
    have h' := congrArg (M.F.push (g i)⁻¹) (congrFun h i)
    simpa only [← Torsor.push_mul, inv_mul_cancel, Torsor.push_one] using h'
  base x i y := by
    rw [Torsor.push_apply, AlgEquiv.commutes]
    exact F.base x i y
  line x i := by
    rw [Torsor.push_apply, AlgEquiv.commutes]
    exact F.line x i
  closed x g' := by
    obtain ⟨x', hx'⟩ := F.closed x fun i => (g i)⁻¹ * g' i * g i
    refine ⟨x', funext fun i => ?_⟩
    rw [hx', ← Torsor.push_mul, ← Torsor.push_mul]
    congr 1
    group

theorem FullList.push_γ (F : FullList M U q₀ c cusp e L) (g : Fin (q + 1) → M.G) (x : L)
    (i : Fin (q + 1)) : (F.push g).γ x i = M.F.push (g i) (F.γ x i) := rfl

end Push

namespace LevelWitness

variable {p : ℕ} [Fact p.Prime] {R : RootData p} (w : LevelWitness R)

/-- **Deck changes fixed before the matching**, absorbed into the full lists: the arc sheets at
each vertex are re-marked by `ga`, the common sheets by `gb`, independently. The result is a level
witness with the same chart, centres and substitutions. -/
def push (ga gb : w.V → w.M.G) : LevelWitness R where
  S := w.S
  M := w.M
  U := w.U
  qa := w.qa
  qb := w.qb
  s := w.s
  s' := w.s'
  hm := w.hm
  hι := w.hι
  hnone := w.hnone
  hU := w.hU
  hkept := w.hkept
  hlift := w.hlift
  b₀ := w.b₀
  hb₀ := w.hb₀
  V := w.V
  c := w.c
  cusp := w.cusp
  La := w.La
  Lb := w.Lb
  Fa v := (w.Fa v).push fun _ => ga v
  Fb v := (w.Fb v).push fun _ => gb v
  hγ v x i _ := w.hγ v x i _
  hγ' v x i _ := w.hγ' v x i _
  hconv₀ v x i _ := w.hconv₀ v x i _

end LevelWitness

section Convention

open LevelTorsors EtalePathAction PuiseuxBounds

/-- A full list with one vertex in a chart frozen at its seed. The actual centre
determines the base series. The chart may use an order common to several frame groups. -/
def fullList_at_vertex {S : Bottom} (M : MarkedChart S) (qa : S.A →+* qbar)
    (clearA : Clear S.C S.c qa) (U : Coords S) (c : S.A)
    (u : Polynomial qbar) {L : Type} (γ : L → (M.F.A →+* Puiseux U.Var qbar))
    (hv : ∀ y, IsVertex { M with q := qa, clear := clearA } U c u (γ y))
    (inj : Function.Injective γ) (closed : ∀ y g, ∃ y', γ y' = M.F.push g (γ y)) :
    FullList M U qa (fun _ : Fin 1 => c) (fun _ => u) M.e L where
  γ y _ := γ y
  inj y y' h := inj (congrFun h 0)
  base y _ z := (hv y).base z
  line y _ := (hv y).line
  closed y g := by
    obtain ⟨y', hy'⟩ := closed y (g 0)
    refine ⟨y', funext fun i => ?_⟩
    rw [show i = 0 from Fin.ext (by have := i.isLt; omega)]
    exact hy'

variable {S : Bottom} [ConnectedSpace (PrimeSpectrum S.C.B)] {x : S.C.B →+* ℂ} {n : Type}
  [Fintype n] [DecidableEq n] (ρ : Line x x →* GL n ℤ_[2]) {b₀ b : ℕ} (h0 : 1 ≤ b₀)
  (hb : b₀ ≤ b) {F₀ : Torsor S.C.B (GL n (ZMod (2 ^ b₀)))} (hF₀ : IsFrameTorsor ρ b₀ F₀)
  (F : Torsor S.C.B (GL n (ZMod (2 ^ b)))) (hF : IsFrameTorsor ρ b F)

/-- **The fixed marking convention** (Proof-InternalSpecialization §1; trmark 188–220). Freeze
the marked chart of the level at the seed centre `q₀`. Vertex markings of the chart at an actual
centre `qa`, listed injectively and closed under the deck group, form a full list over `qa` in
the frozen chart, with the same root order. The base identities are those at `qa`. -/
def fullList_of_isVertex (q₀ qa : S.A →+* qbar) (clear₀ : Clear S.C S.c q₀)
    (clearA : Clear S.C S.c qa) (U : Coords (S.withLevel F₀)) (c : (S.withLevel F₀).A)
    (u : Polynomial qbar) {L : Type}
    (γ : L → ((markedChart S ρ h0 hb hF₀ F hF q₀ clear₀).F.A →+* Puiseux U.Var qbar))
    (hv : ∀ y, IsVertex (markedChart S ρ h0 hb hF₀ F hF qa clearA) U c u (γ y))
    (inj : Function.Injective γ) (closed : ∀ y g, ∃ y', γ y' = F.push g (γ y)) :
    FullList (markedChart S ρ h0 hb hF₀ F hF q₀ clear₀) U qa (fun _ : Fin 1 => c) (fun _ => u)
      (markedChart S ρ h0 hb hF₀ F hF q₀ clear₀).e L :=
  fullList_at_vertex (markedChart S ρ h0 hb hF₀ F hF q₀ clear₀)
    qa clearA U c u γ hv inj closed

end Convention

end SectionConjecture.LogBound.LocalSplitting
