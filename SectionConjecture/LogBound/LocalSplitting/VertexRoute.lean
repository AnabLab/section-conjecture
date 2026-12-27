import SectionConjecture.LogBound.TorusExpansion.PairedLevels
import SectionConjecture.LogBound.LocalSplitting.FixedConvention

/-!
# A vertex in the full list as a lit route

Trmark 119–151. The one-vertex route lets us apply the uniform ink
bound directly to each member of the full list at that vertex.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds VolumeComparison Puiseux MarkedCharts
open MovingGates Specialize PadicMatch LevelTorsors EtalePathAction PuiseuxBounds

/-- The route with one vertex. -/
def vertexRoute {S : Bottom} (c : S.A) (u : Polynomial qbar) : Route S Unit :=
  ⟨0, fun _ => c, fun _ => u, fun _ => 1⟩

/-- A vertex sheet as a marking along the route with one vertex. -/
def vertexMarking {S : Bottom} {M : MarkedChart S} {U : Coords S} {c : S.A}
    {u : Polynomial qbar} {χ : M.F.A →+* Puiseux U.Var qbar} (h : IsVertex M U c u χ) :
    (vertexRoute c u).Markings M U := fun _ => ⟨χ, h⟩

variable {S : Bottom} [ConnectedSpace (PrimeSpectrum S.C.B)] {x : S.C.B →+* ℂ} {n : Type}
  [Fintype n] [DecidableEq n] (ρ : Line x x →* GL n ℤ_[2]) {b₀ b : ℕ} (h0 : 1 ≤ b₀)
  (hb : b₀ ≤ b) {F₀ : Torsor S.C.B (GL n (ZMod (2 ^ b₀)))} (hF₀ : IsFrameTorsor ρ b₀ F₀)
  (F : Torsor S.C.B (GL n (ZMod (2 ^ b)))) (hF : IsFrameTorsor ρ b F)

/-- The sheets of `fullList_of_isVertex` satisfy whatever holds for all lit markings. -/
theorem fullList_of_isVertex_lit (q₀ qa : S.A →+* qbar) (clear₀ : Clear S.C S.c q₀)
    (clearA : Clear S.C S.c qa) (U : Coords (S.withLevel F₀)) (c : (S.withLevel F₀).A)
    (u : Polynomial qbar) {L : Type}
    (γ : L → ((markedChart S ρ h0 hb hF₀ F hF q₀ clear₀).F.A →+* Puiseux U.Var qbar))
    (hv : ∀ y, IsVertex (markedChart S ρ h0 hb hF₀ F hF qa clearA) U c u (γ y))
    (inj : Function.Injective γ) (closed : ∀ y g, ∃ y', γ y' = F.push g (γ y))
    (w : Ink U.Var) (hw : ∀ y, Lit w (vertexRoute c u) (vertexMarking (hv y)))
    (P : Puiseux U.Var qbar → Prop)
    (h : ∀ {Y' : Type} {M : MarkedChart (S.withLevel F₀)} {R : Route (S.withLevel F₀) Y'}
      {γ : R.Markings M U}, Lit w R γ → ∀ i a, P ((γ i).1 a)) (y : L) (i : Fin 1)
    (a : (markedChart S ρ h0 hb hF₀ F hF q₀ clear₀).F.A) :
    P ((fullList_of_isVertex ρ h0 hb hF₀ F hF q₀ qa clear₀ clearA U c u γ hv inj closed).γ y i a) :=
  h (hw y) (0 : Fin 1) a

end SectionConjecture.LogBound.LocalSplitting
