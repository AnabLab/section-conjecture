import SectionConjecture.LogBound.MarkedCharts.ReturnTests
import SectionConjecture.LogBound.SeedEstimates.LivePlan
import SectionConjecture.LogBound.SeedEstimates.DisplacedPair

/-!
# The two marked legs over one arithmetic lift

Trmark 97–109 and 122–161. The initial sheet is chosen on the fixed
desk. On each side the approach ends at that side's actual fibre point,
and the second path projects to its specified base argument. The identity
returns below serve only to read the moving flags at their landings.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.LivePlan

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open JointPlan.Centres

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {ι : Type} [Finite ι]
    {S E U k : Type} [CommRing S] [CommRing E] [CommRing U] [Algebra S E]
    [Field k] [IsAlgClosed k] [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E]

/-- The two actual base arguments and the slots they reach. The
projected endpoints alone would lose the chosen continuations. -/
theorem paired_legs (s : LivePlan ok D) (π : MvPolynomial ι ℚ →+* D.1.A)
    (onto : Function.Surjective π) {J : Type} [Finite J] [Nonempty J]
    (y : J → D.1.Mark) (r : D.1.A) (hr : ∀ j, D.1.eval (y j) r ≠ 0) :
    ∃ (W : Set D.1.Mark) (F : Finset D.1.A) (δ : ℝ), W.Nonempty ∧ IsCompact W ∧
      (∀ t ∈ W, D.1.eval t r ≠ 0) ∧ 0 < δ ∧
      ∀ (L : LiftPairing (S := S) E k) (i : ℕ) (v : k →+* ℂ) (x : L.Γ i)
        (fromE : E →+* U) (fromD : D.1.A →+* U)
        (idx : Bool → J) (base : Bool → unitInterval → S →+* ℂ)
        (p : Bool → unitInterval → D.1.A →+* ℂ) (q : Bool → unitInterval → U →+* ℂ),
        (∀ e b, Continuous fun t => p e t b) →
        (∀ e b, Continuous fun t => q e t b) →
        (∀ e, p e 0 = D.1.eval (y (idx e))) →
        (∀ e, p e 1 = (q e 0).comp fromD) →
        (q false 0).comp fromE = (L.commonAt i v x).toRingHom →
        (q true 0).comp fromE = (L.arcAt i v x).toRingHom →
        (∀ e t, ((q e t).comp fromE).comp (algebraMap S E) = base e t) →
        (∀ e t, ∀ b ∈ F, dist (p e t b) (D.1.eval (y (idx e)) b) < δ) →
        (∀ e t, ∀ b ∈ F, dist (q e t (fromD b)) (D.1.eval (y (idx e)) b) < δ) →
        ∃ (ρ : Bool → EmbeddingReturn D.1) (g h : Bool → C(unitInterval, D.1.Mark)),
          (∀ e, g e 0 = y (idx e) ∧ h e 0 = g e 1 ∧ (ρ e).y = h e 1) ∧
          (∀ e t, D.1.eval (g e t) = p e t ∧ D.1.eval (h e t) = (q e t).comp fromD ∧
            g e t ∈ W ∧ h e t ∈ W) ∧
          (∀ e, (ρ e).y ∈ W) ∧
          Nonempty ((s.table π onto).Branch fromE fromD (L.commonAt i v x).toRingHom
            (base false) (ρ false)) ∧
          Nonempty ((s.table π onto).Branch fromE fromD (L.arcAt i v x).toRingHom
            (base true) (ρ true)) := by
  obtain ⟨W, F, δ, ne, compact, regular, pos, move⟩ := MarkedCharts.through_centre y r hr
  refine ⟨W, F, δ, ne, compact, regular, pos, ?_⟩
  intro L i v x fromE fromD idx base p q cp cq start mid first second above hp hq
  choose gh agree using fun e => (move (idx e) fromD (q e 0) (p e) (q e)
    (cp e) (cq e) (start e) (mid e) rfl (hp e) (hq e)).exists
  let g := fun e => (gh e).1
  let h := fun e => (gh e).2
  let ρ : Bool → EmbeddingReturn D.1 := fun e => ⟨h e 1, h e 1, RingHom.id _, rfl⟩
  have branch (e : Bool) (a : E →+* ℂ) (ha : (q e 0).comp fromE = a) :
      Nonempty ((s.table π onto).Branch fromE fromD a (base e) (ρ e)) :=
    ⟨⟨fun t => (q e t).comp fromE, fun b => cq e (fromE b), ha, above e, q e 1, rfl,
        ((agree e).2.2 1).2.1.symm⟩⟩
  exact ⟨ρ, g, h, fun e => ⟨(agree e).1, (agree e).2.1, rfl⟩,
    fun e => (agree e).2.2, fun e => ((agree e).2.2 1).2.2.2,
    branch false _ first, branch true _ second⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.LivePlan
