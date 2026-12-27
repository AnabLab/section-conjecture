import SectionConjecture.LogBound.PlaneAnchor.BandBridges
import SectionConjecture.LogBound.PlaneAnchor.StripCuts

/-!
# Two transports from one lifted band
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open CurveAnchor Set Filter Topology
open scoped unitInterval

variable {D U J : Hall} {A : Type} [CommRing A]
    {e : Edge D.A U.A} {δ : e.A} {c : J.Pt → A →+* ℂ} {g : A →+* e.A}
    {eval : D.Pt → ℂ → A →+* ℂ} {s t : D.Pt}
    {a : MarkedRay U e s.toRingHom} {b : MarkedRay U e t.toRingHom}
    {C : StripChart e δ c g eval} {x : FaceRay e δ g eval a} {y : FaceRay e δ g eval b}
    {p : Path s t} (B : Band C x y p)

/-- Continuous lifting on a strip of arbitrary positive height. -/
def StripLiftLaw (J : Hall) : Prop :=
  ∀ {ε : I}, 0 < ε → ∀ p : (I × I) × I → J.Pt,
    ContinuousOn p ((univ ×ˢ Ioo 0 ε) ×ˢ univ) →
    ∃ m : (I × I) × I → J.Mark, ContinuousOn m ((univ ×ˢ Ioo 0 ε) ×ˢ univ) ∧
      ∀ i t r : I, t ∈ Ioo 0 ε → J.loc (m ((i, t), r)) = p ((i, t), r)

namespace Band

/-- One choice of marks on the punctured band for the two comparisons.
Only the locations agree at the ends of the turn. -/
structure Marking (B : Band C x y p) where
  m : (I × I) × I → J.Mark
  cont : ContinuousOn m ((univ ×ˢ Ioo 0 B.ε) ×ˢ univ)
  loop : ∀ v : I × I, v.2 ∈ Ioo 0 B.ε → J.loc (m (v, 0)) = J.loc (m (v, 1))
  reads : ∀ v : (I × I) × I, v.1.2 ∈ Ioo 0 B.ε →
    c (J.loc (m v)) = eval (B.plane v).1 (B.plane v).2

theorem marking (cover : StripLiftLaw J) : Nonempty B.Marking := by
  obtain ⟨m, hm, hl, hr⟩ := B.lift (cover B.pos)
  exact ⟨⟨m, hm, hl, hr⟩⟩

end Band

open Jacobi

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    {P : PlaneChart S z F} {g : P.Y.A →+* e.A}
    {ev : D.Pt → ℂ → MvPolynomial (Option τ) S.A →+* ℂ}
    {C : StripChart (J := P.star.U.H) e δ P.coords (g.comp P.p.toRingHom) ev}
    {x : FaceRay e δ (g.comp P.p.toRingHom) ev a}
    {y : FaceRay e δ (g.comp P.p.toRingHom) ev b} {B : Band C x y p}
    [Current] (R : B.Marking) (bridge : BridgeLaw e)
    (f : Pass U P.star.U.H) (proj : f.ψ.comp P.star.loc.ψ = e.loc.comp g)

include bridge proj in
/-- At angle zero the lifts follow the given path across the face. -/
theorem Band.Marking.follows :
    ∀ᶠ t in 𝓝[>] (0 : I), ∀ ht : 0 < t,
      Follows P.star.U.H (f.sendLift _ _ ((cut a t ht).up (cut b t ht) (D.sail ⟦p⟧)))
        (fun j => R.m ((j, t), 0)) := by
  apply P.follows_on_cuts a b f g proj _ rfl B.start (B.start_bridge bridge)
    (fun t i => R.m ((i, t), 0))
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds B.pos)] with t ht hε
  refine ⟨R.cont.comp_continuous (by fun_prop)
    (fun _ => ⟨⟨mem_univ _, ht, hε⟩, mem_univ _⟩), ?_⟩
  exact fun i => (R.reads ((i, t), 0) ⟨ht, hε⟩).trans (B.start_coord (i, t) hε).symm

include bridge proj in
/-- Over the left endpoint the same lifts follow the positive turn. -/
theorem Band.Marking.inertia :
    ∀ᶠ t in 𝓝[>] (0 : I), ∀ ht : 0 < t,
      Follows P.star.U.H (f.sendLift _ _ ((cut a t ht).up (cut (turned a) t ht) (.refl _)))
        (fun j => R.m ((0, t), j)) := by
  apply P.follows_on_cuts a (turned a) f g proj (.refl _) (p := Path.refl s) (by simp)
    B.rotation (B.rotation_bridge bridge) (fun t i => R.m ((0, t), i))
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds B.pos)] with t ht hε
  refine ⟨R.cont.comp_continuous (by fun_prop)
    (fun _ => ⟨⟨mem_univ _, ht, hε⟩, mem_univ _⟩), ?_⟩
  exact fun i => (R.reads ((0, t), i) ⟨ht, hε⟩).trans (B.rotation_coord i t ⟨ht, hε⟩).symm


end SectionConjecture.LogBound.PlaneAnchor.Transport
