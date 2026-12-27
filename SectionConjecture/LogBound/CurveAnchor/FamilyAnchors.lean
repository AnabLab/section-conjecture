import SectionConjecture.LogBound.CurveAnchor.KummerAnchor

/-!
# A common marked open for the actual Kummer coordinates

Trperiod 1097–1106 and 1145–1157. The unit hypotheses hold on the generic
torus chart. Shrinking away from every coordinate hyperplane y j = 1
and choosing one étale chart leaves the original logarithms on the
marking space unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration.CurveDetection

attribute [local instance] Tangent.Edge.current

def FamilyAnchors {H : Hall} {κ : Type} [Finite κ] (y : κ → H.Aˣ)
    (_hy : ∀ j, y j ≠ 1) (_i : Complex.I ∈ H.E)
    (a : κ → ℂ) (_ha : ∀ j, Complex.exp (a j) = H.eval H.zero (y j)) : Prop :=
  ∃ (z : κ → C(H.Mark, ℂ)) (hz : ∀ j s, Complex.exp (z j s) = H.eval s (y j)),
    (∀ j, z j H.zero = a j) ∧
    ∃ (S : Hall) (p : Pass S H), p.toHom.Principal ∧
      (∀ j, IsUnit (p.ψ ((y j : H.A) - 1))) ∧
      ∀ j, Anchor ((kummerPanel (hz j)).pull p)

open Jacobi Tangent Coefficients LegendreFamily LegendreBlock LegendreTest

private theorem family_open {H : Hall} {κ : Type} [Finite κ] (y : κ → H.Aˣ)
    (hy : ∀ j, y j ≠ 1) :
    ∃ (S : Hall) (p : Pass S H), p.toHom.Principal ∧
      ∀ j, IsUnit (p.ψ ((y j : H.A) - 1)) := by
  classical
  let := Fintype.ofFinite κ
  let f : H.A := ∏ j, ((y j : H.A) - 1)
  have hf : f ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr fun e => hy j (Units.ext e)
  let W : AffineChart H.E := { A := H.A, geometric := H.geometric, a := H.a }
  obtain ⟨a⟩ := AffineChart.away (X := W) (show f ≠ 0 from hf)
  obtain ⟨p,hp⟩ := a.loc.exists_pass
  refine ⟨a.U.H,p,hp.symm ▸ a.inlet.principal,?_⟩
  have hu : IsUnit (p.ψ (∏ j, ((y j : H.A) - 1))) := by
    rw [hp]
    exact a.inlet.unit
  rw [map_prod, IsUnit.prod_iff] at hu
  exact fun j => hu j (Finset.mem_univ _)

private theorem mapped_ne_one {H S : Hall} (p : Pass S H) (hp : p.toHom.Principal)
    (y : H.Aˣ) (hy : y ≠ 1) : Units.map p.ψ.toMonoidHom y ≠ 1 := by
  intro h
  have e : p.ψ y = 1 := congrArg Units.val h
  exact hy (Units.ext (hp.injective (e.trans (map_one p.ψ).symm)))

/-- Choose logarithms with the specified initial values on the original base.
Construct the anchors directly on one common chart for all coordinates. -/
theorem family_anchors {H : Hall} {κ : Type} [Finite κ] (y : κ → H.Aˣ)
    (hy : ∀ j, y j ≠ 1) (i : Complex.I ∈ H.E)
    (a : κ → ℂ) (ha : ∀ j, Complex.exp (a j) = H.eval H.zero (y j)) :
    FamilyAnchors y hy i a ha := by
  choose z hzero hz using fun j => exists_log (H := H) (y j) (a j) (ha j)
  refine ⟨z,hz,hzero,?_⟩
  rcases isEmpty_or_nonempty κ with h | h
  · exact ⟨H,Pass.id H,Hom.Principal.id,fun j => isEmptyElim j,fun j => isEmptyElim j⟩
  obtain ⟨j⟩ := h
  obtain ⟨T,p,hp,hu⟩ := family_open y hy
  obtain ⟨S,q,n,θ,hq,_,ht⟩ := charted_base _ (mapped_ne_one p hp (y j) (hy j))
  let r := p.comp q
  have hr : r.toHom.Principal := hp.comp hq
  refine ⟨S,r,hr,fun k => (hu k).map q.ψ,fun k => ?_⟩
  let := Coefficients.inducing
  let := Jacobi.inductionAvailable
  obtain ⟨c,b,f₁,f₂,m,hc,_,maps,_,_,rich⟩ :=
    algebraic_data _ ht (mapped_ne_one r hr (y k) (hy k))
  have h : AtProjection ((kummerPanel (hz k)).pull r) b (hom m.L f₁ f₂) := by
    refine LegendreTest.projection _ m hc maps rich ?_
    intro D U e f g a hf hg δ hδ hδ0 ht
    exact edge_link (hz k) r m hc maps hf hg δ hδ hδ0 ht
  exact InductionAvailable.anchor _ _ _ (r.le i)
    ⟨0, fun s => kF_of_nonpos (w := z k (r.lift s)) le_rfl⟩ b _ _ h

end SectionConjecture.LogBound.KummerPanel
