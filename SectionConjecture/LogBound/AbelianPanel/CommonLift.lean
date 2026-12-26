import SectionConjecture.LogBound.AbelianPanel
import SectionConjecture.LogBound.AbelianPanel.CompactBudget

/-!
# Comparing sections on one base over the growth ring

On each compact patch we have a lift of the exponential of the bounded
vector, and the marks supply a lift of the original section. Evaluation
identifies their structure maps, so the two points can be subtracted.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

namespace SectionConjecture.LogBound.AbelianPanel.Budget

variable {X : Type} {H : Hall} (g : Growth X) {G : AGp (Sp H.E)}

private lemma sp_ext {A : Type} [CommRing A] {p q : (Sp A).pt (ring g)}
    (h : ∀ t, p.map (eval g t) = q.map (eval g t)) : p = q := by
  apply Sp.ptEquiv.injective
  change p.toRingHom = q.toRingHom
  refine RingHom.ext fun a => ext g fun t => ?_
  have e := congrArg Scheme.pt.toRingHom (h t)
  rw [Sp.toRingHom_map, Sp.toRingHom_map] at e
  exact RingHom.congr_fun e a

/-- Common lifts over the same point of the constant field. -/
theorem common_lift (Z : G.pt (Sp.pt (algebraMap H.E H.A))) (x : X → H.Mark)
    (hx : g.marks x) (v : X → G.pt (base H))
    (p : G.alg.X.pt (ring g)) (hp : ∀ t, p.map (eval g t) = (v t).val) :
    ∃ (r : (Sp H.E).pt (ring g)) (e : ∀ t, r.map (eval g t) = base H) (a b : G.pt r),
      (∀ t, G.map _ (e t) a = atMark G Z (x t)) ∧ ∀ t, G.map _ (e t) b = v t := by
  let f := lift g (fun t => H.eval (x t)) hx
  let r := (Sp.pt (algebraMap H.E H.A)).map f
  have e (t) : r.map (eval g t) = base H := by
    unfold r
    rw [Scheme.pt.map_map]
    exact map_eval (x t)
  have ep : G.alg.π.pt p = r := by
    refine sp_ext g fun t => ?_
    rw [← Scheme.pt.pt_map, hp, AGp.pt.property, e]
  refine ⟨r, e, G.map f rfl Z, G.mkPt p ep, fun t => ?_, fun t => AGp.pt.ext (hp t)⟩
  rw [G.map_map]
  rfl

end SectionConjecture.LogBound.AbelianPanel.Budget
