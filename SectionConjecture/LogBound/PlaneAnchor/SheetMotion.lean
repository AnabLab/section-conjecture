import SectionConjecture.LogBound.PlaneAnchor.MoveOn
import SectionConjecture.LogBound.PlaneAnchor.MovedMark
import SectionConjecture.LogBound.PlaneAnchor.ReadingMotion

/-!
# The motion in the complete marked family

A path between lifts of any two smooth parameters stays away from
transverse time zero. The location equation along the path places the
motion in the family carrying the original Betti marking.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product

open Smoothing.Necks AlgebraicGeometry
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open scoped unitInterval

variable {S G E X O J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [TopologicalSpace O]
    {p : S} {g : G} {F : Pencil S G} {A : Option E → Chart S G}
    {u v c : Option E → ℂ} {U V K : Set (S × G × ℂ)} {r : ℝ}
    {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Cuts F A U K r u v}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {R : ∀ e, Reading (A e) p g B (u e) (v e) (c e)}
    {D : Hall} {M : SchFT D.A} {W : Set ((S × G × ℂ) × ℂ)} {loc : ↥W → D.Pt}

/-- Common data before any paths, markings or choices of realizations.
The parameter locus W retains the logarithm in its last coordinate. -/
structure Sheets (F : Pencil S G) (R : ∀ e, Reading (A e) p g B (u e) (v e) (c e))
    (π : X → S × G × ℂ) (V : Set (S × G × ℂ)) (M : SchFT D.A) (loc : ↥W → D.Pt) where
  sub : ∀ w : ↥W, w.val.1 ∈ V
  time : ∀ w : ↥W, Puiseux.q w.val.2 = w.val.1.2.2
  valid : ∀ (w : ↥W) e, Nonempty ((R e).Realization F w.val.1 w.val.2)
  regular : ∀ e, Continuous (fun w : ↥W => (R e).log w.val.1)
  map : C({x // π x ∈ V ∧ (π x).2.2 ≠ 0}, M.X.pt ℂ)
  proj : ∀ w q, π q.val = w.val.1 → M.π.pt (map q) = D.seat (loc w)

namespace Sheets

variable (Z : Sheets F R π V M loc)

/-- The smooth parameter in the domain of the product. -/
def point (w : ↥W) : ↥V := ⟨w.val.1, Z.sub w⟩

variable [TopologicalSpace (Option E)] [DiscreteTopology (Option E)]
    {P : H.Product π j V O} {w w' : ↥W} {s s' : D.Mark}
    {i : C(M.pt (D.seat (D.loc s)), X)} {i' : C(M.pt (D.seat (D.loc s')), X)}

/-- The endpoint slices and the endpoint realizations can be supplied
after the marked path. Only the location of each intermediate mark is used. -/
theorem motion (base : ∀ z, π (j z) = z.val.1) (γ : Path w w') (δ : Path s s')
    (hδ : ∀ t, D.loc (δ t) = loc (γ t))
    (L : P.Slice (Z.point w) i) (L' : P.Slice (Z.point w') i')
    (inc : ∀ a h, Z.map ⟨i a, h⟩ = a.val) (inc' : ∀ a h, Z.map ⟨i' a, h⟩ = a.val)
    (n : ∀ e, (R e).Realization F w.val.1 w.val.2)
    (n' : ∀ e, (R e).Realization F w'.val.1 w'.val.2) :
    Nonempty (Motion M.π.pt (fun t => D.seat (D.loc (δ t))) (fibreIn M s) (fibreIn M s')
      L.old L'.old (assemble fun e => (n e).cylinder.place L.affine)
      (assemble fun e => (n' e).cylinder.place L'.affine)) := by
  let y : C(I, ↥V) := ⟨fun t => Z.point (γ t),
    (continuous_subtype_val.fst.comp γ.continuous).subtype_mk _⟩
  let z : C(I, ℂ) := ⟨fun t => (γ t).val.2, by fun_prop⟩
  obtain ⟨N⟩ := P.reading_motion base y z R (fun e t => (Z.valid (γ t) e).some)
    (fun e => (Z.regular e).comp γ.continuous)
    (congrArg Z.point γ.source.symm) (congrArg Z.point γ.target.symm)
    (congrArg (fun u : ↥W => u.val.2) γ.source.symm)
    (congrArg (fun u : ↥W => u.val.2) γ.target.symm) L L' n n'
  refine ⟨N.pushOn Z.map ?_ ?_ inc inc'⟩
  · intro t x hx
    change π x ∈ V ∧ (π x).2.2 ≠ 0
    rw [hx]
    exact ⟨(y t).property, (Z.time (γ t)) ▸ Puiseux.q_ne _⟩
  · intro t q hq
    rw [hδ]
    exact Z.proj (γ t) q hq

end Sheets
end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product
