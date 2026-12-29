import SectionConjecture.LogBound.PlaneAnchor.SheetMotion
import SectionConjecture.LogBound.PlaneAnchor.CarriedLoops

/-!
# Transporting the initial duality to another sheet

The new cycles use the original exterior representatives, with the
angles of the original marking, regardless of the logarithmic lift.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product.Sheets

open Smoothing.Necks AlgebraicGeometry
open OAI.NumberTheory.Transcendence Betti PeriodBounds MarkedSystems GeometricFamilies
open scoped unitInterval

variable {S G E X O J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [TopologicalSpace O]
    [TopologicalSpace (Option E)] [DiscreteTopology (Option E)]
    {p : S} {g : G} {F : Pencil S G} {A : Option E → Chart S G}
    {u v c : Option E → ℂ} {U V K : Set (S × G × ℂ)} {r : ℝ}
    {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Cuts F A U K r u v}
    {N : J → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {R : ∀ e, Reading (A e) p g N (u e) (v e) (c e)}
    {D : Hall} {M : SchFT D.A} {W : Set ((S × G × ℂ) × ℂ)} {loc : ↥W → D.Pt}
    (Z : Sheets F R π V M loc) {P : H.Product π j V O} {w w' : ↥W} {s s' : D.Mark}
    {i : C(M.pt (D.seat (D.loc s)), X)} {i' : C(M.pt (D.seat (D.loc s')), X)}
    {OC OJ B : Type} [TopologicalSpace OC] [TopologicalSpace OJ]
    [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
    {a : C(OC, O)} {b : C(OJ, O)} {join : E → Prop} [DecidablePred join] {t : I}
    {x : M.pt (D.seat (D.loc s))} {x' : M.pt (D.seat (D.loc s'))}

/-- It suffices to choose a path to this sheet above the prescribed
locations. The target basing paths may be chosen independently. -/
theorem dual (base : ∀ z, π (j z) = z.val.1) (γ : Path w w') (δ : Path s s')
    (hδ : ∀ t, D.loc (δ t) = loc (γ t))
    (L : P.Slice (Z.point w) i) (L' : P.Slice (Z.point w') i')
    (inc : ∀ a h, Z.map ⟨i a, h⟩ = a.val) (inc' : ∀ a h, Z.map ⟨i' a, h⟩ = a.val)
    (n : ∀ e, (R e).Realization F w.val.1 w.val.2)
    (n' : ∀ e, (R e).Realization F w'.val.1 w'.val.2)
    (m : Marking D (E ⊕ B ⊕ E) (Cell.single M) 1)
    (T : Loops B L.old (assemble fun e => (n e).cylinder.place L.affine) t a b join x)
    (rel : T.Relation)
    (hd : ∀ i l, loopValue (T.based i) (Cell.singleB _ ℚ 1 M (m.b s l)) =
      if l = i then 1 else 0) (paths : ∀ y, Path x' y) :
    ∃ T' : Loops B L'.old (assemble fun e => (n' e).cylinder.place L'.affine) t a b join x',
      T.Same T' ∧ T'.Relation ∧
      ∀ i l, loopValue (T'.based i) (Cell.singleB _ ℚ 1 M (m.b s' l)) =
        if l = i then 1 else 0 := by
  obtain ⟨motion⟩ := Z.motion base γ δ hδ L L' inc inc' n n'
  have same := L.carry_same L' (fun e => (n e).cylinder) (fun e => (n' e).cylinder) T paths
  exact ⟨_, same, motion.dual same m rel hd⟩

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product.Sheets
