import SectionConjecture.LogBound.PlaneAnchor.PeriodMinors
import SectionConjecture.LogBound.PlaneAnchor.ProjectiveColumn
import SectionConjecture.LogBound.PlaneAnchor.ProjectiveFiltration
import SectionConjecture.LogBound.PlaneAnchor.SmoothCoefficient
import SectionConjecture.LogBound.PlaneAnchor.PlaneModerate

/-!
# The pure coefficient in the marking of the measured periods

Use the original affine readings for the basis, the regular columns
and the estimates of the spanning rows. All three tests precede
the choice of a panel or a polarization.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest.MarkedPlane

open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence Geo PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Coefficients
open PlaneAnchor

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n] (P : MarkedPlane H n)

/-- On one complete fibre, a regular differential with the prescribed
restriction to the open of integration. -/
structure Extension (s : H.Mark) (k : n) where
  Y : SchFT ℂ
  [smooth : Smooth Y.π]
  [proj : IsProjective Y.π]
  v : Cell.Along (Cell.single Y) (Cell.single P.X) (Sp.map (H.eval s))
  cart : v.IsCart
  i : (P.readings.fib s).Y ⟶ Y
  square : (P.readings.fib s).v.Comm v (Cell.singleMap i) (Cell.singleMap P.j)
  η : Y.AlgForms.E 1
  restrict : Cell.pullD 1 (Cell.singleMap i) (Y.formsD 1 (Y.AlgForms.cl η)) =
    (P.readings.fib s).Y.formsD 1
      ((P.readings.fib s).Y.AlgForms.cl (P.readings.forms s k).ω)

attribute [local instance] Extension.smooth Extension.proj

/-- The same measured matrix supplies the good coefficient on the
punctured chart and the period frame used in the strip calculation. -/
theorem coefficient [Geo.Comparison] [Geo.Extraction] [CohomologyFiberLaws]
    [GeometricPeriods.Tin] [MarkedGeneratorLaws] [BettiMarkingLaws]
    [Smooth P.X.π] [IsProjective P.X.π]
    (h : ∀ s, IsUnit (P.matrix s))
    (S : Finset n) (half : 2 * S.card = Fintype.card n)
    (forms : ∀ s, ∀ k ∈ S, Nonempty (P.Extension s k))
    (bounds : ∀ {T : Type} [SACoord T] [TopologicalSpace T] [SASpace Set.univ T]
      (x : T → H.Mark), Continuous x → SemialgebraicMark x →
      ∀ g : Growth T, g.marks x → Nonempty (Trials g (fun t => (h (x t)).unit))) :
    ∃ (Q : Panel 2 H n) (D : Coeff H n),
      Nonempty (Realizes (Cell.singleMap P.j) P.m P.a P.readings Q) ∧
      Presents Q D ∧ D.Good ∧ P.m.DefinesArithmeticTransport D.toArithmeticSystem ∧
      D.grade = (fun k => if k ∈ S then 1 else 0) ∧ D.omega = Q.conn ∧
      ∀ s, (D.P s).val = P.matrix s := by
  obtain ⟨-, Q, ⟨r⟩⟩ := P.frame h
  have hf := projective_filtration P.X P.m r.basis Q r.frame S half fun s k hk => by
    obtain ⟨u⟩ := forms s k hk
    exact (r.projective_column s k u.Y u.v u.cart u.i u.square u.η u.restrict).2
  obtain ⟨D, ha, hp, hg, hw, ho, -, pol, good⟩ :=
    Regular.smooth_coefficient P.X P.m P.lattice r.basis Q r.frame
      (fun k => if k ∈ S then 1 else 0) (by intro k; split <;> simp) hf
  have hd (s) : (D.P s).val = P.matrix s := by rw [hp]; exact r.periods s
  have growth : Moderate D.P := by
    apply moderate_of_trials D pol
    intro T _ _ _ x cx sx g hx
    rw [show D.P ∘ x = (fun t => (h (x t)).unit) from funext fun t => Units.ext (hd (x t))]
    exact bounds x cx sx g hx
  refine ⟨Q, D, ⟨r⟩, ⟨ha, hp, ?_, hw⟩, good (hp ▸ growth), ?_, hg, ho, hd⟩
  · intro s
    rw [Coeff.flag, hg, hp, hf]
  · rw [ha]
    exact r.frame.toDefinesArithmeticTransport

end SectionConjecture.LogBound.PlaneTest.MarkedPlane
