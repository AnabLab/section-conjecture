import SectionConjecture.LogBound.PlaneAnchor.SheetPlacement
import SectionConjecture.LogBound.PlaneAnchor.PlaneSweeps

/-!
# Turns of the transported sheets

Use the same logarithmic domain to compare two parameters and to turn
around one. No preferred model of a fibre enters the location equation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open AlgebraicGeometry Node Smoothing.Necks
open scoped unitInterval

namespace Node.Chart.Cuts.Product.Sheets

variable {S G E X O J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [TopologicalSpace O]
    [TopologicalSpace (Option E)] [DiscreteTopology (Option E)]
    {p : S} {g : G} {F : Pencil S G} {A : Option E → Chart S G}
    {u v c : Option E → ℂ} {U V K : Set (S × G × ℂ)} {r : ℝ}
    {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Cuts F A U K r u v}
    {N : J → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {R : ∀ e, Reading (A e) p g N (u e) (v e) (c e)}
    {D : Hall} {M : SchFT D.A} {W : Set ((S × G × ℂ) × ℂ)} {loc : ↥W → D.Pt}

/-- The lift of a full turn, tested on any placement of the initial fibre. -/
def TurnAt (Z : Sheets F R π V M loc) (P : H.Product π j V O) (w : ↥W) (s r : D.Mark) : Prop :=
  D.loc s = D.loc r ∧ ∃ γ : Path s r, ∀ L : Z.Placement P w s,
    Nonempty (Turn M.π.pt (fun t => D.seat (D.loc (γ t))) (fun a => a.val) L.slice.old L.neck)

end Node.Chart.Cuts.Product.Sheets

namespace PlaneChart

open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport
open MvPolynomial Filter Topology

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι τ : Type}
    {A : AffineChart E} {a : ι → A.A} {f : MvPolynomial (Option τ) A.A}
    (P : PlaneChart A a f) {S G X O D : Type}
    [NormedAddCommGroup S] [NormedSpace ℂ S] [NormedAddCommGroup G] [NormedSpace ℂ G]
    [TopologicalSpace X] [TopologicalSpace O] [TopologicalSpace (Option D)]
    [DiscreteTopology (Option D)] [Finite D]
    {p : S} {g : G} {F : Pencil S G} {C : Option D → Chart S G}
    {u v c : Option D → ℂ} {U V K : Set (S × G × ℂ)} {r : ℝ}
    {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Chart.Cuts F C U K r u v}
    {J : Type} {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {b : S → A.H.Pt} {G' : G → τ → ℂ}
    {s : S × G × ℂ → ℂ → P.star.U.H.Mark}
    (M : SchFT P.star.U.H.A)
    {W : Set ((S × G × ℂ) × ℂ)} {loc : ↥W → P.star.U.H.Pt}

/-- The coordinate identity used on the face also controls monodromy.
The marking on the domain is used on each entire lifted turn. -/
theorem sheet_turns (T : H.Product π j V O) (base : ∀ z, π (j z) = z.val.1)
    {R : ∀ e, Reading (C e) p g B (u e) (v e) (c e)}
    (Z : Chart.Cuts.Product.Sheets F R π V M loc)
    (hv : V ∈ 𝓝 (p, g, (0 : ℂ)))
    (coord : ∀ w : ↥W, P.coords (loc w) =
      eval₂Hom (b w.val.1.1).toRingHom (splice (G' w.val.1.2.1) w.val.1.2.2))
    (mark : ∀ w : ↥W, P.star.U.H.loc (s w.val.1 w.val.2) = loc w)
    (covers : ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ z, Puiseux.q z = y.2.2 → (y, z) ∈ W ∧
      Continuous (fun t : I => s (circleAt y t) (z + (t : ℂ)))) :
    ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ z, Puiseux.q z = y.2.2 →
      ∃ h : (y, z) ∈ W, Z.TurnAt T ⟨(y, z), h⟩ (s y z) (s y (z + 1)) := by
  have sweep := P.plane_sweeps (s := s) (b := b) (G' := G') M T base R hv
    (covers.mono fun y hy z hz => (congrArg P.coords (mark ⟨(y, z), (hy z hz).1⟩)).trans
      (coord ⟨(y, z), (hy z hz).1⟩)) Z.map
    (covers.mono fun y hy z hz q hq => (Z.proj ⟨(y, z), (hy z hz).1⟩ q hq).trans
      (congrArg P.star.U.H.seat (mark ⟨(y, z), (hy z hz).1⟩).symm))
  filter_upwards [covers, sweep] with y hc h
  intro z hz
  obtain ⟨_, ht⟩ := h
  obtain ⟨hw, cont⟩ := hc z hz
  obtain ⟨he, γ, _, turn⟩ := ht z hz cont
  exact ⟨hw, he, γ, fun L => turn L.i L.slice L.d L.inc⟩

end PlaneChart
end SectionConjecture.LogBound.PlaneAnchor
