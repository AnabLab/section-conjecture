import SectionConjecture.LogBound.PlaneAnchor.SheetPlacement

/-!
# Equality in an arbitrary placement of the prescribed fibre

For trperiod, Lemma `lem:gen`, C2.12–16, the choice of an exterior
placement must not change the affine points seen by the integral. Both
maps back to the fibre use the same inverse on the punctured family.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product.Sheets

open Smoothing.Necks AlgebraicGeometry
open OAI.NumberTheory.Transcendence Betti PeriodBounds MarkedSystems GeometricFamilies

variable {S G E X O J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [TopologicalSpace O]
    {p : S} {g : G} {F : Pencil S G} {A : Option E → Chart S G}
    {u v c : Option E → ℂ} {U V K : Set (S × G × ℂ)} {r : ℝ}
    {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Cuts F A U K r u v}
    {N : J → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {R : ∀ e, Reading (A e) p g N (u e) (v e) (c e)}
    {D : Hall} {M : SchFT D.A} {W : Set ((S × G × ℂ) × ℂ)} {loc : ↥W → D.Pt}
    {Z : Sheets F R π V M loc} {P : H.Product π j V O} {w : ↥W} {s : D.Mark}

namespace Placement

/-- The comparison only needs the image of the one affine point. -/
theorem affine_of_map (L : Z.Placement P w s) (base : ∀ z, π (j z) = z.val.1)
    (i : C(M.pt (D.seat (D.loc s)), X)) (inc : ∀ a h, Z.map ⟨i a, h⟩ = a.val)
    (v : M.pt (D.seat (D.loc s))) (z : F.fibre w.val.1)
    (hv : i v = j (Pencil.insert (H.sub (P.sub (Z.sub w))) z)) :
    v = L.slice.affine z := by
  have he : i v = L.i (L.slice.affine z) := hv.trans (L.slice.inc z).symm
  have h : π (i v) ∈ V ∧ (π (i v)).2.2 ≠ 0 := by
    rw [hv, base]
    exact ⟨Z.sub w, Z.time w ▸ Puiseux.q_ne _⟩
  have h' : π (L.i (L.slice.affine z)) ∈ V ∧ (π (L.i (L.slice.affine z))).2.2 ≠ 0 :=
    he ▸ h
  apply Subtype.ext
  exact (inc v h).symm.trans ((congrArg Z.map (Subtype.ext he)).trans (L.inc _ h'))

end Placement
end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product.Sheets
