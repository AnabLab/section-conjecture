import SectionConjecture.LogBound.PlaneAnchor.CartesianInsertion
import SectionConjecture.LogBound.PlaneAnchor.PlacedPoints

/-!
# The actual projective image of the affine evaluation

For trperiod, Lemma `lem:gen`, C2.12–15. A placement over a logarithmic
lift may be chosen before the affine evaluation. The given inverse on
the total space forces the affine inclusion in any such placement.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.Completion

open AlgebraicGeometry Node Chart.Cuts.Product
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {S G E O J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace O]
    {p : S} {g : G} {F : Pencil S G} {A : Option E → Chart S G}
    {u v c : Option E → ℂ} {U V K : Set (S × G × ℂ)} {r : ℝ}
    {H : Chart.Cuts F A U K r u v}
    {N : J → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {R : ∀ e, Reading (A e) p g N (u e) (v e) (c e)}
    {D : Hall} {W : Set ((S × G × ℂ) × ℂ)} {loc : ↥W → D.Pt}
    {w : ↥W} {s : D.Mark}
    {d : ℕ} {f : S × G × ℂ → Terms d → ℂ} (C : Completion F U f)
    [IsNoetherianRing D.A] (a : Terms d → D.A)
    {Y : SchFT ℂ} (b : SFT.Cart (Sp.map (D.eval s)) Y (patch a 1))
    (h : (Sp.map (D.eval s)).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt (D.eval s))


/-- The compatibility required in `MarkedPlane.AffineSheet.inc` for the
cartesian fibre carrying the loop representatives. -/
theorem placed_fibre
    {Z : Node.Chart.Cuts.Product.Sheets F R (fun x : total U f => x.val.1) V (model a).sft loc}
    {P : H.Product (fun x : total U f => x.val.1) C.j V O}
    (L : Z.Placement P w s)
    (i : C((model a).sft.pt (D.seat (D.loc s)), total U f))
    (hi : ∀ q, (i q).val = (w.val.1, (model a).j.pt q.val))
    (inc : ∀ q h, Z.map ⟨i q, h⟩ = q.val)
    (k : C(F.fibre w.val.1, Y.ratPt))
    (coord : ∀ z, ((k z).val.evalΓ (b.hom.appTop.hom (ratio a 1 2)),
      (k z).val.evalΓ (b.hom.appTop.hom (ratio a 1 0))) = z.val) :
    ∀ z, ((incl a 1).an _).comp (b.an h) (k z) = L.slice.affine z := by
  intro z
  apply L.affine_of_map C.base i inc
  exact C.cartesian a b h i hi (H.sub (P.sub (Z.sub w))) (k z) z (coord z)

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.Completion
