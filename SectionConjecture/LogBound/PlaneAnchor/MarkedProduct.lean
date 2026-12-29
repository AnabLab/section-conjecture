import SectionConjecture.LogBound.PlaneAnchor.MarkedSheets
import SectionConjecture.LogBound.PlaneAnchor.SmallerSheets
import SectionConjecture.LogBound.PlaneAnchor.SheetTurns
import SectionConjecture.LogBound.PlaneAnchor.TotalAffine

/-!
# The punctured product at the prescribed marks of the pencil

For trperiod, Lemma `lem:gen`, C2.12–15. The paths, turns and all
individual placements use one inverse to the family on the punctured
chart. The inclusion on each fibre is the one on the projective plane.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry Filter Topology MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)
open Node Chart.Cuts.Product
open SectionConjecture.LogBound.PlaneAnchor.Transport

variable {d : ℕ} {ι : Type} [Fintype ι] {k : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ k] {J : AffineChart k} {z : ι → J.A}
    {f : MvPolynomial (Option (Terms d)) J.A} (L : PlaneChart J z f)
    (a b : Terms d → J.A) {a' : Terms d → L.star.U.H.A}
    (q : SFT.Cart (Sp.map L.star.loc.ψ) (model a').sft (model (pencil L a b)).sft)

variable {E O n : Type} [Finite E] [TopologicalSpace O]
    [TopologicalSpace (Option E)] [DiscreteTopology (Option E)]
    (e : (ι → ℂ) → J.H.Pt) {x : ι → ℂ} {g : Terms d → ℂ}
    {A : Option E → Node.Chart (ι → ℂ) (Terms d → ℂ)}
    {u v c : Option E → ℂ} {U V K : Set ((ι → ℂ) × (Terms d → ℂ) × ℂ)} {r : ℝ}
    {N : n → ((ι → ℂ) × (Terms d → ℂ) × ℂ) × ℂ × ℂ → ℂ}

local notation "F" => (analyticPencil (fun s => Sol.toRingHom (e s)) a b)
local notation "coeff" => (localForm (fun s => Sol.toRingHom (e s)) a b)


set_option maxHeartbeats 400000 in
/-- The initial point is free. Every marked lift can be reached from it,
and the same exterior transports the chosen necks around a full turn. -/
theorem marked_product [TracePurity] [Smooth (model a').sft.π]
    [GeometricallyConnected (model a').sft.π]
    (dim : ∀ t, (model a').sft.π.rdim t = 1)
    (image : ∀ t : (model a').X.pt ℂ,
      (model (pencil L a b)).j.pt (q.hom.pt t) = (model a').j.pt t)
    {H : Chart.Cuts F A U K r u v} (C : Completion F U coeff)
    (P : H.Product (fun y : total U coeff => y.val.1) C.j V O)
    (D : ∀ i, Reading (A i) x g N (u i) (v i) (c i))
    (m : ((ι → ℂ) × (Terms d → ℂ) × ℂ) → ℂ → L.star.U.H.Mark)
    (hm : L.LogSheet e x g m)
    (hv : V ∈ 𝓝 (x, g, (0 : ℂ))) (he : Continuous fun y : V => e y.val.1)
    (ok : ∀ y : V, eval₂ (e y.val.1).toRingHom (splice y.val.2.1 y.val.2.2) f ≠ 0)
    (log : ∀ i, ContinuousOn (D i).log V)
    (valid : ∀ y ∈ V, ∀ t, Puiseux.q t = y.2.2 → ∀ i, Nonempty ((D i).Realization F y t)) :
    ∃ B ∈ 𝓝 (x, g, (0 : ℂ)), ∃ h : B ⊆ V,
      let T := P.smaller h
      let W := sheetDomain B
      let s := fun w : ↥W => m w.val.1 w.val.2
      ∃ (loc : C(↥W, L.star.U.H.Pt))
        (Z' : Node.Chart.Cuts.Product.Sheets F D (fun y : total U coeff => y.val.1) B
          (model a').sft loc) (w₀ : ↥W),
        (∀ w, ∃ α : Path w₀ w, ∃ δ : Path (s w₀) (s w),
          ∀ t, L.star.U.H.loc (δ t) = loc (α t)) ∧
        (∀ w, Nonempty (Z'.Placement T w (s w))) ∧
        (∀ w, ∃ i :
          C((model a').sft.pt (L.star.U.H.seat (L.star.U.H.loc (s w))), total U coeff),
          (∀ y, (i y).val = (w.val.1, (model a').j.pt y.val)) ∧
          ∀ y h, Z'.map ⟨i y, h⟩ = y.val) ∧
        ∀ᶠ y in 𝓝 (x, g, (0 : ℂ)), ∀ t, Puiseux.q t = y.2.2 →
          ∃ hw : (y, t) ∈ W, Z'.TurnAt T ⟨(y, t), hw⟩ (m y t) (m y (t + 1)) := by
  obtain ⟨B, hb, sub, -, ⟨w₀⟩, covers, routes⟩ := hm.routes hv
  have l (i) : Continuous fun w : ↥(sheetDomain B) => (D i).log w.val.1 :=
    (log i).comp_continuous continuous_subtype_val.fst fun w => sub w.property.1
  obtain ⟨loc, Y, coord, embed⟩ := marked_sheets e L a b D q
    (V := B) (U := U) (he.comp (continuous_inclusion sub)) (fun y => ok (Set.inclusion sub y))
    (sub.trans (P.sub.trans H.sub))
    (fun w => valid _ (sub w.property.1) _ w.property.2) l
  obtain ⟨mark, path⟩ := routes loc coord
  refine ⟨B, hb, sub, loc, Y, w₀, path w₀, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨i, hi, range, -, inc⟩ := embed w _ (mark w)
    exact Node.Chart.Cuts.Product.Sheets.Placement.of_embedding
      dim C.embed.injective C.base i hi range inc
  · intro w
    obtain ⟨i, -, -, h, inc⟩ := embed w _ (mark w)
    exact ⟨i, fun y => (h y).trans (congrArg (Prod.mk w.val.1) (image y.val)), inc⟩
  · exact L.sheet_turns (s := m) (b := e) (G' := id) (model a').sft
      (P.smaller sub) C.base Y hb coord mark covers

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
