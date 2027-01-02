import SectionConjecture.LogBound.PlaneAnchor.MeasuredRim
import SectionConjecture.LogBound.PlaneAnchor.PieceMotion
import SectionConjecture.LogBound.PlaneAnchor.SweptReturn

/-!
# Projecting a measured block to the complete pencil

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. On a fixed marked
fibre the same affine chart evaluates all the blocks. Projection to the
complete curve preserves their readings. The normalized projective
coordinates identify the projected paths with those in the sweep.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest.MarkedPlane

open AlgebraicGeometry MvPolynomial Filter
open OAI.NumberTheory.Transcendence Geo Betti PeriodBounds MarkedSystems
open PlaneAnchor Node

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n] (P : MarkedPlane H n) (s : H.Mark)
    {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Pencil S G} {p : S} {t : ℂ} {B : n → (S × G × ℂ) × ℂ × ℂ → ℂ}

set_option maxHeartbeats 400000 in
/-- Evaluate each nonempty closed block on one Cartesian chart. The
vertices in the affine chain project to the original complete fibre. -/
theorem block_sheet {f : MvPolynomial (Fin 2) H.A} (pres : P.Presentation f)
    (g : n → MvPolynomial (Fin 2) H.A) (hg : ∀ j, P.A j = planeEval P.V P.x P.y (g j))
    (he : ∀ z : ℂ × ℂ, F.equation ((p,0,t), z) = eval₂ (H.eval s) ![z.1, z.2] f)
    (hb : ∀ j (z : ℂ × ℂ), B j ((p,0,t), z) = eval₂ (H.eval s) ![z.1, z.2] (g j))
    (hd : ∀ z : F.fibre (p,0,t), DifferentiableAt ℂ F.equation ((p,0,t), z.val)) :
    ∃ e : F.fibre (p,0,t) ≃ₜ (P.loops s).Y.ratPt,
      (∀ z, (P.atFibre s P.x (e z), P.atFibre s P.y (e z)) = z.val) ∧
      ∀ (E : PeriodBlock n (0 : ℂ) id (0 : ℂ)) (τ : ℂ) {x : F.fibre (p,0,t)} (δ : Path x x),
        0 < E.size → ReadsBlock F p B E t τ δ →
        P.ReadsLoop s E t τ (δ.map ((P.toFull s).comp ⟨e, e.continuous⟩).continuous) := by
  have := pres.aff
  have emb := plane_embedding P.V P.x P.y pres.gen
  have image (z : ℂ × ℂ) : z ∈ F.fibre (p,0,t) ↔
      ∃ w : P.V.pt (Sp.pt (H.eval s)), w.val.evalΓ P.x = z.1 ∧ w.val.evalΓ P.y = z.2 := by
    change F.equation ((p,0,t), z) = 0 ↔ _
    rw [he]
    simpa only [Sp.toRingHom_pt] using
      plane_solutions P.V P.x P.y f pres.gen pres.ker (Sp.pt (H.eval s)) z.1 z.2
  obtain ⟨e, ev⟩ := P.sheet_evaluation (s := s) (F := F) (t := (p,0,t)) (B := B)
    (P.cart s) (P.loops s).h emb image f g pres.xdir pres.ydir hg
    (fun z => plane_partials (H.eval s) f (hd z) (Eventually.of_forall he))
    (fun z j => hb j z.val)
  refine ⟨e, ev.coords, ?_⟩
  intro E τ x δ pos read
  let b := (P.cart s).hom.appTop.hom
  obtain ⟨leg⟩ := read (P.loops s).Y (b P.x) (b P.y) (b P.p) (b P.q)
    (fun j => b (P.A j)) ⟨e, e.continuous⟩ ev _ (P.toFull s)
  exact leg.component pos rfl

end SectionConjecture.LogBound.PlaneTest.MarkedPlane

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily

open AlgebraicGeometry MvPolynomial PlaneTest
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent

variable [Current] {J : Hall} {d : ℕ} {ι K : Type} [Finite ι] [CommRing K]
    {Z : SchFT J.A} {p : K →+* J.A} {a : Terms d → K}
    {z : ι → J.A} {b : Terms d → J.A}
    {q : SFT.Cart (Sp.map p) Z (model a).sft} (L : PencilFamily z b q)

local instance : IsNoetherianRing L.P.star.U.H.A :=
  Algebra.FiniteType.isNoetherianRing L.P.star.U.H.E L.P.star.U.H.A

variable (hd : 3 ≤ d) {n : Type} [Fintype n] [DecidableEq n]
    (m : Marking L.P.star.U.H n (Cell.single (model L.coeffsAt).sft) 1)
    (lat : m.Lattice) (u : L.Adjoints hd m) (s : L.P.star.U.H.Mark)
    {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Node.Pencil S G} {p₀ : S} {t : ℂ} {B : n → (S × G × ℂ) × ℂ × ℂ → ℂ}

set_option maxHeartbeats 400000 in
/-- One projection works for all the loops on this fibre. It preserves the
normalized coordinates and carries every closed block to the corresponding
chain reading in the complete fibre. -/
theorem reads_block
    (he : ∀ z : ℂ × ℂ, F.equation ((p₀,0,t), z) =
      eval₂ (L.P.star.U.H.eval s) ![z.1, z.2] (affineEquation L.coeffsAt))
    (hb : ∀ j (z : ℂ × ℂ), B j ((p₀,0,t), z) =
      eval₂ (L.P.star.U.H.eval s) ![z.1, z.2]
        (MvPolynomial.map L.P.star.loc.ψ (L.numerator hd m u j)))
    (hdiff : ∀ z : F.fibre (p₀,0,t), DifferentiableAt ℂ F.equation ((p₀,0,t), z.val)) :
    ∃ k : C(F.fibre (p₀,0,t), (model L.coeffsAt).sft.pt (Sp.pt (L.P.star.U.H.eval s))),
      (∀ w, PSpace.Rep ((model L.coeffsAt).incl (k w)) ![w.val.2, 1, w.val.1]) ∧
      ∀ (E : PeriodBlock n (0 : ℂ) id (0 : ℂ)) (τ : ℂ) {x : F.fibre (p₀,0,t)} (δ : Path x x),
        0 < E.size → Node.ReadsBlock F p₀ B E t τ δ →
        (L.measured hd m lat u).ReadsLoop s E t τ (δ.map k.continuous) := by
  let P := L.measured hd m lat u
  obtain ⟨e, coords, read⟩ := P.block_sheet s (F := F) (p := p₀) (t := t) (B := B)
    (L.presentation hd m lat u)
    (fun j => MvPolynomial.map L.P.star.loc.ψ (L.numerator hd m u j))
    (L.measured_A hd m lat u) he hb hdiff
  let k : C(F.fibre (p₀,0,t), (model L.coeffsAt).sft.pt (Sp.pt (L.P.star.U.H.eval s))) :=
    (P.toFull s).comp ⟨e, e.continuous⟩
  have rep (w : F.fibre (p₀,0,t)) :
      PSpace.Rep ((model L.coeffsAt).incl (k w)) ![w.val.2, 1, w.val.1] := by
    let h : (patch L.coeffsAt 1).pt (Sp.pt (L.P.star.U.H.eval s)) :=
      (P.cart s).an (P.loops s).h (e w)
    have hx : h.val.evalΓ (ratio L.coeffsAt 1 2) = w.val.1 := congrArg Prod.fst (coords w)
    have hy : h.val.evalΓ (ratio L.coeffsAt 1 0) = w.val.2 := congrArg Prod.snd (coords w)
    have hr := patch_rep (a := L.coeffsAt) (χ := L.P.star.U.H.eval s) h
    rw [hx, hy] at hr
    exact hr
  exact ⟨k, rep, read⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily
