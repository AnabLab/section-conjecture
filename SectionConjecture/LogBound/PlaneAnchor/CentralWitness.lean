import SectionConjecture.LogBound.PlaneAnchor.CentralComparison
import SectionConjecture.LogBound.PlaneAnchor.CollapseReading

/-!
# A signed path representative of a central column

Use an affine chart on the normalization and retain the equality with
the prescribed column of the reduced cone, including the boundary
cochain. Its period is tested along the actual projected return.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

open AlgebraicGeometry CategoryTheory Matrix MvPolynomial LimitWeight LinkFrame
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Cell SFT Geo Analytic PeriodBounds.FlagInterpolation
open SectionConjecture.LogBound.AbelianPanel.TwoMarks

variable {H : Hall} {I : IncidenceSpread H}
  {o a B : Type} [Fintype B] [Fintype o] [Fintype a]
  [DecidableEq B] [DecidableEq o] [DecidableEq a]

local notation "G" => ((o ⊕ a) ⊕ Unit)
local notation "N" => (G ⊕ B ⊕ G)
local notation "φ" => algebraMap ℚ ℂ

/-- The comparison uses two marks, possibly with the same image. The
integral on the affine part has no endpoint correction. -/
def Signed (M : I.Marked) (s : H.Mark) (k : M.c) (q : M.c → ℚ) (z : ℂ) : Prop :=
  ∃ (X : SchFT ℂ) (_ : Smooth X.π) (x : Option Unit → (SFT.base (Sp ℂ) ⟶ X))
    (V : Cell (SchFT H.A)) (f : V ⟶ Cell.cone I.cone) (g : Along (cell x) V (Sp.map (H.eval s)))
    (p : Route x (Sp.pt (RingHom.id ℂ))) (ω : X.AlgForms.E 1)
    (b : (markObj (Sp ℂ) (Option Unit)).AlgForms.E (1-1))
    (F : ℝ → X.pt (Sp.pt (RingHom.id ℂ))),
    (∀ l, q l = -reading f g p ℚ (M.m.b s l)) ∧
    PairFormCycle (i := 1) (markMap x) ω b ∧
    (cell x).fromN 1 (g.pullN 1 (pullN 1 f (M.D k))) =
      pullD 1 (toMarks x) (pairForm (markMap x) 1 ω b) ∧
    (let value := fun j => (asForm (RingHom.id ℂ) b).value
        (markPt (Sp.pt (RingHom.id ℂ)) (Option Unit) j)
     value (some ()) = value none) ∧
    SmoothOn F (Set.Icc 0 1) ∧ (∀ t : unitInterval, F t = p.symm t) ∧
    (∫ t in (0 : ℝ)..1, Analytic.Ext.eval (fun _ : Fin 1 => (1 : ℝ))
      ((asForm (RingHom.id ℂ) ω).eval F t)) = z

/-- The three tests use one fixed K and no prior mixed Hodge structure
on the degenerating plane. -/
theorem assigned_of_signed [Geo.Comparison] {M : I.Marked} {Y : I.Face o a B}
    (K : Matrix N M.c H.A)
    (vanish : ∀ s i k, Y.residue s i ((K.map (H.eval s)).col k) = 0)
    (lift : ∀ s v, (∀ i, Y.residue s i v = 0) → ∃ y, K.map (H.eval s) *ᵥ y = v)
    (regular : ∀ s v, K.map (H.eval s) *ᵥ v ∈ std (regularDegrees Y.low) 1 →
      (M.C₀.P s).val *ᵥ v ∈ (M.C₀.fiber s).F 1)
    (rep : ∀ s k, ∃ P Q D : FormPoly,
      (∑ l : N, MvPolynomial.C ((K.map (H.eval s)) l k) * Y.col s l) =
        P * pderiv 1 (Y.f s) - Q * pderiv 0 (Y.f s) + D * Y.f s ∧
      (∀ z : ℂ, eval ![z, 0] P = 0) ∧
      ∀ (p : G → ℤ) (A : Matrix N M.c ℚ)
        (paths : Paths (B := B) M Y.eo Y.ea s (Y.view s) p A) (t : B ⊕ G),
        Signed M s k (A (.inr t)) ((paths.ret t).integral P Q)) :
    Assigned M Y K := by
  refine ⟨vanish, lift, regular, fun s k => ?_⟩
  obtain ⟨P, Q, D, h, h₀, hrep⟩ := rep s k
  refine ⟨P, Q, D, h, h₀, fun p A paths t => ?_⟩
  obtain ⟨X, smooth, x, V, f, g, r, ω, b, F, row, cycle, cls, hb, hf, path, val⟩ :=
    hrep p A paths t
  exact val.symm.trans (M.central.row_integral s f g r A (.inr t) row k ω b cycle cls hb
    F hf path).symm

end SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread
