import SectionConjecture.LogBound.PlaneAnchor.CentralPaths
import SectionConjecture.LogBound.PlaneAnchor.CollapsePeriod
import SectionConjecture.LogBound.PlaneAnchor.CollapseRegular

/-!
# Reading the raw period matrix from affine representatives

First use the two path readings on raw matrices. Only after proving
invertibility do we take a continuation and compare its fixed rational
collapse with the central panel. The adapted matrices are pointwise.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

open AlgebraicGeometry CategoryTheory Matrix MvPolynomial LimitWeight LinkFrame
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Cell PeriodBounds.FlagInterpolation

variable {H : Hall} {I : IncidenceSpread H}
  {o a B : Type} [Fintype B] [Fintype o] [Fintype a]
  [DecidableEq B] [DecidableEq o] [DecidableEq a]

local notation "G" => ((o ⊕ a) ⊕ Unit)
local notation "N" => (G ⊕ B ⊕ G)
local notation "φ" => algebraMap ℚ ℂ

/-- Data evaluated on the section, retaining the measured order of the
columns and the projective coordinates of the very same Z. -/
structure Face (I : IncidenceSpread H) (o a B : Type) [Fintype o] [Fintype a] [Fintype B] where
  eo : o → (SFT.base (Sp H.A) ⟶ I.O)
  ea : a → (SFT.base (Sp H.A) ⟶ I.A)
  view : ∀ s, I.Z.pt (H.seat (H.loc s)) → (PSpace (Fin 3)).pt ℂ
  f : H.Mark → FormPoly
  col : H.Mark → ((o ⊕ a) ⊕ Unit) ⊕ B ⊕ ((o ⊕ a) ⊕ Unit) → FormPoly
  node : H.Mark → ((o ⊕ a) ⊕ Unit) → Fin 2 → ℂ
  low : Finset (((o ⊕ a) ⊕ Unit) ⊕ B ⊕ ((o ⊕ a) ⊕ Unit))
  half : 2 * low.card = Fintype.card (((o ⊕ a) ⊕ Unit) ⊕ B ⊕ ((o ⊕ a) ⊕ Unit))

variable {M : I.Marked} {Y : I.Face o a B}

def Face.residue (Y : I.Face o a B) (s : H.Mark) (i : G) (v : N → ℂ) : ℂ :=
  eval (Y.node s i) (∑ k : N, MvPolynomial.C (v k) * Y.col s k)

/-- One matrix over the parameter algebra. Test the path integral on
representatives of each column, before using a limit matrix. -/
structure Assigned (M : I.Marked) (Y : I.Face o a B) (K : Matrix N M.c H.A) : Prop where
  vanish : ∀ s i k, Y.residue s i ((K.map (H.eval s)).col k) = 0
  lift : ∀ s v, (∀ i, Y.residue s i v = 0) → ∃ y, K.map (H.eval s) *ᵥ y = v
  regular : ∀ s v, K.map (H.eval s) *ᵥ v ∈ std (regularDegrees Y.low) 1 →
    (M.C₀.P s).val *ᵥ v ∈ (M.C₀.fiber s).F 1
  integral : ∀ s k, ∃ P Q D : FormPoly,
    (∑ l : N, MvPolynomial.C ((K.map (H.eval s)) l k) * Y.col s l) =
      P * pderiv 1 (Y.f s) - Q * pderiv 0 (Y.f s) + D * Y.f s ∧
    (∀ z : ℂ, eval ![z, 0] P = 0) ∧
    ∀ (p : G → ℤ) (A : Matrix N M.c ℚ)
      (paths : Paths (B := B) M Y.eo Y.ea s (Y.view s) p A) (t : B ⊕ G),
      (paths.ret t).integral P Q = (A.map φ *ᵥ (M.C₀.P s).val.col k) (.inr t)

/-- A raw affine reading is enough to prove invertibility. -/
theorem Assigned.raw {K : Matrix N M.c H.A} (h : Assigned M Y K) (s : H.Mark) (p : G → ℤ) (A : Matrix N M.c ℚ)
    (paths : Paths (B := B) M Y.eo Y.ea s (Y.view s) p A) (U : Matrix N N ℂ)
    (read : paths.Reads U (Y.f s) (Y.col s) (Y.node s)) :
    U * K.map (H.eval s) = A.map φ * (M.C₀.P s).val ∧ IsUnit U := by
  refine period_from_rows (Equiv.refl _) U A _ _ (Y.residue s)
    paths.inj paths.waist read.waist (h.vanish s) (h.lift s) ?_
  intro t k
  obtain ⟨P, Q, D, eq, line, path⟩ := h.integral s k
  exact (read.path _ P Q D eq line t).trans (path p A paths t)

end SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread
