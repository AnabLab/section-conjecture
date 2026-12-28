import SectionConjecture.LogBound.PlaneAnchor.CentralForms

/-!
# The central de Rham comparison for the labelled pencil

Prefix II of #3672. Choose one denominator on the base of the pointed
projection. On every allowed restriction the kernel of the non-tree
residues maps onto the reduced incidence cohomology. The inverse
matrix gives the central inclusion before choosing the return paths.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory Matrix MvPolynomial Module PlaneEquation PlaneTest
open OAI.NumberTheory.Transcendence Cell PeriodBounds MarkedSystems GeometricFamilies Geo
open IncidenceSpread PeriodBounds.FlagInterpolation LimitWeight

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
  {d : ℕ} {W : S.Source d}

namespace PlaneSpread.Source

/-- Keep the affine chart and the basis of the simultaneous kernel
through the same restriction. No periods or pinches are inputs. -/
def Prepared (r : W.Restriction J) : Prop :=
  ∀ {B : Type} [Fintype B] [DecidableEq B] [DecidableEq S.o] [DecidableEq S.a]
    (e : Rows S B ≃ FrameLabels d),
    ∃ (_ : AffinePart (r.face e)) (κ : Type) (_fin : Fintype κ), Nonempty (Numerators (r.face e) κ)

/-- Spread the finite chart and the kernel with its low subspace.
Use the joining-line count including the tree attachment, then the
Jacobian ideal at the ordinary double points. Split the residue
matrix and the projection to high coordinates at the generic point.
Clear the denominators of the two splittings and of the polynomial
identities before the final restriction. -/
theorem prepare (W : S.Source d) (gen : Function.Injective (H.eval s₀)) :
    ∃ a : H.A, H.eval s₀ a ≠ 0 ∧
      ∀ {J : Hall} (r : W.Restriction J), IsUnit (r.p.ψ a) → Prepared r := by
  sorry

variable (r : W.Restriction J) {B : Type} [Fintype B] [DecidableEq B]
  [DecidableEq S.o] [DecidableEq S.a] (e : Rows S B ≃ FrameLabels d)
  (M : r.I.Marked) (U : AffinePart (r.face e)) {κ : Type} [Fintype κ]
  (Z : Numerators (r.face e) κ)

/-- Extend the forms to the proper curve by the second plane chart.
On the low columns the extension is regular with zero boundary,
so it represents F¹. On the other columns lift the underlying
class and correct its restriction by the connecting homomorphism
from the unchanged marked source. -/
theorem realize [Geo.Comparison] :
    ∃ T : Matrix M.c κ J.A, Realizes M U Z T := by
  sorry

/-- Reserved: oai-miner. An exact affine form yields a primitive with
equal values on the two branches of each self-node, and a common
value at every attachment. Extend it constantly to the line and
descend through the finite plane projection by the first jet test.
The tangent derivative of the descended polynomial is the numerator
modulo the plane equation, so adjoint independence kills the vector. -/
theorem independent [Geo.Comparison] (T : Matrix M.c κ J.A)
    (h : Realizes M U Z T) (s : J.Mark) :
    Function.Injective (T.map (J.eval s)).mulVec := by
  sorry

end PlaneSpread.Source

namespace IncidenceSpread

variable {I : IncidenceSpread H} {o a B : Type} [Fintype B] [Fintype o] [Fintype a]
  [DecidableEq B] [DecidableEq o] [DecidableEq a]
  {Y : I.Face o a B} {M : I.Marked} {U : AffinePart Y} {κ : Type} [Fintype κ]
  {Z : Numerators Y κ} {T : Matrix M.c κ H.A}

local notation "G" => ((o ⊕ a) ⊕ Unit)
local notation "N" => (G ⊕ B ⊕ G)

/-- The rank condition follows from one system of geometric paths.
Only the rational collapse and the central monodromy enter here. -/
theorem Paths.size {s : H.Mark} {p : G → ℤ} {A : Matrix N M.c ℚ}
    {eo : o → (SFT.base (Sp H.A) ⟶ I.O)} {ea : a → (SFT.base (Sp H.A) ⟶ I.A)}
    {view : I.Z.pt (H.seat (H.loc s)) → (PSpace (Fin 3)).pt ℂ}
    (paths : Paths (B := B) M eo ea s view p A) :
    Fintype.card N = Fintype.card M.c + Fintype.card G := by
  have hi : Function.Injective A.mulVecLin := paths.inj
  have hn := (Smoothing.logRows_spec (J := B) p).2.1
  unfold Matrix.rank at hn
  have h := (Smoothing.logRows B p).mulVecLin.finrank_range_add_finrank_ker
  rw [hn, ← paths.exactRows, LinearMap.finrank_range_of_inj hi, Module.finrank_pi,
    Module.finrank_pi] at h
  exact h.symm.trans (Nat.add_comm _ _)

/-- Invert the coordinate matrix on the Hall. The residue bound forces
the matrix square. Test its determinant on all complex marks. Recombine
the affine representatives by the inverse and use the adapted basis
property for F¹. -/
theorem reindex_columns (h : Realizes M U Z T)
    (inj : ∀ s, Function.Injective (T.map (H.eval s)).mulVec)
    (size : Fintype.card N = Fintype.card M.c + Fintype.card G) :
    ∃ K : Matrix N M.c H.A,
      (∀ s i k, Y.residue s i ((K.map (H.eval s)).col k) = 0) ∧
      (∀ s v, (∀ i, Y.residue s i v = 0) → ∃ y, K.map (H.eval s) *ᵥ y = v) ∧
      (∀ s v, K.map (H.eval s) *ᵥ v ∈ std (regularDegrees Y.low) 1 →
        (M.C₀.P s).val *ᵥ v ∈ (M.C₀.fiber s).F 1) ∧
      ∀ k, ∃ P Q D : MvPolynomial (Fin 2) H.A, U.Represents P Q (M.D k) ∧
        ∀ s, (∑ l : N, MvPolynomial.C ((K.map (H.eval s)) l k) * Y.col s l) =
          MvPolynomial.map (H.eval s) P * pderiv 1 (Y.f s) -
          MvPolynomial.map (H.eval s) Q * pderiv 0 (Y.f s) +
          MvPolynomial.map (H.eval s) D * Y.f s ∧
          ∀ z : ℂ, eval ![z, 0] (MvPolynomial.map (H.eval s) P) = 0 := by
  sorry

/-- Pull back along the same two marked points on the affine open.
Use the component, self-node and joining versions of the row formula.
Identify the specialized one-form on the reversed path in the two
affine coordinates, using equality in the interior for the derivatives.
Only the cochain with the zero boundary is used in this comparison. -/
theorem represent_signed [Geo.Comparison] {P Q : MvPolynomial (Fin 2) H.A} {k : M.c}
    (h : U.Represents P Q (M.D k)) (s : H.Mark)
    (p : G → ℤ) (A : Matrix N M.c ℚ)
    (paths : Paths (B := B) M Y.eo Y.ea s (Y.view s) p A) (t : B ⊕ G) :
    Signed M s k (A (.inr t)) ((paths.ret t).integral
      (MvPolynomial.map (H.eval s) P) (MvPolynomial.map (H.eval s) Q)) := by
  sorry

end IncidenceSpread

namespace PlaneSpread.Source

/-- Common reduction for the inclusion. Apply Assigned.continued once
the geometric readings on the time-zero face have been identified. -/
theorem central_columns [Geo.Comparison] (W : S.Source d)
    (gen : Function.Injective (H.eval s₀)) :
    ∃ a : H.A, H.eval s₀ a ≠ 0 ∧
      ∀ {J : Hall} (r : W.Restriction J), IsUnit (r.p.ψ a) →
      ∀ {B : Type} [Fintype B] [DecidableEq B] [DecidableEq S.o] [DecidableEq S.a]
        (e : Rows S B ≃ FrameLabels d) (M : r.I.Marked),
        Fintype.card (Rows S B) = Fintype.card M.c + Fintype.card ((S.o ⊕ S.a) ⊕ Unit) →
        ∃ K : Matrix (Rows S B) M.c J.A, Assigned M (r.face e) K := by
  obtain ⟨a, ne, prep⟩ := prepare W gen
  refine ⟨a, ne, ?_⟩
  intro J r ha B _ _ _ _ e M size
  obtain ⟨U, κ, fin, ⟨Z⟩⟩ := prep r ha e
  obtain ⟨T, ht⟩ := realize r e M U Z
  obtain ⟨K, van, span, reg, reps⟩ :=
    reindex_columns ht (independent r e M U Z T ht) size
  refine ⟨K, assigned_of_signed K van span reg ?_⟩
  intro s k
  obtain ⟨P, Q, D, repr, eq⟩ := reps k
  exact ⟨_, _, _, (eq s).1, (eq s).2, represent_signed repr s⟩

end PlaneSpread.Source
end SectionConjecture.LogBound.PlaneAnchor.Relative
