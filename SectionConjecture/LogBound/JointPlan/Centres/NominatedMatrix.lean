import SectionConjecture.LogBound.JointPlan.Centres.NominatedGraph

/-!
# The nominated view of an arithmetic matrix

For #2720, trmark 7–31. Use a single unit on the adjusted lattice and
on the complete output. In the first chart the raw coordinates are the
given ones. In the second they are obtained by the actual input matrix
and this unit. The readings require no choices of equivariant lifts.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.Restriction

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet
open MarkedWires ShortTranslations PadicSchanuel NominatedFrames

open Matrix

variable {J : Type} [Fintype J] [DecidableEq J] {k : Type} [CommRing k]

/-- The finite arithmetic matrix followed by the common Tate factor. -/
def twistMatrix (c : kˣ) (M : GL J k) : AddAut (J → k) :=
  (GeneralLinearGroup.toLin M).toLinearEquiv.toAddEquiv.trans
    (LinearEquiv.smulOfUnit (R := k) (M := J → k) c).toAddEquiv

theorem twistMatrix_apply (c : kˣ) (M : GL J k) (x : J → k) :
    twistMatrix c M x = c.val • (M.val *ᵥ x) := rfl

/-- The finite action of an integral matrix at exactly this band. -/
def bandMatrix (K : Region) (c : (Word K)ˣ) (M : GL J ℤ_[2]) : AddAut (Columns J K) :=
  twistMatrix c (GeneralLinearGroup.map (PadicInt.toZModPow K.len) M)

theorem bandMatrix_apply (K : Region) (c : (Word K)ˣ) (M : GL J ℤ_[2]) (x : Columns J K) :
    bandMatrix K c M x = c.val • opP K M.val x := by
  rw [opP_eq, op_apply]
  rfl

namespace Basis

variable {W : FI} {h d R : ℕ} {u : Restriction W h d R}
    (b : u.Basis) (K : Region) (t : u.Basis) (I X O : FI)
    {S : Polylogarithm.Shape} {A L : Type} [AddCommGroup A] [Field L]
    {Y : A} {y : S.Q → Lˣ}

set_option maxHeartbeats 400000 in
/-- An untwisted comparison on the integral matrices, and the two
twisted output laws, suffice to identify the nominated presentation. -/
theorem view_of_matrices {U : Type} (E : Coeff h d R ≃ U × S.Pin)
    (M : GL W.α ℤ_[2]) (T : GL (Request h d ⊕ Coeff h d R) ℤ_[2])
    (m n : PathCoordinates.Mark h (2 ^ K.len) Y)
    (a c : TorusActions.Endpoint (2 ^ K.len) y)
    (graph : ∀ x z, t.readsAt K (opP K M.val x) (opP K T.val z) ↔ b.readsAt K x z)
    (poly : ∀ z : Columns (Request h d ⊕ Coeff h d R) K,
      (a.ratio c).val ^ S.D • fromMonomial (Word K) h d
        (fun j => (opP K T.val z) (.inl j)) =
      (m.frame n (a.ratio c) S.D).act d (fromMonomial (Word K) h d (fun j => z (.inl j))))
    (coeff : ∀ z : Columns (Request h d ⊕ Coeff h d R) K,
      TorusActions.copies S E a c (fun j => z (.inr j)) =
        (a.ratio c).val ^ S.D • (fun j => (opP K T.val z) (.inr j))) :
    t.ingress K I X O (n.frame n 1 0) =
      view (S := S) (Y := Y) (y := y) E (b.ingress K I X O (m.frame m 1 0)) ⟨AddEquiv.refl _, m, a⟩
        ⟨bandMatrix K (a.ratio c ^ S.D) M, n, c⟩ := by
  let χ := a.ratio c ^ S.D
  let r : Chart (systems W h d R I X O) K h S Y y := ⟨AddEquiv.refl _, m, a⟩
  let s : Chart (systems W h d R I X O) K h S Y y := ⟨bandMatrix K χ M, n, c⟩
  refine b.view_of_graph K t (I := I) (X := X) (O := O) (S := S) (Y := Y) (y := y)
    E r s (bandMatrix K χ T) (bandMatrix K χ T).surjective ?_ ?_ ?_
  · intro x z
    change t.readsAt K (bandMatrix K χ M x) (bandMatrix K χ T z) ↔ _
    rw [bandMatrix_apply, bandMatrix_apply, twist_read]
    exact graph x z
  · intro z
    rw [bandMatrix_apply]
    change fromMonomial (Word K) h d (χ.val • (fun j => (opP K T.val z) (.inl j))) = _
    rw [map_smul, show χ.val = (a.ratio c).val ^ S.D from rfl]
    exact poly z
  · intro z
    rw [bandMatrix_apply, show χ.val = (a.ratio c).val ^ S.D from rfl]
    exact (coeff z).symm

end Basis
end SectionConjecture.LogBound.JointPlan.Centres.Restriction
