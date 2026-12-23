import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import SectionConjecture.LogBound.Kummer.Action
import SectionConjecture.LogBound.Markings.Labels

/-!
# The generic marking of Proposition 12.1

Start at a specified division, such as the canonical small one.
Mark a full basis and a primitive root, and keep track of precisely
which automorphisms agree on these data.
-/

open SAV

namespace SectionConjecture.LogBound.Marking

noncomputable section

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {A : AbVar F} {L : IntermediateField F K} {h n : ℕ}

/-- Full marking over the arithmetic graph field L. -/
structure Generic (A : AbVar F) (L : IntermediateField F K) (h n : ℕ) where
  P : A.Point L
  r : A.Point K
  division : n • r = A.map L.val P
  b : Basis h n (A.Point K)
  ζ : K
  primitive : IsPrimitiveRoot ζ n

namespace Generic

variable [NeZero n]

theorem exists_for [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed K]
    {a : ℕ} (ha : topologicalKrullDim A.sch.left = (a : WithBot ℕ∞))
    (P : A.Point L) (r : A.Point K) (hr : n • r = A.map L.val P) :
    ∃ D : Generic A L (2 * a) n, D.P = P ∧ D.r = r := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨b⟩ := Basis.exists_for A K ha (NeZero.pos n)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  exact ⟨⟨P, r, hr, b, ζ, hζ⟩, rfl, rfl⟩

variable (D : Generic A L h n)

def frame : Frame h n (Kummer.action A L) where
  r := D.r
  b := D.b
  fixed g := by rw [D.division, Kummer.action_base]

/-- Cyclotomic component of the marking. -/
def character : L.fixingSubgroup →* (ZMod n)ˣ :=
  (D.primitive.autToPow F).comp L.fixingSubgroup.subtype

theorem char_eq (g g' : L.fixingSubgroup) :
    D.character g = D.character g' ↔ g.val D.ζ = g'.val D.ζ := by
  have he (s : L.fixingSubgroup) :
      D.ζ ^ (D.character s : ZMod n).val = s.val D.ζ := D.primitive.autToPow_spec F _
  rw [← he, ← he]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  exact Units.ext (ZMod.val_injective n
    (D.primitive.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h))

/-- Finite group labeling the split lifts of the component. -/
abbrev H := D.frame.group D.character

/-- The conjugate by g⁻¹ labels a lift. -/
def label : L.fixingSubgroup →* D.H := D.frame.label D.character

theorem onto : Function.Surjective D.label := D.frame.onto _

theorem label_eq (g g' : L.fixingSubgroup) :
    D.label g = D.label g' ↔
      (A.map g.val.toAlgHom D.r = A.map g'.val.toAlgHom D.r ∧
        ∀ z, A.map g.val.toAlgHom (D.b.map z) = A.map g'.val.toAlgHom (D.b.map z)) ∧
      g.val D.ζ = g'.val D.ζ := by
  rw [label, D.frame.label_eq, D.char_eq]
  rfl

theorem record (g : L.fixingSubgroup) :
    A.map g.val.symm.toAlgHom D.r =
      D.r + A.map g.val.symm.toAlgHom (D.b.map (D.label g • 0)) :=
  D.frame.record _ g

theorem attainable (z : Records h n) (g : L.fixingSubgroup)
    (hg : A.map g.val.toAlgHom D.r = D.r + D.b.map z)
    (hb : ∀ w, A.map g.val.toAlgHom (D.b.map w) = D.b.map w) :
    z ∈ MulAction.orbit D.H (0 : Records h n) :=
  D.frame.attainable _ z g hg hb

end Generic

end
end SectionConjecture.LogBound.Marking
