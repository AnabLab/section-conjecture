import SectionConjecture.LogBound.JointFlags.Labels
import SectionConjecture.LogBound.RaySizes.Levels
import SectionConjecture.LogBound.TapChanges.Link
import SectionConjecture.LogBound.RegisterMatch.Dual

/-!
# An indexed family of flags on the same hub

Section 16 and [S, cloud-templates]. Use the actual partitions as
the indices of the reference points. External digit names disappear
on the quotient.
-/

namespace SectionConjecture.LogBound.TapCoordinates

noncomputable section
open Flags RaySizes JointFlags
open scoped Classical

variable {A B X J : Type} [AddCommGroup A] [AddCommGroup B]
  [Finite A] [Fintype J] {cap : ℕ}


/-- At a single site keep one copy of the specified quotient
for each replica. -/
def flag (x : X → Labels A J) (v : Sites A cap) (a : ℝ) (u : Fin (cap+1) → ℝ) :
    Taps.Flag X where
  J := Fin (cap+1)
  Q i := J → Quotient (v i)
  fin _ := Fintype.ofFinite _
  π _ y j := Quotient.mk _ (x y j)
  base := a
  site := u

/-- A change of digit names carrying the indicated kernels. -/
def Matches (f : AddChar B ℂ ≃ AddChar A ℂ)
    (U : AddSubgroup B) (V : AddSubgroup A) : Prop :=
  ∀ x y, x - y ∈ ann U ↔ f x - f y ∈ ann V

omit [Finite A] in
/-- The partition of one replica is the restriction to the
actual subgroup, up to a bijection of quotient labels. -/
theorem quotient [Finite B] {f : AddChar B ℂ ≃ AddChar A ℂ}
    {U : AddSubgroup B} {V : AddSubgroup A} (h : Matches f U V) :
    ∃ e : AddChar U ℂ ≃ Quotient (Setoid.ker (QuotientAddGroup.mk' (ann V))),
      ∀ x : AddChar B ℂ, e (RegisterMatch.pull U.subtype x) = Quotient.mk _ (f x) := by
  let p := RegisterMatch.pull U.subtype
  let q := Setoid.quotientKerEquivOfSurjective p (RegisterMatch.full _ U.subtype_injective)
  have he (x y : AddChar B ℂ) : p x = p y ↔
      QuotientAddGroup.mk' (ann V) (f x) = QuotientAddGroup.mk' (ann V) (f y) := by
    have hr := restrict_eq U (fun _ : Unit => x) (fun _ : Unit => y)
    rw [funext_iff] at hr
    change (∀ _ : Unit, p x = p y) ↔ ∀ _ : Unit, x - y ∈ ann U at hr
    simp only [forall_const] at hr
    exact hr.trans ((h x y).trans QuotientAddGroup.eq_iff_sub_mem.symm)
  refine ⟨q.symm.trans (Quotient.congr f he), fun x => ?_⟩
  change Quotient.congr f he (q.symm (q (Quotient.mk _ x))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- At every replica restrict on the original side and take a
quotient of the relabelled character on the new side. -/
theorem restrictions [Fintype X] [Nonempty X] [Finite B]
    (x : X → Labels B J) (f : AddChar B ℂ ≃ AddChar A ℂ)
    (U : Chain B) (V : Chain A) (a : ℝ) (u : Fin (cap+1) → ℝ)
    (h : ∀ i : Fin (cap+1), Matches f (U i) (V i)) :
    let F := @Taps.Flag.mk X (Fin (cap+1)) inferInstance (fun i => Labels (U i) J)
      (fun _ => Fintype.ofFinite _) inferInstance (fun i y => restrict (U i) (x y)) a u
    let G := flag (fun y j => f (x y j)) (levels V cap) a u
    TapChanges.Link F G (Equiv.refl X) := by
  intro F G
  refine @TapChanges.levels X _ _ (Equiv.refl X) (Fin (cap+1)) _
    F.Q G.Q F.fin G.fin F.ne G.ne F.π G.π a u fun i => ?_
  obtain ⟨q, hq⟩ := quotient (h i)
  exact ⟨Equiv.piCongrRight (fun _ : J => q), fun y => funext fun j => hq (x y j)⟩

end
end SectionConjecture.LogBound.TapCoordinates
