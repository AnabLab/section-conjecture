import SectionConjecture.LogBound.TapCharts.Extra
import SectionConjecture.LogBound.JointFlags.Labels

/-!
# Putting the Taylor modes into a common fibre

Section 21, Lemma 21.5. Both profiles use the same uniform
readout. Absorb the Taylor register into the unused coordinates
without any change in the copy rate.
-/

namespace SectionConjecture.LogBound.TapDistances

noncomputable section
open OAI.NumberTheory.Transcendence
open Schanuel.Presentation JointFlags
open scoped Classical

variable {ι : Type} {X : Reg ι} {A : Type} [AddCommGroup A] {J : ι → Type}

/-- The joint alphabet splits as the character string and an
unused register. Only the former needs a bound on its size. -/
theorem fibres (Z : Reg ι) (read : ∀ i, X i → Labels A (J i))
    (h : ∀ i, ∃ (B : Type) (f : X i ≃ Labels A (J i) × B),
      ∀ x, (f x).1 = read i x) :
    ∃ (B : Reg ι) (f : ∀ i, X.prod Z i ≃ Labels A (J i) × B i),
      ∀ i x, (f i x).1 = read i x.1 := by
  choose D e he using h
  have hD (i : ι) : Nonempty (D i) := (inferInstance : Nonempty (X i)).map
    (fun x => (e i x).2)
  let fin (i : ι) : Fintype (D i) := by
    have : Finite (D i) := Finite.of_surjective (fun x => (e i x).2)
      (fun y => ⟨(e i).symm (0,y), by simp⟩)
    exact Fintype.ofFinite _
  refine ⟨(Reg.mkOf D).prod Z, fun i =>
    ((e i).prodCongr (Equiv.refl (Z i))).trans (Equiv.prodAssoc ..), ?_⟩
  exact fun i x => he i x.1

end
end SectionConjecture.LogBound.TapDistances
