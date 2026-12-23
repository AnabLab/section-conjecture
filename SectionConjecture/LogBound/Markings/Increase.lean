import SectionConjecture.LogBound.Markings.Enlarge
import SectionConjecture.LogBound.Markings.Generic
import SectionConjecture.LogBound.Markings.Towers
import SectionConjecture.LogBound.Kummer.Choices

/-!
# The enlarged Kummer index in (12.2)–(12.4)

Keep the same centres, packet, active window and common division level
while paying an extra fixed index. Translate the record of the full
marking over the enlarged field.
-/

open Filter SAV

namespace SectionConjecture.LogBound

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem TranslationFloor.weaken {F : Type} [Field F] [Algebra F ℂ_[p]]
    {A : AbVar F} {P : A.Point ℂ_[p]} {L : IntermediateField F ℂ_[p]}
    {s : ℕ} (h : TranslationFloor A L P s) (d : ℕ) :
    TranslationFloor A L P (s + d) := by
  intro n
  refine ⟨(h n).1, fun Q τ hQ hτ => ?_⟩
  rw [pow_add, mul_smul]
  exact (h n).2 Q ((2 ^ d : ℕ) • τ) hQ (by rw [smul_comm, hτ, smul_zero])

/-- Translation orbit for an arbitrary marking of the specified division. -/
theorem Marking.Generic.translations {F : Type} [Field F] [Algebra F ℂ_[p]]
    {A : AbVar F} {L : IntermediateField F ℂ_[p]} {h N n s : ℕ} [NeZero N]
    (D : Marking.Generic A L h N) (hN : N = 2 ^ n)
    (ht : TranslationFloor A L (A.map L.val D.P) s)
    (z : Marking.Records h N) :
    (2 ^ s : ℕ) • z ∈ MulAction.orbit D.H (0 : Marking.Records h N) := by
  subst N
  obtain ⟨σ, hσ, hf, he⟩ := (ht n).2 D.r (D.b.map z) D.division (D.b.annihilated z)
  refine D.attainable _ ⟨σ, (L.mem_fixingSubgroup_iff _).mpr hσ⟩ ?_ ?_
  · rw [map_nsmul]
    exact he
  · exact fun w => hf n _ (D.b.annihilated w)

namespace Counterexample.Coordinates.Prepared

open AV Marking

attribute [local instance] completedAlgebra

variable {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  {b : c.Prepared u}

theorem Suitable.weaken {π : Projection G p} {j s : ℕ} (h : b.Suitable π j s)
    (d : ℕ) : b.Suitable π j (s + d) :=
  ⟨h.toModelAt, h.translations.weaken d⟩

/-- Increase every binary index by the same amount. -/
def Fixed.increase (f : b.Fixed) (d : ℕ) : b.Fixed where
  π := f.π
  s j := f.s j + d
  small := f.small.add (b.smallIndex_const d)
  good := f.good.mono fun _ h => h.weaken d

variable {f : b.Fixed} {C₁ : ℕ} (r : Stages f C₁)

/-- No new choices of packet data or subsequence. -/
def Stages.increase (d : ℕ) : Stages (f.increase d) C₁ where
  window := r.window
  c₀ := r.c₀
  pos := r.pos
  round := { r.round with
    good := fun i => ⟨(r.round.good i).1.weaken d, (r.round.good i).2⟩ }

end Counterexample.Coordinates.Prepared
end
end SectionConjecture.LogBound
