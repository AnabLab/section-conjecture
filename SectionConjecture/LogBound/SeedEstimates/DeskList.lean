import SectionConjecture.LogBound.SeedEstimates.JetOpen
import SectionConjecture.LogBound.TorusCharts.GenericData

/-!
# The finite diagram in the common marking field

For #2721 and #2719, trperiod 1129–1157. Put the generators of the
coefficient ring and all the selected tests in the second block of
the marking list. The original presentation descends to the spread
itself. The first block then reads the identical jet coordinates, and
the nonzero tests are units before choosing either lift.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.DeskList

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open PeriodFlags TorusCharts.GenericData MvPolynomial Function

variable {A K Ω B ι J : Type} [CommRing A] [Field K] [Field Ω] [Algebra K Ω]
    [CommRing B] {F : IntermediateField ℚ ℂ} {D : Desk F}
    {h d R : ℕ} {T : FlagData F h}

/-- Use the actual polynomial presentation and retain an entry for
each additional condition on the open. -/
def values (π : MvPolynomial ι ℚ →+* D.A) (σ : F →+* Ω) (S : Set D.A) :
    ι ⊕ S → Ω :=
  Sum.elim (fun i => σ (D.val (π (X i)))) (fun s => σ (D.val s.val))

/-- The tests in this block read their own entries. -/
def checks (A ι : Type) [CommRing A] (S : Set D.A) :
    Set (MvPolynomial (ι ⊕ S) A) := Set.range fun s : S => X (Sum.inr s)

theorem finite_checks (A ι : Type) [CommRing A] {S : Set D.A} (hs : S.Finite) :
    (checks A ι S).Finite := by
  let : Finite S := hs.to_subtype
  exact Set.finite_range _

variable {π : MvPolynomial ι ℚ →+* D.A} {σ : F →+* Ω} {S : Set D.A}
    {t : FrameData T d R} {xl : J → Ω} {tl : Set (MvPolynomial J A)}

theorem algebraic (hσ : ∀ f, IsAlgebraic K (σ f)) (hl : ∀ i, IsAlgebraic K (xl i))
    (i : ListIndex h d R (ι ⊕ S) J) :
    IsAlgebraic K (genericList t σ (values π σ S) xl i) := by
  apply genericList_isAlgebraic t σ hσ _ hl i
  rintro (j|s) <;> exact hσ _

private theorem descend {C : Type} [CommRing C] (q : ℚ →+* B)
    (a : C →+* Ω) (b : B →+* Ω) (hb : Injective b)
    (u : MvPolynomial ι ℚ →+* C) (onto : Surjective u)
    (y : ι → B) (hy : ∀ i, b (y i) = a (u (X i))) :
    ∃ ψ : C →+* B, ∀ c, b (ψ c) = a c := by
  let w := eval₂Hom q y
  have eq : b.comp w = a.comp u := by
    apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
    intro i
    simpa only [RingHom.comp_apply, w, eval₂Hom_X'] using hy i
  have ker : RingHom.ker u ≤ RingHom.ker w := by
    intro p hp
    apply RingHom.mem_ker.mpr
    apply hb
    rw [← RingHom.comp_apply, eq, RingHom.comp_apply, RingHom.mem_ker.mp hp,
      map_zero, map_zero]
  refine ⟨u.liftOfSurjective onto ⟨w, ker⟩, ?_⟩
  intro c
  obtain ⟨p, rfl⟩ := onto c
  rw [RingHom.liftOfSurjective_comp_apply]
  exact DFunLike.congr_fun eq p

variable {ρ : A →+* K} {base : A →+* B}
    {e : B →+* markingField K (genericList t σ (values π σ S) xl)}

/-- One map on the full coefficient ring for both marked points. Its
compatibility with each block holds already on the affine model. -/
theorem on_spread (c : JetChart t D) (onto : Surjective π) (q : ℚ →+* B)
    (v : TorusCharts.GenericData.Reading ρ (genericList t σ (values π σ S) xl) base e
      (genericTests d R (checks A ι S) tl)) :
    ∃ ψ : D.A →+* B, (∀ a, (e (ψ a) : Ω) = σ (D.val a)) ∧
      (∀ i, ψ (π (X i)) = v.coord (.inr (.inl (.inl i)))) ∧
      (∀ i, ψ (c.entry i) = v.coord (.inl i)) ∧
      ∀ a ∈ S, a ≠ 0 → IsUnit (ψ a) := by
  let x := genericList t σ (values π σ S) xl
  let b := (markingField K x).val.toRingHom.comp e
  have hb : Injective b := (markingField K x).val.injective.comp v.injective
  have coord (i) : b (v.coord i) = x i := by
    have hv := v.correct (X i)
    rw [eval₂Hom_X', valued, eval₂Hom_X'] at hv
    exact congrArg (fun a : markingField K x => (a : Ω)) hv
  obtain ⟨ψ, hψ⟩ := descend q (σ.comp D.val) b hb π onto
    (fun i => v.coord (.inr (.inl (.inl i)))) (fun i => coord _)
  refine ⟨ψ, hψ, fun i => hb ((hψ _).trans (coord (.inr (.inl (.inl i)))).symm), ?_, ?_⟩
  · intro i
    apply hb
    rw [hψ, coord, RingHom.comp_apply, c.value]
    rfl
  · intro a ha hn
    let j : ListIndex h d R (ι ⊕ S) J := .inr (.inl (.inr ⟨a, ha⟩))
    have he : ψ a = v.coord j := hb ((hψ _).trans (coord j).symm)
    have test : X j ∈ genericTests d R (checks A ι S) tl := by
      refine Or.inl (Or.inr ⟨X (.inr ⟨a, ha⟩), ⟨⟨a, ha⟩, rfl⟩, ?_⟩)
      rw [rename_X]
      rfl
    have nz : generic ρ x (X j) ≠ 0 := by
      rw [generic, eval₂Hom_X']
      exact (map_ne_zero_iff _ σ.injective).mpr ((map_ne_zero_iff _ D.inj).mpr hn)
    have u := v.unit _ test nz
    rw [eval₂Hom_X'] at u
    exact he.symm ▸ u

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.DeskList
