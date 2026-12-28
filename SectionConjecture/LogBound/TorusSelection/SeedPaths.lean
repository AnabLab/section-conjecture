import SectionConjecture.LogBound.TorusSelection.SeedSource

/-!
# Lemmas for the paths and markings of the seeds

Doubt 13 (#3672). Used in the proof of `SeedBase.exists_marked` (`SeedProducer`): at a point of
the original hall over a fibre point, the holes and the auxiliary section of the original cage
are those of the line of the seed; and the transport of the bells of the diagonals along the
literal equality of systems of a carrier, and from the occurrences to the seeds.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {σ : k →+* ℂ}

namespace SeedBase

/-- A family over the image of a bijection extends to a family over the target. -/
theorem exists_family_of_bijective {α β : Type} {Fm : β → Sort*} {κ : α → β}
    (hκ : Function.Bijective κ) (v : ∀ x, Fm (κ x)) : ∃ w : ∀ t, Fm t, ∀ x, w (κ x) = v x := by
  let e := Equiv.ofBijective κ hκ
  refine ⟨fun t => cast (congrArg Fm (e.apply_symm_apply t)) (v (e.symm t)), fun x => ?_⟩
  exact eq_of_heq ((cast_heq _ _).trans (congr_arg_heq v (e.symm_apply_apply x)))

/-- A spanning bell with subsingleton names moves along an equality of systems with their
index types. -/
theorem exists_bell_of_eq {T : Type} [TopologicalSpace T] {P : MarkedLines T} {W : Hall}
    {I I' : Type} {fI : Fintype I} {dI : DecidableEq I} {fI' : Fintype I'}
    {dI' : DecidableEq I'} {Xs : ArithmeticSystem 2 W I} {Xs' : ArithmeticSystem 2 W I'}
    (h : (⟨I, fI, dI, Xs⟩ : Σ I : Type, Σ' (_ : Fintype I) (_ : DecidableEq I),
      ArithmeticSystem 2 W I) = ⟨I', fI', dI', Xs'⟩)
    (bl : Bell P I') (hs : bl.Spans) (hn : Subsingleton bl.Name) :
    ∃ b' : Bell P I, b' ≍ bl ∧ b'.Spans ∧ Subsingleton b'.Name := by
  cases h
  exact ⟨bl, HEq.rfl, hs, hn⟩

variable (S : SeedBase B σ)

/-- The image of a hole of the original cage is a hole of the line. -/
theorem spec_ψ_mem (t : S.Seed) {d : (S.J₀ t).A} (hd : d ∈ (S.C₀ t).holes) :
    S.spec t (S.ψ t d) ∈ (S.line t).holes := by
  have hq : S.ψ t d ∈ ((S.Q t).holes : Set (S.T t)) := by
    rw [← S.line_eq t]
    exact (S.C₀ t).mem_map_iff.mpr ⟨d, hd, rfl⟩
  have := Set.mem_image_of_mem (S.spec t) hq
  rw [S.central t] at this
  exact this

/-- Two holes of the original cage give two holes of the line. -/
theorem two_holes (t : S.Seed) (u : B.Fibre) (hl : (S.C₀ t).large) :
    ∃ q q' : (S.line t).holes, q ≠ q' := by
  obtain ⟨a, ha, a', ha', hne⟩ := Finset.one_lt_card.mp hl
  refine ⟨⟨_, S.spec_ψ_mem t ha⟩, ⟨_, S.spec_ψ_mem t ha'⟩, fun e => ?_⟩
  have hu := ((S.C₀ t).sep a ha a' ha' hne).map
    ((u.toRingHom.comp (S.spec t)).comp (S.ψ t))
  rw [map_sub] at hu
  apply hu.ne_zero
  have he := congrArg Subtype.val e
  simp only [RingHom.comp_apply] at he ⊢
  rw [he, sub_self]

/-- At a point of the original hall over a fibre point, the holes of the original cage are
those of the line. -/
theorem forall_holes_iff (t : S.Seed) {π : (S.J₀ t).Pt} (u : B.Fibre)
    (hπ : π.toRingHom = σ.comp (u.toRingHom.comp ((S.spec t).comp (S.ψ t)))) (z : ℂ) :
    (∀ d : (S.C₀ t).holes, z ≠ π.toRingHom d) ↔ ∀ q ∈ (S.line t).holes, z ≠ σ (u q) := by
  rw [hπ]
  constructor
  · intro h q hq
    have hq' : q ∈ (S.spec t '' ((S.Q t).holes : Set (S.T t))) := by
      rw [S.central t]
      exact hq
    obtain ⟨q', hq'', rfl⟩ := hq'
    have hm : q' ∈ ((S.C₀ t).map (S.ψ t)).holes := by
      rw [S.line_eq t]
      exact hq''
    obtain ⟨d, hd, rfl⟩ := (S.C₀ t).mem_map_iff.mp hm
    exact h ⟨d, hd⟩
  · intro h d
    exact h _ (S.spec_ψ_mem t d.2)

/-- At a point of the original hall over a fibre point, the auxiliary section of the original
cage is that of the moving line, specialized. -/
theorem aux_pt (t : S.Seed) {π : (S.J₀ t).Pt} (u : B.Fibre)
    (hπ : π.toRingHom = σ.comp (u.toRingHom.comp ((S.spec t).comp (S.ψ t)))) :
    π.toRingHom (S.C₀ t).aux = σ (u (S.spec t (S.Q t).aux)) := by
  rw [hπ, ← S.line_eq t]
  rfl

end SeedBase

end
end SectionConjecture.LogBound.TorusSelection.Coverage
