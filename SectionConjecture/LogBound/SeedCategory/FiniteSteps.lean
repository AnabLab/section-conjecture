import SectionConjecture.LogBound.SeedCategory.LeafColumns

/-!
# A finite set of filtration steps before choosing the point

For #2721. To obtain all steps at the same stage, the finite set of
possible steps must work for the whole family, before choosing a world.
The pattern at a frame is the set of columns that survive the cutoff.
A sum remembers both patterns. Images and preimages only read the one
step of their input at the given integer.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.Pivot

open scoped PowerSeries LaurentSeries
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

variable {R n m : Type} [CommRing R]

/-- Finitely many steps suffice uniformly over all fields and points. -/
def FiniteSteps (F : FlagFamily R n) : Prop :=
  ∃ (T : Type) (_ : Finite T) (key : ℤ → T), ∀ i j, key i = key j →
    ∀ {K : Type} [Field K] (ψ : R →+* K), F K ψ i = F K ψ j

namespace FiniteSteps

variable {F : FlagFamily R n} {G : FlagFamily R m}

/-- Select a representative for each realized key. -/
theorem representatives (h : FiniteSteps F) :
    ∃ (u : Set ℤ), u.Finite ∧ ∀ j, ∃ i ∈ u,
      ∀ {K : Type} [Field K] (ψ : R →+* K), F K ψ i = F K ψ j := by
  classical
  obtain ⟨T, _, key, hs⟩ := h
  choose rep hr using fun x : Set.range key => x.property
  refine ⟨Set.range rep, Set.finite_range rep, fun j => ?_⟩
  let a : Set.range key := ⟨key j, j, rfl⟩
  exact ⟨rep a, Set.mem_range_self a, hs _ _ (hr a)⟩

theorem of_frame [Fintype n] (A : Matrix n n R⟦X⟧) (e : n → ℤ) :
    FiniteSteps (fun _ _ ψ => framed (spec ψ A) e) := by
  refine ⟨Set n, inferInstance, fun i => {b | e b < i}, ?_⟩
  intro i j h K _ ψ
  simp only [framed, h]

theorem plus (h : FiniteSteps F) (g : FiniteSteps G) :
    FiniteSteps (fun _ _ ψ => ModuleFlag.plus (F _ ψ) (G _ ψ)) := by
  obtain ⟨U, _, u, hu⟩ := h
  obtain ⟨V, _, v, hv⟩ := g
  refine ⟨U × V, inferInstance, fun i => (u i, v i), ?_⟩
  intro i j h K _ ψ
  simp only [ModuleFlag.plus, hu i j (congrArg Prod.fst h) ψ, hv i j (congrArg Prod.snd h) ψ]

theorem map [Fintype n] (h : FiniteSteps F) (f : Matrix m n R) :
    FiniteSteps (fun _ _ ψ => ModuleFlag.map (castL (f.map ψ)) (F _ ψ)) := by
  obtain ⟨U, _, u, hu⟩ := h
  refine ⟨U, inferInstance, u, ?_⟩
  intro i j h K _ ψ
  simp only [ModuleFlag.map, hu i j h ψ]

theorem comap [Fintype m] (h : FiniteSteps F) (f : Matrix n m R) :
    FiniteSteps (fun _ _ ψ => ModuleFlag.comap (castL (f.map ψ)) (F _ ψ)) := by
  obtain ⟨U, _, u, hu⟩ := h
  refine ⟨U, inferInstance, u, ?_⟩
  intro i j h K _ ψ
  simp only [ModuleFlag.comap, hu i j h ψ]

end FiniteSteps

end SectionConjecture.LogBound.SeedCategory.Pivot
