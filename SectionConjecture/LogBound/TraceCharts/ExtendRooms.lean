import SectionConjecture.LogBound.TraceCharts.ReferenceTuple

/-!
# Extend the prescribed room points to the whole diagram

Trmark 188–211. The plan and final display prescribe points at their own
vertices. Complete this choice on the joint diagram before forming its
reference tuple, retaining the prescription even at shared vertices.
-/
set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry
open OAI.NumberTheory.Transcendence.OverPoint

noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} {a : SeedLines C}
  {F : ∀ t, SeedFrames (a.line t).cage.W}
  [Fintype S] {levels : S → ℕ}
  {e₀ : ℕ+} {he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val}
  [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [Nontrivial (C.P.Cover B.ring)]


local notation "spread" => AtSpread.jointSpread a F levels e₀ he₀

/-- A dependent family prescribed along an injective map extends to all indices once every
`P y` is inhabited, keeping the prescribed values. -/
private lemma exists_extend_dep {α β : Sort*} {f : α → β} (hf : Function.Injective f)
    {P : β → Sort*} (g : ∀ x, P (f x)) (hP : ∀ y, Nonempty (P y)) :
    ∃ e : ∀ y, P y, ∀ x, e (f x) = g x := by
  have key (y : β) : ∃ p : P y, ∀ x (h : f x = y), h ▸ g x = p := by
    by_cases hy : ∃ x, f x = y
    · obtain ⟨x₀, rfl⟩ := hy
      refine ⟨g x₀, fun x h => ?_⟩
      obtain rfl := hf h
      rfl
    · exact ⟨Classical.choice (hP y), fun x h => (hy ⟨x, h⟩).elim⟩
  choose e he using key
  exact ⟨e, fun x => (he (f x) x rfl).symm⟩

/-- Extend a choice on distinct vertices without changing those points. -/
theorem extend_rooms {ι₁ : Type} (v : ι₁ → Σ t, J t) (hv : Function.Injective v)
    (w : AtSpread.W a →+* ℂ)
    (points : ∀ i, Sol (w.comp ((spread).centre (v i)))
      (AtOrder.room a F levels e₀ he₀ (v i)).E) :
    ∃ vertex : ∀ u, Sol (w.comp ((spread).centre u)) (AtOrder.room a F levels e₀ he₀ u).E,
      ∀ i, vertex (v i) = points i := by
  exact exists_extend_dep
    (P := fun u => Sol (w.comp ((spread).centre u)) (AtOrder.room a F levels e₀ he₀ u).E)
    hv points fun u => (AtOrder.room a F levels e₀ he₀ u).full _

end SeedLines
end
end SectionConjecture.LogBound.TraceCharts
