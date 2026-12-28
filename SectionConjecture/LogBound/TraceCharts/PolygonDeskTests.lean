import OAI.NumberTheory.ShaAV.Analytic.Defs
import OAI.NumberTheory.Transcendence.AffineSol

/-!
# Finite neighbourhood and torus tests for the two receiver polygons

Both controls can be requested on the same list of base functions.
The common centre may already have moved by half the tolerance. The
arc starts over the reference point, so its whole path estimate also
places the torus displacements in the logarithm disc.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence OAI.NumberTheory.RankCircuits.EC

variable {S E I : Type} [CommRing S] [CommRing E] [Algebra S E]

section Entries

variable {R : Type} [CommRing R] (incl : E →+* R) (F : Finset S) (slot : I → S)

/-- Keep the torus order in the first summand and retain every desk test
in the second, even if a coordinate also occurs in the test set. -/
def polygonEntries : I ⊕ ↥F → R :=
  Sum.elim (fun i => incl (algebraMap S E (slot i))) (fun a => incl (algebraMap S E a.val))

theorem polygonEntries.hits :
    ∀ a ∈ F, ∃ j, polygonEntries incl F slot j = incl (algebraMap S E a) :=
  fun a ha => ⟨.inr ⟨a, ha⟩, rfl⟩

theorem polygonEntries.slots :
    ∀ i, ∃ j, polygonEntries incl F slot j = incl (algebraMap S E (slot i)) :=
  fun i => ⟨.inl i, rfl⟩

end Entries

local notation "Pt" => Sol (algebraMap ℤ ℂ)

variable {F : Finset S} {V : Set (Pt S)} {x b : S →+* ℂ} {ε δ : ℝ}
    (o : Sol b E)
    (near : ∀ z : Pt S, (∀ a ∈ F, dist (z a) (x a) < ε) → z ∈ V)

include near in
/-- The first half of the tolerance pays for the common centre itself. -/
theorem polygon_common_near (offset : ∀ a ∈ F, dist (b a) (x a) < ε / 2)
    (room : δ ≤ ε / 2) :
    ∀ z : Pt S, (∀ a ∈ F, dist (z a) (o (algebraMap S E a)) ≤ δ) → z ∈ V := by
  intro z close
  refine near z fun a ha => ?_
  have h := close a ha
  rw [o.commutes] at h
  exact (dist_triangle (z a) (b a) (x a)).trans_lt
    ((add_lt_add_of_le_of_lt (h.trans room) (offset a ha)).trans_eq (add_halves ε))

include near in
/-- The arc sheet lies over the precise reference point. -/
theorem polygon_arc_near (base : b = x) (room : δ < ε) :
    ∀ z : Pt S, (∀ a ∈ F, dist (z a) (o (algebraMap S E a)) ≤ δ) → z ∈ V := by
  intro z close
  refine near z fun a ha => ?_
  have h := close a ha
  rw [o.commutes, base] at h
  exact h.trans_lt room

/-- Apply to the whole-path bound of the arc polygon, before restricting
to its final segment. Each torus slot can have its own radius. -/
theorem polygon_arc_disc (base : b = x) (slot : I → S)
    {centre : I → ℂ} (value : ∀ i, x (slot i) = centre i)
    {rad : I → ℝ} (room : ∀ i, δ < rad i) {X : Type} (g : X → V)
    (whole : ∀ v i, dist ((g v).val (slot i)) (o (algebraMap S E (slot i))) ≤ δ) :
    ∀ v, (fun i => (g v).val (slot i) - centre i) ∈
      (World.inf (RingEquiv.refl ℂ)).disc rad := by
  intro v i
  have h := (whole v i).trans_lt (room i)
  rw [o.commutes, base, value, dist_eq_norm] at h
  exact h

end SectionConjecture.LogBound.TraceCharts
