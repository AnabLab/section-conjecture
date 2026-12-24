import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Syntax

/-!
# Base change of the bottom data

For the mixed estimate (20.1) (`trmark.tex` l.222–256), the chart of `U′` is
replaced by a chart of a family of lines through it (`LineSheet`). This file
pulls the punctured lines and their torsors back along an injective map of
base rings `ι : A →+* A′`, and transfers the conditions of openai/math's
height principle (`Reduces`, `Pitch`, `Clear`) and the local rates
(`chord`, `start`).
-/

namespace SectionConjecture.LogBound.MarkedCharts

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Arith

variable {A A' : Type} [CommRing A] [CommRing A'] (ι : A →+* A') (C : PuncturedLineData A)

/-- The coordinate ring of the pulled-back lines as an algebra over the original one. -/
abbrev pullAlgebra : Algebra C.B (C.map ι).B := (C.mapB ι).toAlgebra

/-- Pull a torsor over the punctured lines back along `ι`. -/
def Torsor.pull {G : Type} [Group G] (F : Torsor C.B G) : Torsor (C.map ι).B G :=
  letI := pullAlgebra ι C
  F.baseChange (C.map ι).B

theorem Reduces.pull {p : ℕ} {G G₀ : Type} [Group G] [Group G₀]
    {F : Torsor C.B G} {F₀ : Torsor C.B G₀} (h : Reduces p F F₀) :
    Reduces p (Torsor.pull ι C F) (Torsor.pull ι C F₀) := by
  let _ := pullAlgebra ι C
  obtain ⟨r, hr, hk, ⟨φ⟩⟩ := h
  exact ⟨r, hr, hk, ⟨φ.baseChange (C.map ι).B⟩⟩

variable {ι}

theorem mem_map_holes_iff (hι : Function.Injective ι) {c : A} :
    ι c ∈ (C.map ι).holes ↔ c ∈ C.holes := by
  rw [PuncturedLineData.mem_map_iff]
  constructor
  · rintro ⟨d, hd, h⟩
    rwa [← hι h]
  · intro h
    exact ⟨c, h, rfl⟩

theorem Pitch.pull (hι : Function.Injective ι) {c : A} {G : Type} {e : ℕ+}
    (h : Pitch C c G e) : Pitch (C.map ι) (ι c) G e :=
  fun hc => h ((mem_map_holes_iff C hι).1 hc)

theorem clear_pull_iff (hι : Function.Injective ι) {c : A} (b : A' →+* qbar) :
    Clear (C.map ι) (ι c) b ↔ Clear C c (b.comp ι) := by
  constructor
  · intro h d hd hcd
    exact h (ι d) (C.mem_map_iff.2 ⟨d, hd, rfl⟩) (fun e => hcd (hι e))
  · intro h d' hd' hcd
    obtain ⟨d, hd, rfl⟩ := C.mem_map_iff.1 hd'
    exact h d hd (fun e => hcd (congrArg ι e))

theorem chord_pull (hι : Function.Injective ι) (c : A) (b : A' →+* qbar) (v : Emb qbar) :
    chord (C.map ι) (ι c) b v = chord C c (b.comp ι) v := by
  classical
  rw [chord, chord, PuncturedLineData.map_holes, Finset.sum_image fun x _ y _ h => hι h]
  rfl

theorem start_pull [DecidableEq A'] (hι : Function.Injective ι) (T : Finset A)
    (b : A' →+* qbar) (v : Emb qbar) :
    start (T.image ι) b v = start T (b.comp ι) v := by
  rw [start, start, Finset.sum_image fun x _ y _ h => hι h]
  rfl

end

end SectionConjecture.LogBound.MarkedCharts
