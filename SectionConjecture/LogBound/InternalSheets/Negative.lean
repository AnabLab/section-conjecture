import SectionConjecture.LogBound.ArchOutput.CompiledMinus
import SectionConjecture.LogBound.FullRows.Marked
import SectionConjecture.LogBound.PriceRows.ArchScores

/-!
# Identifying one negative sheet with its marked picture

Lemma 22.4, trmean 190–222. Only the point gates and their inverses
need convergence checks. The last gates never enter the internal price.
The two floors, the evaluations and the plain wire identify a raw value
of the chart at either endpoint of the trace.
-/

namespace SectionConjecture.LogBound.InternalSheets

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice Schanuel.Window Schanuel.Pairing
open Schanuel.Circuit Pivot
open FullRows PriceRows
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X] {B : Scored.Bank X}
  {I J L K F : Type} [Fintype L] [Field K] [NumberField K] [Field F] {θ : ℝ}
  {u v : Term (Atom I J)}

/-- The raw volume identity for a negative row, at its actual palette.
It can be used with separate numberings on the two endpoint charts. -/
theorem negative_picture (q C₁ C₂ : ℝ) {D : Branch (Atom I J)}
    (hD : D = SignalTerms.scores 1 (-q) (Branch.compile v))
    (T : Stack.Window B θ (Branch.compile u) D) (hθ : θ ≠ 0) (hC₁ : T.floor false = C₁)
    (hC₂ : T.floor true = C₂ - q) (hY : B.sites.Nonempty)
    (i : K →+* F) (e : L → ℕ+) (S : L → ℝ) (z : Palette F θ L)
    (point : I → (Block B.W.gen.portLayout L K)ˣ) (τ : J → Equiv.Perm B.W.gen.portLayout.port)
    (L₁ L₂ : (Block B.W.gen.portLayout L K)ˣ)
    (present future : Set B.W.gen.portLayout.port)
    (hp : ∀ a, AbsoluteM (z.1.1.comp i) (tint e S z.2) (point a).val)
    (hi : ∀ a, AbsoluteM (z.1.1.comp i) (tint e S z.2) (point a).inv)
    (r : X ≃ B.Leg) (hW : B.W.Plain r)
    (hV : ∀ a, (T.V a).val =
      ((Port.tinted (z.1.1.comp i) e S z.2).evalM
        (atomGate point (fun j => glPerm (Puiseux L K) (τ j)) a).val).submatrix r r)
    (hP : T.P false = ((Port.tinted (z.1.1.comp i) e S z.2).evalM
      (proj (Puiseux L K) future)).submatrix r r)
    (hQ : T.P true = ((Port.tinted (z.1.1.comp i) e S z.2).evalM
      (proj (Puiseux L K) (present ∪ future))).submatrix r r) :
    let m := marked B.W.gen.portLayout u v point τ L₁ L₂ present future false B.sites hY q C₁ C₂
    m.test.picture i e S (archScalars m.test.score θ) z =
      T.internal.gen.vol ⟨θ, z.1.2, .east⟩ := by
  intro m
  have ha := absoluteM_atomGate (z.1.1.comp i) (tint e S z.2) τ hp hi
  have hfill : AbsoluteM (z.1.1.comp i) (tint e S z.2)
      (proj (Puiseux L K) (present ∪ future)) := by
    rw [← proj_map HahnSeries.C]
    exact absoluteM_map_C _ _ _
  exact (ArchOutput.struck_vol_eq_test q C₁ C₂ hD T hθ hC₁ hC₂ hY
    (z.1.1.comp i) (tint e S z.2) m.gate m.fill₁ m.fill₂
    (fun a => (ha a).1) (fun a => (ha a).2)
    (absoluteM_proj (M := B.W.gen.portLayout) (z.1.1.comp i) (tint e S z.2) future)
    hfill
    r hW hV hP hQ L₁ L₂ m.qProj (archScalars m.test.score θ) z.1.2
    (scored_archScalars m.test hθ le_rfl)).symm

end
end SectionConjecture.LogBound.InternalSheets
