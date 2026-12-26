import SectionConjecture.LogBound.FullRows.PointRows
import SectionConjecture.LogBound.TraceCharts.Endpoints

/-!
# The complex window of the rows with explicit point gates

Part (I4c)/(I4d) of #2120 (comment 8093571961). The H rows of #2870 have explicit point gates
(`SheetRow.ofLeaves`): the point gate of the atom `c` is the descended leaf gate of the sampled
operator of a moving gate and a seed gate (`PointLeaf.point`). The window of a lift is the
complex window (`complexWindow`) whose point gates are complex leaf gates (`complexLeaf`) of
complex moving and seed gates at all samples.
* `evaluates_ofLeaves`: at an endpoint, the complex window evaluates the row as soon as its
  moving and seed gates at the sample `(l, b)` are the evaluations of the moving and the seed
  gate of the leaf at the phased argument `FourierPump.read … l b`. This combines
  `evaluates_complexWindow`, `evalM_point` (#2819) and `PointLeaf.upU_point` (#2870).
* With `evalUnit_gate` (#2819), the moving gates are the gates of the evaluated markings, which
  `RoomEndpoint.eval_marking_eq_sheetMarks` identifies with the continued markings.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux Groups Matrix
open Tensor Schanuel Schanuel.Presentation Schanuel.Window Schanuel.Pairing
open Scored Stack Pivot InternalSheets FullRows HodgeBounds FourierGates
open scoped Classical

variable {L P : Type} [Fintype P] [DecidableEq P] {n d : ℕ}

/-- The complex point gate of a leaf, from complex moving and seed gates at all samples. -/
def complexLeaf (x : PointLeaf n d L P) (GM : Fin n → Fin d → (Matrix x.XM x.XM ℂ)ˣ)
    (GS : Fin n → Fin d → (Matrix x.XS x.XS ℂ)ˣ) : (Matrix P P ℂ)ˣ :=
  leafUnit x.eM x.τ fun l b => glTens (GM l b, GS l b)

variable {X : Type} [Fintype X] [DecidableEq X] {B : Scored.Bank X} {I J : Type}
  {K : Type} [Fintype L] [DecidableEq L] [Field K] [NumberField K]
  (js jc : L) (n d) [NeZero n] [NeZero d] (ι : K →+* qbar) {ζ : K} (h : IsPrimitiveRoot ζ d)
  {θ : ℝ} {u v : Term (Atom I J)} {D : Branch (Atom I J)}

/-- **The complex window of the leaves evaluates the row with explicit point gates.** At the
tinted argument `w = tint e S z.2`, if the complex moving and seed gates of every atom at the
sample `(l, b)` are the evaluations of its moving and seed gate at the phased argument
`FourierPump.read … w l b`, then the complex window of the complex leaf gates evaluates the
row. -/
theorem evaluates_ofLeaves (hj : js ≠ jc) (leaf : I → PointLeaf n d L B.W.gen.portLayout.port)
    (perm : J → Equiv.Perm B.W.gen.portLayout.port)
    (first second : (Block B.W.gen.portLayout L K)ˣ) (present future : Set B.W.gen.portLayout.port)
    (hY : B.sites.Nonempty) (C₁ C₂ : ℝ) {e' : L → ℕ+} {s : GrowthBudget K e'}
    (hs : ∀ c, Stored ι s ((leaf c).gate js jc n d ι h))
    (e : L → ℕ+) (S : L → ℝ) (z : Palette qbar θ L) (q : ℝ) (r : X ≃ B.Leg) (hr : B.W.Plain r)
    (hM₀ : ∀ c, AbsoluteGate z.1.1 (tint e S z.2 ∘ (leaf c).ψM) (leaf c).gM)
    (hS₀ : ∀ c, AbsoluteGate z.1.1 (tint e S z.2 ∘ (leaf c).ψS) (leaf c).gS)
    (hM : ∀ c l b, AbsoluteGate z.1.1
      (FourierPump.read js jc (z.1.1 (ι ζ)) (tint e S z.2) l b ∘ (leaf c).ψM) (leaf c).gM)
    (hS : ∀ c l b, AbsoluteGate z.1.1
      (FourierPump.read js jc (z.1.1 (ι ζ)) (tint e S z.2) l b ∘ (leaf c).ψS) (leaf c).gS)
    (GM : ∀ c, Fin n → Fin d → (Matrix (leaf c).XM (leaf c).XM ℂ)ˣ)
    (GS : ∀ c, Fin n → Fin d → (Matrix (leaf c).XS (leaf c).XS ℂ)ˣ)
    (hGM : ∀ c l b, GM c l b = evalUnit z.1.1 _ (leaf c).gM (hM c l b))
    (hGS : ∀ c l b, GS c l b = evalUnit z.1.1 _ (leaf c).gS (hS c l b)) :
    (SheetRow.ofLeaves js jc n d ι h u v leaf perm first second present future hY C₁
      C₂).Evaluates
      (complexWindow (t := θ) (A := Branch.compile u) (C := D)
        (fun c => complexLeaf (leaf c) (GM c) (GS c)) perm r present future C₁ C₂ q) ι e S z q := by
  have hu (c : I) := SheetRow.upU_ofLeaves_point js jc n d ι h u v leaf perm first second present
    future hY C₁ C₂ c (hs c)
  refine evaluates_complexWindow _ ι e S z q _ r hr (fun c => ?_) (fun c => ?_)
  · exact AbsoluteGate.descend ι
      (AbsoluteGate.leaf js jc n d ι h (leaf c).eM (leaf c).τ
        (AbsoluteGate.sample (leaf c).ψM (leaf c).ψS (hM₀ c) (hS₀ c))) (hu c)
  · rw [tinted_evalM, evalM_point js jc n d ι h z.1.1 (tint e S z.2) hj (leaf c).eM (leaf c).τ
      (leaf c).ψM (leaf c).ψS (hu c) (hM₀ c) (hS₀ c) (hM c) (hS c), complexLeaf]
    congr 3
    funext l b
    rw [hGM, hGS]

end

end SectionConjecture.LogBound.TraceCharts
