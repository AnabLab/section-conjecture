import SectionConjecture.LogBound.FullRows.PointRows
import SectionConjecture.LogBound.TraceCharts.Endpoints
import SectionConjecture.LogBound.Specialize.Run
import SectionConjecture.LogBound.TraceCharts.WindowRegular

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
* `regular_leafWindow`: the window of the leaves is regular where its moving gates are
  holomorphic (`regular_complexWindow`, `holo_leafUnit`, `holo_sampled` of #2827); the seed gates
  are fixed. With `GateHolo.holo_gate` (#2871) it suffices that the markings are holomorphic.
* `evalUnit_gate_subst`: for the moving gate of substituted markings (`PointLeaf.moving`), the
  evaluated moving gate is the gate of the markings read at the substituted point
  `Specialize.subPt` (`evalUnit_gate` of #2819 and `Specialize.eval_run`). For markings of room
  lifts, `RoomEndpoint.eval_marking_eq_sheetMarks` identifies these with the continued markings.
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

section Regular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Set E} {A' : Branch (Atom I J)}

omit [Fintype L] [DecidableEq L] [NeZero n] [NeZero d] in
/-- **The window of the leaves is regular** where its moving gates are holomorphic. The seed
gates, the permutations, the projections and the floors are fixed. -/
theorem regular_leafWindow (leaf : I → PointLeaf n d L B.W.gen.portLayout.port)
    (GM : E → ∀ c, Fin n → Fin d → (Matrix (leaf c).XM (leaf c).XM ℂ)ˣ)
    (GS : ∀ c, Fin n → Fin d → (Matrix (leaf c).XS (leaf c).XS ℂ)ˣ)
    (h : ∀ c l b, Holo V fun p => (GM p c l b).val) (perm : J → Equiv.Perm B.Leg)
    (r : X ≃ B.Leg) (present future : Set B.Leg) (C₁ C₂ q : ℝ) :
    Regular (fun p => complexWindow (t := θ) (A := A') (C := D)
      (fun c => complexLeaf (leaf c) (GM p c) (GS c)) perm r present future C₁ C₂ q) V :=
  regular_complexWindow (fun c => holo_leafUnit (leaf c).eM (leaf c).τ fun l b =>
    holo_sampled (GS c l b) (h c l b)) perm r present future C₁ C₂ q

end Regular

section Moving

open MarkedCharts MovingGates Specialize

variable {S₀ : Bottom} {M : MarkedChart S₀} {J₀ J' : Type} [Fintype J₀] [DecidableEq J₀]
  [Fintype J'] [DecidableEq J'] {Lm : Type} [Fintype Lm] [DecidableEq Lm]
  (s : Subst J₀ J' qbar) (ρ : M.G → Equiv.Perm Lm) (D m : ℕ) {k : ℕ}
  (shear : Fin (k + 1) → Equiv.Perm Lm) {γ : Fin (k + 1) → (M.F.A →+* Puiseux J₀ qbar)}
  (hγ : ∀ i y, γ i y ∈ s.Rooted) (σ₀ : qbar →+* ℂ) (w : J' → ℂ)

/-- **The evaluated moving gate of substituted markings** is the gate of the markings read at
the substituted point, as soon as the substitution converges (the majorant condition of
`Specialize.eval_run`). -/
theorem evalUnit_gate_subst (hU : ∀ j ∈ s.moved, Absolute σ₀ w (s.U j))
    (hreg : ∀ i y, ∀ a ∈ (γ i y).support, ∀ j, j ∉ s.moved → w (s.ι j) = 0 → 0 ≤ a j)
    (hmaj : ∀ i y, Summable fun a => ‖σ₀ ((γ i y).coeff a)‖ * mon (majPt s σ₀ w) a)
    (hg : AbsoluteGate σ₀ w
      (MovingGates.gate HahnSeries.C ρ D m shear fun i => substMarking s (γ i) (hγ i)))
    (Γ : Fin (k + 1) → (M.F.A →+* ℂ)) (hΓ : ∀ i y, Γ i y = eval σ₀ (subPt s σ₀ w) (γ i y)) :
    evalUnit σ₀ w _ hg = MovingGates.gate σ₀ ρ D m shear Γ := by
  have hrun (i : Fin (k + 1)) (y : M.F.A) :=
    eval_run s (γ i y) (hγ i y) hU (hreg i y) (hmaj i y)
  have hγ' : ∀ i y, Absolute σ₀ w (substMarking s (γ i) (hγ i) y) := fun i y => (hrun i y).1
  rw [evalUnit_gate σ₀ ρ D m shear w hγ' hg]
  congr 1
  funext i
  ext y
  rw [evalMarkings_apply, substMarking_apply, (hrun i y).2, hΓ]

end Moving

end

end SectionConjecture.LogBound.TraceCharts
