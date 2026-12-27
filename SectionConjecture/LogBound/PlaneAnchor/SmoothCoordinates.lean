import SectionConjecture.LogBound.PlaneAnchor.SmoothLoop
import SectionConjecture.LogBound.PlaneAnchor.SmoothPlane
import SectionConjecture.LogBound.PlaneAnchor.Crossing

/-!
# Coordinate formulas for the joined loop

Each original piece only gives points of the fibre on the closed unit
interval. Smoothness needs an extension of the two coordinate formulas
near that interval. It requires no lifting of points outside the interval.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Clock

open AlgebraicGeometry Set Filter Topology
open scoped unitInterval
open OAI.NumberTheory.Transcendence.Analytic

variable {B E : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {b : B} {a d L : ℂ} {t : ℝ}

/-- Evaluate an analytic chart on a straight chord in its projection coordinate. -/
theorem chord {f : B × ℂ → E} (hf : AnalyticAt ℂ f (b, a + t * (d - a))) :
    AnalyticAt ℝ (fun u : ℝ => f (b, a + u * (d - a))) t := by
  have h : AnalyticAt ℂ (fun u : ℂ => (b, a + u * (d - a))) t := by fun_prop
  exact (hf.comp_of_eq h rfl).restrictScalars.comp (Complex.ofRealCLM.analyticAt t)

/-- The same check on the logarithmic node interpolation, including the waist. -/
theorem crossing {f : B × ℂ × ℂ → E} (hf : AnalyticAt ℂ f (b, Node.traverse a d L t)) :
    AnalyticAt ℝ (fun u => f (b, Node.traverse a d L u)) t := by
  have h : AnalyticAt ℂ (fun u : ℂ =>
      (b, a * Complex.exp (u * L), d * Complex.exp ((1 - u) * L))) t := by fun_prop
  exact (hf.comp_of_eq h rfl).restrictScalars.comp (Complex.ofRealCLM.analyticAt t)

variable {n : ℕ} {Y : SchFT ℂ} {p : Fin (n+1) → Y.pt (Sp.pt (RingHom.id ℂ))}
    {q : ∀ i : Fin n, Path (p i.castSucc) (p i.succ)}
    {X Y' : Γ(Y.X, ⊤)} {z : Fin n → ℝ → ℂ × ℂ}

/-- Equality of the actual point coordinates with the prescribed analytic pieces. -/
def Coordinates (q : ∀ i : Fin n, Path (p i.castSucc) (p i.succ))
    (X Y' : Γ(Y.X, ⊤)) (z : Fin n → ℝ → ℂ × ℂ) : Prop :=
  ∀ i (t : I), ((q i t).val.evalΓ X, (q i t).val.evalΓ Y') = z i t

/-- The two germs used to compute the time-scaled plane differential. -/
theorem Coordinates.germs (h : Coordinates q X Y' z) (i : Fin n) (ht : t ∈ Icc 0 1) :
    (∀ᶠ s in 𝓝 t, (join q (atTime i s)).val.evalΓ X = (z i (param s)).1) ∧
    (∀ᶠ s in 𝓝 t, (join q (atTime i s)).val.evalΓ Y' = (z i (param s)).2) := by
  constructor
  · filter_upwards [germ q i ht] with s hs
    rw [hs]
    exact congrArg Prod.fst (h i (rest s))
  · filter_upwards [germ q i ht] with s hs
    rw [hs]
    exact congrArg Prod.snd (h i (rest s))

/-- The same loop that reads the Betti classes is smooth in the affine fibre. -/
theorem Coordinates.smooth [IsAffine Y.X] (h : Coordinates q X Y' z) (hn : 0 < n)
    (gen : Function.Surjective (MvPolynomial.eval₂Hom (Sp.adj Y.π) ![X, Y']))
    (hz : ∀ i, AnalyticOnNhd ℝ (z i) (Icc 0 1)) :
    SmoothOn (join q) (Icc 0 1) := by
  refine smooth_join q hn fun i u => smoothAt_plane X Y' gen ?_ ?_
  · have hs : SmoothAt (fun s => (z i s).1) (param u) :=
      smoothAt_iff.mpr <| (hz i _ (mem u)).eventually_analyticAt.mono
        fun _ ha => ha.contDiffAt.fst
    exact (hs.comp (smoothAt_of_contDiff Clock.smooth)).congr
      (Eventually.of_forall fun s => (congrArg Prod.fst (h i (rest s))).symm)
  · have hs : SmoothAt (fun s => (z i s).2) (param u) :=
      smoothAt_iff.mpr <| (hz i _ (mem u)).eventually_analyticAt.mono
        fun _ ha => ha.contDiffAt.snd
    exact (hs.comp (smoothAt_of_contDiff Clock.smooth)).congr
      (Eventually.of_forall fun s => (congrArg Prod.snd (h i (rest s))).symm)

end SectionConjecture.LogBound.PlaneAnchor.Clock
