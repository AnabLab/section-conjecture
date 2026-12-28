import SectionConjecture.LogBound.MarkedCharts.FrameEntries
import SectionConjecture.LogBound.MarkedCharts.ProjectedFrames

/-!
# Named frames and Kummer labels on a common arithmetic route

Choose the source and local target entries from the fixed frame torsors.
The route carries every factor of the tuple. Its projection along the pass
also gives the generator and coordinate tests at all retained levels.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelFactors

open AlgebraicGeometry Matrix OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems EtalePathAction PeriodLemmas.Kummer
open LevelTorsors TorusCharts.LevelMarkings

variable {J H : Hall} {N I P : Type} {ι : N → Type} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] {b : ℕ}
    {X : ∀ n, ArithmeticSystem 2 J (ι n)} {h : ∀ n, (X n).Integral}
    {F : ∀ n, Torsor J.A (GL (ι n) (ZMod (2 ^ (b + 1))))}
    (full : ∀ n, IsFrameTorsor (h n).onAnchorZ (b + 1) (F n))
    (u : I → J.Aˣ) (r : Pass J H) (s t : J.Mark) (q : J.Route (J.loc s) (J.loc t))

set_option maxHeartbeats 400000 in
/-- In the target fibre, the reduced integral matrix takes the carried
entry to the local frame on every named system. The two torus labels
are read on those same tuples, along the projection of the given route. -/
theorem pass_frames (h₂ : IsUnit (2 : J.A))
    (sel : P → I) (v : P → H.Aˣ) (hv : ∀ j, (u (sel j) : J.A) = r.ψ (v j))
    (z : P → C(H.Mark, ℂ)) (hz : ∀ j w, Complex.exp (z j w) = H.eval w (v j))
    (compat : ∀ j k, sel j = sel k →
      z j (r.lift s) = z k (r.lift s) ∧ z j (r.lift t) = z k (r.lift t)) :
    letI := etale F u h₂
    ∃ (f : Frames (family F u) (J.eval s)) (g k : Frames (family F u) (J.eval t)),
      (∀ n, f (.inl n) = (full n).tag.frame s ∧ k (.inl n) = (full n).tag.frame t) ∧
      (∀ i, sol (x := J.eval s) (y := J.eval t) q (f i) = g i) ∧
      (∀ n, (F n).pushSol
        (GeneralLinearGroup.map (PadicInt.toZModPow (b + 1)) ((h n).trZ s t q))
        (g (.inl n)) = k (.inl n)) ∧
      ∀ (l : ℕ) (hl : l ≤ b + 1),
        let a := (roots F u (J.eval t)).atLevel hl g
        let c := (roots F u (J.eval t)).atLevel hl k
        (c.ζ : ℂ) = fraction 2 l tau ∧
        (∀ j, (c.r (sel j) : ℂ) = fraction 2 l (z j (r.lift t))) ∧
        (cover 2 (1 : H.Aˣ) l).Moves (r.sendLift s t q) (fraction 2 l tau) (a.ζ : ℂ) ∧
        (∀ j, (cover 2 (v j) l).Moves (r.sendLift s t q)
          (fraction 2 l (z j (r.lift s))) (a.r (sel j) : ℂ)) ∧
        c.ratio a = Units.map (PadicInt.toZModPow (p := 2) l).toMonoidHom
          (scale 2 (r.sendLift s t q)) ∧
        ∀ j, c.offsets a (sel j) = PadicInt.toZModPow l
          (shift 2 (v j) (z j (r.lift s)) (z j (r.lift t)) (r.sendLift s t q)) := by
  let := etale F u h₂
  obtain ⟨f, g, k, frames, move, tests⟩ := projected_frames
    (x := J.eval s) (y := J.eval t) (s := r.lift s) (t := r.lift t)
    F u r.ψ (r.eval_lift s).symm (r.eval_lift t).symm q h₂ sel v hv z hz compat
    (fun n => (full n).tag.frame s) (fun n => (full n).tag.frame t)
  refine ⟨f, g, k, frames, move, ?_, tests⟩
  intro n
  have eg : g (.inl n) = carried full u q k (.inl n) :=
    (move (.inl n)).symm.trans
      (congrArg (sol (x := J.eval s) (y := J.eval t) (A := (F n).A) q) (frames n).1)
  let d := GeneralLinearGroup.map (PadicInt.toZModPow (b + 1)) ((h n).trZ s t q)
  exact (congrArg (fun a : Sol (J.eval t) (F n).A => (F n).pushSol d a) eg).trans
    ((carried_here full u q k n).trans (frames n).2.symm)

end SectionConjecture.LogBound.MarkedCharts.LevelFactors
