import SectionConjecture.LogBound.PlaneAnchor.LoopSquare
import OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Operations
import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.Comparison

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence Betti IteratedPeriods.Etale
open scoped unitInterval

/-- Restricted to the fibre over `e d`, a class on the probe `e` reads a loop in that fibre as
the class itself reads the same loop in the total space of the probe. The fibre may be named
by any point equal to `e d`. -/
theorem loopValue_evB {S : Scheme.{0}} {D : Type} [TopologicalSpace D] (A : SFT S)
    (e : C(D, S.pt ℂ)) (d : D) {s : S.pt ℂ} (hd : e d = s) (R : Type) [Ring R]
    (z : (Cell.single A).probeB e R 1) {u : A.pt s} (p : Path u u)
    {v : PeriodRelations.Tame.Total A e} (p' : Path v v)
    (hp : ∀ w, Subtype.val (p' w) = ((p w).val, d)) :
    loopValue p (Cell.singleB s R 1 A ((Cell.single A).evB R 1 e d hd z)) =
      loopValue p' (Cell.singleS (SFT.anProbe e) R 1 A z) := by
  subst hd
  rw [PeriodRelations.Tame.single_ev, pullH_apply, loopValue_pull]
  exact DFunLike.congr_fun (loopValue_congr fun w => Subtype.ext (hp w).symm) _

/-- The finite class on the target leg is obtained by analytic transport.
The endpoints of the swept loops need only agree at each time. -/
theorem swept_finite [ArtinKit] {S : Scheme.{0}} (A : SFT S)
    (h : CompatibleCohomology (Cell.single A))
    {x y : S.pt ℂ} (γ : Path x y)
    (l : (Cell.single A).Leg (Arch.toGeomPt x))
    (r : (Cell.single A).Leg (Arch.toGeomPt y))
    (m : ℕ) [NeZero m] (a : l.cell.Het (ZMod m) 1)
    {u : A.pt x} {v : A.pt y} (p : Path u u) (q : Path v v)
    (F : C(I × I, A.X.pt ℂ)) (hf : ∀ t w, A.π.pt (F (t, w)) = γ t)
    (hp : ∀ w, F (0, w) = (p w).val) (hq : ∀ w, F (1, w) = (q w).val)
    (closed : ∀ t, F (t, 1) = F (t, 0)) :
    let b := h.transportHet m 1 l r (Arch.path (.id _) (.mk γ)) a
    loopValue p (Cell.singleB x (ZMod m) 1 A
      ((Cell.single A).relEB _ 1 x (l.stalk _ _ a))) =
    loopValue q (Cell.singleB y (ZMod m) 1 A
      ((Cell.single A).relEB _ 1 y (r.stalk _ _ b))) := by
  intro b
  have hb : (Cell.single A).relEB (ZMod m) 1 y (r.stalk (ZMod m) 1 b) =
      h.solid.tr (ZMod m) 1 (.mk γ)
        ((Cell.single A).relEB (ZMod m) 1 x (l.stalk (ZMod m) 1 a)) :=
    (congrArg _ (h.transport_stalk m 1 l r _ a).symm).trans (h.walk m 1 (.mk γ) _)
  rw [hb, h.solid.tr_mk]
  generalize (Cell.single A).relEB (ZMod m) 1 x (l.stalk (ZMod m) 1 a) = w
  obtain ⟨z, rfl, hz⟩ := h.solid.trPath_exists (ZMod m) 1 γ w
  rw [← hz]
  let e : C(I, S.pt ℂ) := (ContinuousMap.id _).comp γ.toContinuousMap
  let G : C(I × I, PeriodRelations.Tame.Total A e) :=
    ⟨fun t => ⟨(F t, t.1), hf t.1 t.2⟩, (F.continuous.prodMk continuous_fst).subtype_mk _⟩
  have hG (t : I) : G (t, 1) = G (t, 0) := Subtype.ext (Prod.ext (closed t) rfl)
  let p' : Path (G (0, 0)) (G (0, 0)) := ⟨⟨fun w => G (0, w), by fun_prop⟩, rfl, hG 0⟩
  let q' : Path (G (1, 0)) (G (1, 0)) := ⟨⟨fun w => G (1, w), by fun_prop⟩, rfl, hG 1⟩
  refine (loopValue_evB A e 0 _ (ZMod m) z p p' fun w => Prod.ext (hp w) rfl).trans
    ((loopValue_swept p' q' G (fun _ => rfl) (fun _ => rfl) hG _).trans
      (loopValue_evB A e 1 _ (ZMod m) z q q' fun w => Prod.ext (hq w) rfl).symm)

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
