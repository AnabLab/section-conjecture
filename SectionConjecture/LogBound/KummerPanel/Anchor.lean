import SectionConjecture.LogBound.KummerPanel.Four
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.LimitMorphism
import OAI.NumberTheory.Transcendence.Groups.RSys.RectField

/-!
# Transport of the Kummer anchor

Postcompose every limit map by a surjective panel map. This preserves the
chosen boundary, the auxiliary coefficient system, and the opens on which the
links are available. In particular one anchor suffices for both Kummer lattices.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration.CurveDetection Coefficients
open Matrix Filter

variable [Tangent.Current] {S D U : Hall}
  {n m k : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  [DecidableEq k] [Fintype k] {V : Panel 2 S m} {W : Panel 2 S k}

/-- Postcomposition keeps the limit comparison and the inertia weight bounds. -/
def postLink {e : Tangent.Edge D.A U.A} {L : Coeff U n} {j : Hom S D}
    (l : Link e L j V) (f : V.Map W) (hf : f.Epi) : Link e L j W where
  dR := f.dR * l.dR
  filt s p := by
    rw [Matrix.map_mul, ← Matrix.mul_assoc, f.comm, Matrix.mul_assoc,
      mulVecLin_mul, Submodule.map_comp]
    exact (Submodule.map_mono (l.filt s p)).trans ((f.morph s).map_F p)
  β s a := f.β * l.β s a
  onto s a := msurj_mul hf (l.onto s a)
  ar s t a b r := by
    rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, f.ar, Matrix.mul_assoc,
      l.ar s t a b r, Matrix.mul_assoc]
  cmp s a := by
    simp only [Matrix.map_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, f.comm, Matrix.mul_assoc]
    exact converges_mul tendsto_const_nhds (l.cmp s a)
  turn s a T h := by
    obtain ⟨fix, wt⟩ := l.turn s a T h
    refine ⟨by rw [Matrix.mul_assoc, fix], fun i => ?_⟩
    rw [Matrix.map_mul, mulVecLin_mul, Submodule.map_comp]
    exact (Submodule.map_mono (wt i)).trans ((f.morph s).map_W _)

/-- An anchored panel passes its anchor to any quotient panel. -/
theorem anchor_of_epi (f : V.Map W) (hf : f.Epi) (a : Anchor V) : Anchor W where
  I_mem := a.I_mem
  floor := by
    obtain ⟨p, hp⟩ := a.floor
    refine ⟨p, fun s => eq_top_iff.mpr fun v _ => ?_⟩
    obtain ⟨u, hu⟩ := (f.β.surjective_mulVec_map_iff (algebraMap ℚ ℂ)).mpr hf v
    exact (f.morph s).map_F p ⟨u, by rw [hp]; exact Submodule.mem_top, hu⟩
  exists_data := by
    obtain ⟨ι, hι, Y, n, hd, hn, L, d⟩ := a.exists_data
    refine ⟨ι, hι, Y, n, hd, hn, L, d.inhabited, d.good, d.wt, d.rich, d.gentle, ?_⟩
    intro P hP
    obtain ⟨b, hb, h⟩ := d.link P hP
    refine ⟨b, hb, fun S' g hg => ?_⟩
    obtain ⟨j, hj, ⟨l⟩⟩ := h S' g hg
    exact ⟨j, hj, ⟨postLink l (f.pull g) hf⟩⟩

/-- Use C1 for the original Kummer logarithm, even in the level-four lattice. -/
theorem fourPanel_anchor {y : S.Aˣ} {z : C(S.Mark, ℂ)}
    (hz : ∀ s, Complex.exp (z s) = S.eval s y) :
    Anchor (kummerPanel hz) → Anchor (fourPanel hz) :=
  anchor_of_epi (rescale hz) (rescale_epi hz)

end SectionConjecture.LogBound.KummerPanel
