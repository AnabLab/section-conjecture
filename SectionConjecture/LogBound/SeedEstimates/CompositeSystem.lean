import OAI.AlgebraicGeometry.ZilberPink.Transport.TensorVariation.TupleVariation
import SectionConjecture.LogBound.MarkedCharts.HallFrames

/-!
# An integral system on the single generating line

For a tensor presentation take every occurrence of a primitive,
including repeats, along its assigned projection. A route of the
source gives all its images simultaneously.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix VariationTuple

variable {O : VariationTuple} {I : Type} [Fintype I] [DecidableEq I]
    {H : Hall} (V : TensorPresentation O I) (a : ∀ j, Pass H (O.U j))

abbrev projected (O : VariationTuple) (a : ∀ j, Pass H (O.U j)) (s : H.Mark) : O.Mark :=
  fun j => (a j).lift s

theorem projects {s t : H.Mark} (e : H.loc s = H.loc t) :
    O.Same (projected O a s) (projected O a t) :=
  fun j => congrArg (fun p => p.toRingHom) ((a j).overlaps e)

def projectedRoute (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) :
    O.Route (projected O a s) (projected O a t) :=
  fun j => (a j).sendLift s t r

private theorem dock_id {J : Hall} {x y : J.Pt} (e : x = y) :
    via (.id ℂ) (by rw [e]; rfl) = J.dock e := by
  subst y
  rw [via_id, Hall.dock_rfl]
  rfl

theorem projected_dock {s t : H.Mark} (e : H.loc s = H.loc t) :
    projectedRoute a s t (H.dock e) = (projects a e).route := by
  funext j
  change (a j).sendLift _ _ (H.dock e) = _
  unfold Pass.sendLift
  rw [(a j).send_dock]
  exact (dock_id ((a j).overlaps e)).symm

private theorem cont_padic : Continuous (padic (n := I)) := by
  obtain ⟨h,k⟩ := Units.continuous_iff.mp (show Continuous (fun m : GL I ℤ_[2] => m) from
    continuous_id)
  exact Units.continuous_iff.mpr
    ⟨continuous_matrix fun i j => continuous_subtype_val.comp (h.matrix_elem i j),
     continuous_matrix fun i j => continuous_subtype_val.comp (k.matrix_elem i j)⟩

private theorem map_int (g : GL I ℤ) :
    padic (integer ℤ_[2] g) = GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) (integer ℚ g) := by
  ext i j : 2
  exact (map_intCast (algebraMap ℤ_[2] ℚ_[2]) (g.val i j)).trans
    (map_intCast (algebraMap ℚ ℚ_[2]) (g.val i j)).symm

private theorem continuous_arm {J : Hall} (p : Pass H J) (s t : H.Mark) :
    Continuous (p.sendLift s t) :=
  p.continuous_send (p.loc_lift s).symm (p.loc_lift t).symm

private theorem continuous_projected (s t : H.Mark) :
    Continuous (projectedRoute a s t) := by
  apply continuous_pi
  intro j
  exact continuous_arm (a j) s t

private theorem projected_trans (s t u : H.Mark) (r : H.Route (H.loc s) (H.loc t))
    (r' : H.Route (H.loc t) (H.loc u)) :
    projectedRoute a s u (r.trans r') =
      (projectedRoute a s t r).then (projectedRoute a t u r') :=
  funext fun j => (a j).send_trans ((a j).loc_lift s).symm ((a j).loc_lift t).symm
    ((a j).loc_lift u).symm r r'

private theorem projected_sail (s t : H.Mark) (q : Path.Homotopic.Quotient s t) :
    PathInduced (projectedRoute a s t (H.sail (q.map H.loc))) :=
  fun j => ⟨q.map (a j).lift, (a j).sendLift_sail q⟩

/-- The rational change and the integral transport are those of the
whole presentation, with all projections taken on the same route. -/
def compositeSystem : ArithmeticSystem 2 H I where
  tr s t r := padic (V.tr (projectedRoute a s t r))
  shift _ _ e := integer ℚ (V.shift (projects a e))
  continuous_tr s t := cont_padic.comp (V.continuous_tr.comp (continuous_projected a s t))
  tr_trans s t u r r' := by
    rw [projected_trans a s t u r r', V.tr_then, map_mul]
  tr_sail s t q := by
    rw [V.tr_sail _ (projected_sail a s t q), map_one]
  tr_dock s t e := by
    rw [projected_dock, V.tr_shift]
    exact map_int _

theorem composite_integral : (compositeSystem V a).Integral :=
  fun s t r => ⟨V.tr (projectedRoute a s t r), rfl⟩

theorem composite_shift : (compositeSystem V a).BettiIntegral :=
  fun _ _ e => ⟨V.shift (projects a e), rfl⟩

theorem composite_proj (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) :
    (composite_integral V a).trZ s t r = V.tr (projectedRoute a s t r) := by
  apply ArithmeticSystem.Integral.up_injective
  rw [ArithmeticSystem.Integral.up_trZ]
  rfl

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
