import SectionConjecture.LogBound.SeedEstimates.RootedSweep

/-!
# Independence of the chosen marking at a fixed rooted endpoint

Trmark 187–220. Compare OAI Transport/Continuation/Interpolation.
The geometric endpoint and logarithm stay fixed. The frame may
change, provided the assignment uses its own transport matrix.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit Matrix
open scoped unitInterval Real

variable {O : VariationTuple} {φ : Move} {s τ : ℂ}
    {f : O.RayLift φ s τ} {H : Correction O} {r : ℝ}

open OAI.NumberTheory.Transcendence.Schanuel Circuit

variable {z : ℂ} (p q : End f H z)

private theorem fixed {A : Type} [CommRing A] {E : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ E] [Algebra E A]
    {g : I → A →+* ℂ} (hg : Continuous g) (u : I) (a : E) :
    g u (algebraMap E A a) = g 0 (algebraMap E A a) := by
  let v (i : I) := g i (algebraMap E A a)
  have small : (Set.range v).Finite := by
    apply (Set.finite_range (fun e : E →ₐ[ℚ] ℂ => e a)).subset
    rintro _ ⟨i, rfl⟩
    exact ⟨((g i).comp (algebraMap E A)).toRatAlgHom, rfl⟩
  by_contra h
  exact (isPreconnected_range (continuous_points.mp hg (algebraMap E A a))).infinite_of_nontrivial
    ⟨_, Set.mem_range_self u, _, Set.mem_range_self 0, h⟩ small

/-- On a connected ray, the face data and the coordinate functions
determine the whole ring map, including its field of constants. -/
theorem End.point_eq (j : O.J) {g : I → (O.B j).A →+* ℂ}
    (cont : Continuous g) (start : g 0 = (p.ray j).point 0)
    (coords : ∀ u i, g u ((O.B j).X i) = point f H z j u i) (u : I) :
    g u = (p.ray j).point u := by
  refine (O.B j).ext_ring (fun a => ?_) (fun i =>
    (coords u i).trans (p.point_X j u i).symm)
  rw [fixed cont u a, fixed (p.runs j).cont u a, start]

/-- A possible new marking of the endpoint changes neither the geometric
ray nor the logarithmic branch. The field of constants is fixed since
the path is connected and there are only finitely many embeddings. -/
theorem End.ray_eq (j : O.J) : p.ray j = q.ray j := by
  apply Ray.ext
  · exact funext (q.point_eq j (p.runs j).cont
      ((p.runs j).start.trans (q.runs j).start.symm) (p.point_X j))
  · exact funext fun u => (p.root j u).trans (q.root j u).symm

theorem End.same : O.Same p.mark q.mark := by
  intro j
  apply congrArg Sol.toRingHom ((O.B j).open.injective_coord ?_)
  funext i
  have e : (p.ray j).point 1 ((O.B j).X i) = (q.ray j).point 1 ((O.B j).X i) :=
    (p.point_X j 1 i).trans (q.point_X j 1 i).symm
  rw [(p.runs j).finish, (q.runs j).finish, RingHom.comp_apply, RingHom.comp_apply] at e
  rw [show (O.B j).edge.loc ((O.B j).X i) = (O.B j).open.X i from (O.B j).loc_X i] at e
  exact e

variable [Tangent.Current] {L : TensorBand} (V : TensorPresentation O L.n)

private theorem joined {R S : Type} [CommRing R] [CommRing S] (E : Edge R S)
    {x y a b c u v w} (m : E.Runs a x u) (n : E.Runs b y v) (k : E.Runs c y w)
    (d : Route x y) (eq : b = c) (endpt : v = w) :
    E.up m k d = (E.up m n d).trans (via (.id _) endpt) := by
  subst c w
  rw [via_id, Site.FPath.trans_refl]

theorem End.route_eq : q.route = p.route.then (p.same q).route :=
  funext fun j => joined _ (O.a j).runs (p.runs j) (q.runs j) _ (p.ray_eq q j) (p.same q j)

variable {k : ℝ} {a : ThermalData k} {t : Therm} {W : GridW a t} {C e : ℝ} {N : ℕ}

theorem End.raw :
    (p.paid V).rawSong W L.R =
      color (spool L (V.tr p.route))⁻¹ (neon V W p.mark) := by
  have eq : (p.paid V).moveZ = V.tr p.route := by
    have good : (p.paid V).Regular := ⟨V.positive _, _, rfl⟩
    exact Units.map_injective (Matrix.map_injective
      (FaithfulSMul.algebraMap_injective ℤ_[2] ℚ_[2])) good.move
  rw [color, ← map_inv, paint_spool, Smooth.rawSong, eq]
  rfl

theorem End.same_reading (grid : PairingBounds L V.B W C e N) :
    (p.paid V).rawSong W L.R = (q.paid V).rawSong W L.R := by
  have change : neon V W q.mark = color (imprint L (V.shift (p.same q))) (neon V W p.mark) := by
    rw [color, paint_imprint]
    exact grid.swing (V.positive _) (V.positive _) _ (V.isom _) (V.flag _)
  rw [p.raw V, q.raw V, change, ← color_mul, p.route_eq q, V.tr_then, V.tr_shift,
    map_mul, _root_.mul_inv_rev]
  exact congrArg (fun g => color g _) (inv_mul_cancel_right _ (imprint L (V.shift (p.same q)))).symm

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
