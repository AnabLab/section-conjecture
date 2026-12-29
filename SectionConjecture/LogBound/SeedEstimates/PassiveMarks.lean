import SectionConjecture.LogBound.SeedEstimates.IssuedReturn

/-!
# Follow the stationary mark through the passive family

Trmark 194–212. Start with the actual mark at the displaced endpoint.
Lift the whole path backwards through that mark. Over each projected
face we use the path of its prescribed marks.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open scoped unitInterval

variable {Z : Hall} {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    {x y : Z.Mark}

/-- Project the same path on the face to a given path of marks. -/
theorem marked_sail (m : Z.A →+* R) {u v : R →+* ℂ}
    (i : u.comp m = (Z.loc x).toRingHom) (j : v.comp m = (Z.loc y).toRingHom)
    (θ : Path u v) (γ : Path x y)
    (along : ∀ t, (θ t).comp m = (Z.loc (γ t)).toRingHom) :
    send m i j (sail θ) = Z.sail ((Path.Homotopic.Quotient.mk γ).map Z.loc) :=
  (send_sail m i j θ ((γ.map Z.loc.continuous).map (forget Z).continuous) along).trans
    (sail_forget Z (γ.map Z.loc.continuous))

private theorem ground_along (p : I → Z.A →+* ℂ) (hp : Continuous p)
    (last : p 1 = (Z.loc y).toRingHom) (t : I) (a : Z.E) :
    p t (algebraMap Z.E Z.A a) = algebraMap Z.E ℂ a := by
  let f (u : I) := p u (algebraMap Z.E Z.A a)
  have fin : (Set.range f).Finite := by
    refine (Set.finite_range (fun g : Z.E →ₐ[ℚ] ℂ => g a)).subset ?_
    rintro _ ⟨u, rfl⟩
    exact ⟨((p u).comp (algebraMap Z.E Z.A)).toRatAlgHom, rfl⟩
  have h : IsPreconnected (Set.range f) := isPreconnected_range (continuous_points.mp hp _)
  have fixed : f t = f 1 := by
    by_contra ne
    exact h.infinite_of_nontrivial ⟨_, Set.mem_range_self t, _, Set.mem_range_self 1, ne⟩ fin
  refine fixed.trans ?_
  dsimp only [f]
  rw [last]
  exact (Z.loc y).commutes _

variable [Current]

/-- The family of rooted rays fixes the open mark at the middle
point through the prescribed end mark. This also identifies the
full projected route used to compare corrected prefixes. -/
theorem passive_marks (m : Z.A →+* W) (r : I → E.RootDiagram)
    (family : E.Family (fun t => (r t).ray))
    (last : (r 1).u.comp m = (Z.loc y).toRingHom)
    (θ : Path (r 0).x (r 1).x) (base : ∀ t, (r t).x = θ t) :
    ∃ (z : Z.Mark) (first : (r 0).u.comp m = (Z.loc z).toRingHom)
      (γ : Path z y), (∀ t, (r t).u.comp m = (Z.loc (γ t)).toRingHom) ∧
      send m first last (E.up (r 0).runs (r 1).runs (sail θ)) =
        Z.sail ((Path.Homotopic.Quotient.mk γ).map Z.loc) := by
  have cu := Edge.u_cont r family
  let u : Path (r 0).u (r 1).u := ⟨⟨_, cu⟩, rfl, rfl⟩
  let p (t : I) := (r t).u.comp m
  have hp : Continuous p := (compC m).continuous.comp cu
  let g : C(I, Z.Pt) := ⟨fun t => ⟨p t, ground_along p hp last t⟩,
    (Sol.continuous_iff _).mpr fun a => continuous_points.mp hp a⟩
  have endpt : Z.loc y = g 1 := Sol.ext (fun a => (RingHom.congr_fun last a).symm)
  have : ContractibleSpace I :=
    (convex_Icc (𝕜 := ℝ) 0 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  have : LocallyPathConnectedSpace I := (convex_Icc _ _).locallyPathConnectedSpace
  obtain ⟨v, hv, eq⟩ := (Z.mark_properties.1.existsUnique_continuousMap_lifts g 1 y endpt).exists
  let γ : Path (v 0) y := ⟨v, rfl, hv⟩
  have along (t : I) : (u t).comp m = (Z.loc (γ t)).toRingHom :=
    congrArg Sol.toRingHom (congrFun eq t).symm
  refine ⟨v 0, along 0, γ, along, ?_⟩
  rw [E.up_sail _ _ θ u (fun t => (r t).ray) rfl rfl ?_ family]
  · exact marked_sail m _ _ u γ along
  · intro t
    rw [← base]
    exact (r t).runs

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap
