import SectionConjecture.LogBound.PlaneAnchor.StraightSection
import SectionConjecture.LogBound.PlaneAnchor.MarkedShift

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart.ZeroSection

open AlgebraicGeometry MvPolynomial
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Jacobi
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open scoped unitInterval

local notation "axis₀" => OAI.AlgebraicGeometry.ZilberPink.Transport.splice

/-- A single marked turn on the outer circle gives the same rational
shift on all inner circles, starting at the actual lifted points of the
positive ray. C2.5 of #2721 for trperiod, Lemma `lem:gen`. -/
theorem nested_turn [BettiMarkingLaws]
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι τ : Type} [Finite τ]
    {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    [Finite ι] {P : PlaneChart S z F} (D : P.ZeroSection) (x : S.H.Pt)
    (d : MarkedRay P.star.U.H (P.sectionEdge D.ρ D.h0 D.s) x.toRingHom)
    {n : Type} [Fintype n] [DecidableEq n] {X : Cell (SchFT P.star.U.H.A)}
    (w : Marking P.star.U.H n X 1) (hX : Compatible X) (M : Matrix n n ℚ)
    (hc : ContinuousOn d.ray.z (Set.Ioi 0))
    (hloc : ∀ i : I, 0 < i → P.coords (P.star.U.H.loc (d.lift i)) =
      eval₂Hom x.toRingHom (axis₀ (0 : τ → ℂ) (Puiseux.q (d.ray.z i))))
    (ok : ∀ i : I, 0 < i → ∀ j : I,
      eval₂ x.toRingHom (axis₀ (0 : τ → ℂ) (Puiseux.q (d.ray.z i + (j : ℂ)))) F ≠ 0)
    {t : P.star.U.H.Mark} (a : Path (d.lift 1) t)
    (ha : ∀ j, P.coords (P.star.U.H.loc (a j)) =
      eval₂Hom x.toRingHom (axis₀ (0 : τ → ℂ) (Puiseux.q (d.ray.z 1 + (j : ℂ)))))
    (e : P.star.U.H.loc (d.lift 1) = P.star.U.H.loc t)
    (shift : ∀ i, Marking.remark e (w.b (d.lift 1) i) = ∑ l, M l i • w.b t l) :
    ∀ i : I, 0 < i → ∃ (u : P.star.U.H.Mark) (γ : Path (d.lift i) u)
      (h : P.star.U.H.loc (d.lift i) = P.star.U.H.loc u),
      (∀ j, P.coords (P.star.U.H.loc (γ j)) =
        eval₂Hom x.toRingHom (axis₀ (0 : τ → ℂ) (Puiseux.q (d.ray.z i + (j : ℂ))))) ∧
      ∀ k, Marking.remark h (w.b (d.lift i) k) = ∑ l, M l k • w.b u l := by
  let one : Set.Ioi (0 : I) := ⟨1, (zero_lt_one : (0 : I) < 1)⟩
  -- The points of all the turns are one homotopy of the punctured ray.
  have hz : Continuous fun i : Set.Ioi (0 : I) => d.ray.z i := hc.domRestrict
  obtain ⟨y, hy, base, coord⟩ := P.lift_vertical x
    (fun v : I × Set.Ioi (0 : I) => axis₀ (0 : τ → ℂ) (Puiseux.q (d.ray.z v.2 + (v.1 : ℂ))))
    (continuous_pi fun i => by
      cases i with
      | none => exact Puiseux.continuous_q.comp ((hz.comp continuous_snd).add
          (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)))
      | some j => exact continuous_const)
    (fun v => Puiseux.q_ne _) (fun v => ok v.2 v.2.prop v.1)
  have hy' (v) : P.coords (y v) =
      eval₂Hom x.toRingHom (axis₀ (0 : τ → ℂ) (Puiseux.q (d.ray.z v.2 + (v.1 : ℂ)))) :=
    (FaceLocation.coords_eq_iff P (y v) x 0 _).mpr
      ⟨base v, fun j => coord v (some j), coord v none⟩
  -- Lift it to the marks, starting from the given ray.
  let s : C(Set.Ioi (0 : I), P.star.U.H.Mark) := ⟨fun i => d.lift i, d.cont.domRestrict⟩
  have start (i : Set.Ioi (0 : I)) : y (0, i) = P.star.U.H.loc (s i) :=
    P.coords_inj ((hy' (0, i)).trans (Eq.trans (by simp) (hloc i i.prop).symm))
  let Γ := P.star.U.H.covering.liftHomotopy ⟨y, hy⟩ s start
  have lifts (v) : P.star.U.H.loc (Γ v) = y v :=
    congrFun (P.star.U.H.covering.liftHomotopy_lifts ⟨y, hy⟩ s start) v
  have zero (i : Set.Ioi (0 : I)) : Γ (0, i) = d.lift i :=
    P.star.U.H.covering.liftHomotopy_zero ⟨y, hy⟩ s start i
  let r : C(Set.Ioi (0 : I), P.star.U.H.Mark) :=
    ⟨fun i => Γ (1, i), Γ.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have same (i : Set.Ioi (0 : I)) : P.star.U.H.loc (s i) = P.star.U.H.loc (r i) := by
    refine (start i).symm.trans (Eq.trans (P.coords_inj ?_) (lifts (1, i)).symm)
    rw [hy', hy']
    simp
  -- On the outer circle the lift is the given turn.
  have outer : t = r one := by
    have agree (j : I) : P.star.U.H.loc (Γ (j, one)) = P.star.U.H.loc (a j) :=
      P.coords_inj ((congrArg P.coords (lifts (j, one))).trans ((hy' _).trans (ha j).symm))
    have h := P.star.U.H.covering.eq_of_comp_eq (g₁ := fun j => Γ (j, one)) (g₂ := a)
      (Γ.continuous.comp (continuous_id.prodMk continuous_const)) a.continuous (funext agree) 0
      ((zero one).trans a.source.symm)
    exact ((congrFun h 1).trans a.target).symm
  have : PathConnectedSpace (Set.Ioi (0 : I)) := by
    have join (i : Set.Ioi (0 : I)) : Joined i one :=
      ⟨⟨⟨fun j => ⟨max i.val j, Set.mem_Ioi.mpr (lt_max_of_lt_left i.prop)⟩,
          (continuous_const.max continuous_id).subtype_mk _⟩,
        Subtype.ext (max_eq_left unitInterval.nonneg'),
        Subtype.ext (max_eq_right unitInterval.le_one')⟩⟩
    exact ⟨⟨one⟩, fun i j => (join i).trans (join j).symm⟩
  have move (v) (hv : t = v) (h : P.star.U.H.loc (d.lift 1) = P.star.U.H.loc v) (i) :
      Marking.remark h (w.b (d.lift 1) i) = ∑ l, M l i • w.b v l := by
    subst hv
    exact shift i
  have all := PlaneTest.marked_shift hX w s r same M one (move _ outer _)
  intro i hi
  exact ⟨r ⟨i, hi⟩, ⟨⟨fun j => Γ (j, ⟨i, hi⟩),
      Γ.continuous.comp (continuous_id.prodMk continuous_const)⟩, zero ⟨i, hi⟩, rfl⟩,
    same ⟨i, hi⟩, fun j => (congrArg P.coords (lifts (j, ⟨i, hi⟩))).trans (hy' _), all ⟨i, hi⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart.ZeroSection
