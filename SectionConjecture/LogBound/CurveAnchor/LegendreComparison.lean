import SectionConjecture.LogBound.CurveAnchor.LegendreSector
import SectionConjecture.LogBound.CurveAnchor.LegendreRows
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.CuspMeridians

/-!
# The two Legendre projections in the prescribed Kummer marking

At any mark of the face, the two coordinates equal the ray parameter
times functions with limits c and cy. Use the chosen logarithm of y
in the second multiplier. This fixes the off-diagonal entry exactly.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.CurveAnchor.Legendre

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Coefficients LegendreFamily
open Matrix Filter
open scoped unitInterval Topology Matrix.Norms.Elementwise

local notation "τ" => (2 * Real.pi * Complex.I : ℂ)

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {V : Panel 2 (line E).H Ix}

/-- One and the same choice of Betti marking for both factors. -/
structure Frame (V : Panel 2 (line E).H Ix) where
  A : LogSector V
  coord_eq : ∀ᶠ z in high, coord (A.mark z) = Puiseux.q z
  residue : A.N = A.C.val * (τ • -num 0) * A.C⁻¹.val
  T : GL Ix ℚ
  rational : T.val.map (algebraMap ℚ ℂ) = 1 + A.N
  shift : ∀ᶠ z in high, ∃ e, V.shift (A.mark z) (A.mark (z+1)) e = T

/-- Any prescribed marking of the sector gives such a frame, in
particular the one used to mark the finite sheets. -/
theorem frameAt (h : IsLegendre V) (a : ℂ → (line E).H.Mark)
    (ha : ∀ᶠ z in high, ContinuousAt a z)
    (hq : ∀ᶠ z in high, coord (a z) = Puiseux.q z) :
    ∃ F : Frame V, F.A.mark = a := by
  obtain ⟨A, rfl, hr, step⟩ := sector h a ha hq
  have ht := positive_turn A hq step
  obtain ⟨z,e,he⟩ := ht.exists
  refine ⟨⟨A, hq, hr, V.shift _ _ e, he, ?_⟩, rfl⟩
  filter_upwards [ht] with w hw
  obtain ⟨d, hd⟩ := hw
  exact ⟨d, Units.ext (Matrix.map_injective (algebraMap ℚ ℂ).injective (hd.trans he.symm))⟩

/-- The meridian at zero supplies a frame. -/
theorem frame (h : IsLegendre V) : Nonempty (Frame V) := by
  obtain ⟨a, _, ha, hq⟩ := meridian V 0
  obtain ⟨F, _⟩ := frameAt h a ha.cont (by
    filter_upwards [hq] with z hz
    exact hz.trans ((zero_add _).trans (q_eq_exp z)))
  exact ⟨F⟩

variable {D U : Hall} {e : Edge D.A U.A} {x : D.Pt}
    (F : Frame V) (a : MarkedRay U e x.toRingHom)

/-- The exact identities of the coordinates suffice on a final interval. -/
theorem covers (f : Pass U (line E).H) (w : I → ℂ) (c : ℂ)
    (hw : Continuous w) (h0 : w 0 = Complex.exp c)
    (hx : ∀ᶠ i in 𝓝[>] (0 : I), coord (f.lift (a.lift i)) = a.ray.point i e.t * w i) :
    F.A.Covers a f w c := by
  obtain ⟨h, hz, _⟩ := rayLog_properties a w c hw h0
  refine ⟨hw, h0, ?_⟩
  filter_upwards [h, hx, hz.eventually F.coord_eq] with i hi hxi he
  exact loc_of_eq (hxi.trans (hi.2.symm.trans he.symm))

/-- The projected period matrix is the prescribed Kummer matrix on
every column of the Hom. Both rational changes are actual shifts from
the arbitrary marks at positive ray times to the chosen cusp sector. -/
theorem compare (f g : Pass U (line E).H) (u v : I → ℂ) (c z : ℂ)
    (hu : Continuous u) (hv : Continuous v)
    (hc : u 0 = Complex.exp c) (hz : v 0 = Complex.exp (c + z))
    (hx : ∀ᶠ i in 𝓝[>] (0 : I), coord (f.lift (a.lift i)) = a.ray.point i e.t * u i)
    (hy : ∀ᶠ i in 𝓝[>] (0 : I), coord (g.lift (a.lift i)) = a.ray.point i e.t * v i) :
    ∃ (B₁ B₂ : GL Ix ℚ),
      F.A.Changes a f u c B₁ ∧ F.A.Changes a g v (c + z) B₂ ∧ ∀ X : Sq,
      Tendsto (fun i => rows F.A.N
        ((GeneralLinearGroup.map (algebraMap ℚ ℂ) B₂ * V.P (g.lift (a.lift i))).val * X *
          (GeneralLinearGroup.map (algebraMap ℚ ℂ) B₁ * V.P (f.lift (a.lift i)))⁻¹.val))
        (𝓝[>] 0) (𝓝 (!![τ, 0; z, 1] *ᵥ rows (-num 0) X)) := by
  obtain ⟨B₂, B₁, h₂, h₁, h⟩ := F.A.compare a g v (c + z) F.A f u c
    (covers F a g v _ hv hz hy) (covers F a f u _ hu hc hx) (rows F.A.N) (balances _)
  refine ⟨B₁, B₂, h₁, h₂, fun X => ?_⟩
  have lim := h X
  dsimp only at lim
  rw [add_sub_cancel_left, period_rows _ _ F.residue F.A.square] at lim
  exact lim


/-- The actual ratio correcting the logarithm stored on a ray. -/
def factor (u v : e.A) (i : I) : ℂ := a.ray.point i u / a.ray.point i v

private lemma factor_cont (u v : e.A) (hv : IsUnit v) : Continuous (factor a u v) :=
  (continuous_points.mp a.runs.cont u).div (continuous_points.mp a.runs.cont v)
    (fun i => (hv.map (a.ray.point i)).ne_zero)

private lemma factor_zero (u v : e.A) (hv : e.base v = 1) :
    factor a u v 0 = x (e.base u) := by
  rw [factor, a.runs.start, RingHom.comp_apply, RingHom.comp_apply, hv, map_one, div_one]
  rfl

private lemma factor_eq (f : Pass U (line E).H) (u v : e.A) (hv : IsUnit v)
    (h : f.ψ ((line E).X ()) * e.loc v = e.loc (e.t * u)) :
    ∀ᶠ i in 𝓝[>] (0 : I), coord (f.lift (a.lift i)) = a.ray.point i e.t * factor a u v i := by
  filter_upwards [self_mem_nhdsWithin] with i hi
  rw [factor, ← mul_div_assoc, eq_div_iff (hv.map (a.ray.point i)).ne_zero, a.loc i hi,
    RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, coord, f.eval_lift,
    RingHom.comp_apply, ← map_mul, h, map_mul, map_mul]

/-- Apply the comparison on the original linked edge. The equations
are those of the two Legendre maps, with the denominator of the
second map kept in the ambient ring. -/
theorem of_equations (f g : Pass U (line E).H)
    (w k y δ d : e.A) (hd : IsUnit d) (hd0 : e.base d = 1)
    (hδ : IsUnit δ) (hδ0 : e.base δ = 1) (ht : e.t = w * δ)
    (hx : f.ψ ((line E).X ()) = e.loc (k * w))
    (hy : g.ψ ((line E).X ()) * e.loc d = e.loc (k * w * y))
    (c z : ℂ) (hc : x (e.base k) = Complex.exp c) (hz : x (e.base y) = Complex.exp z) :
    ∃ (B₁ B₂ : GL Ix ℚ),
      F.A.Changes a f (factor a k δ) c B₁ ∧ F.A.Changes a g (factor a (k * y) (d * δ)) (c + z) B₂ ∧
      ∀ X : Sq, Tendsto (fun i => rows F.A.N
        ((GeneralLinearGroup.map (algebraMap ℚ ℂ) B₂ * V.P (g.lift (a.lift i))).val * X *
          (GeneralLinearGroup.map (algebraMap ℚ ℂ) B₁ * V.P (f.lift (a.lift i)))⁻¹.val))
        (𝓝[>] 0) (𝓝 (!![τ, 0; z, 1] *ᵥ rows (-num 0) X)) := by
  refine compare F a f g _ _ c z (factor_cont a k δ hδ)
    (factor_cont a (k * y) (d * δ) (hd.mul hδ)) ((factor_zero a k δ hδ0).trans hc) ?_
    (factor_eq a f k δ hδ ?_) (factor_eq a g (k * y) (d * δ) (hd.mul hδ) ?_)
  · rw [factor_zero _ _ _ (by rw [map_mul, hd0, hδ0, one_mul]), map_mul, map_mul, hc, hz,
      Complex.exp_add]
  · rw [hx, ← map_mul, ht]
    congr 1
    ring
  · rw [map_mul e.loc d, ← mul_assoc, hy, ← map_mul, ht]
    congr 1
    ring

end SectionConjecture.LogBound.CurveAnchor.Legendre
