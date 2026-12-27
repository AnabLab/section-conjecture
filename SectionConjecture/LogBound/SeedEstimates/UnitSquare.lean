import OAI.AlgebraicGeometry.ZilberPink.Tangent.Paths
import OAI.AlgebraicGeometry.ZilberPink.Tangent.Diagram
import SectionConjecture.LogBound.CurveAnchor.FreeUnit

/-!
Tangential pullback for a generating line in #2721, #3672.
For a cusp coordinate w(1+wH), shrink so that 1+wH is a unit in the
ambient ring. Its normalized logarithm in turns vanishes on the face.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent
open scoped unitInterval

variable {R W R' W' : Type} [CommRing R] [CommRing W] [CommRing R'] [CommRing W']

/-- A map of edges with normalized transverse multiplier. -/
structure UnitSquare (E : Edge R W) (F : Edge R' W') where
  ambient : F.A →+* E.A
  face : R' →+* R
  openMap : W' →+* W
  e : ℕ := 1
  pos : 0 < e
  U : E.Aˣ
  one : E.base U = 1
  power : ambient F.t = E.t ^ e * U
  onFace : face.comp F.base = E.base.comp ambient
  onOpen : openMap.comp F.loc = E.loc.comp ambient

namespace UnitSquare
variable {E : Edge R W} {F : Edge R' W'} (f : UnitSquare E F)

/-- The normalized logarithm is continuous through the origin, even
though the logarithm of the transverse parameter itself is not. -/
structure Sends (a : Ray E.A) (b : Ray F.A) : Prop where
  point (i : I) : (a.point i).comp f.ambient = b.point i
  log : ∃ l : C(I, ℂ), l 0 = 0 ∧ (∀ i, Puiseux.q (l i) = a.point i f.U) ∧
    ∀ i, a.point i E.t ≠ 0 → b.z i = a.z i * f.e + l i

open Polynomial CurveAnchor

/-- A product by the multiplicative group with the face at δ = 1.
The smooth parameter of the product is the original parameter times δ. -/
private structure Product (F : Edge R' W') where
  P : Type
  [ring : CommRing P]
  D : Edge R' P
  i : F.A →+* D.A
  δ : D.A
  free : FreeUnit i δ
  param : D.t = i F.t * δ
  face : D.base.comp i = F.base
  one : D.base δ = 1
  cont (v : I × I → (D.A →+* ℂ)) :
    Continuous (fun j => (v j).comp i) → Continuous (fun j => v j δ) → Continuous v

attribute [local instance] Product.ring

private theorem point_cont {A B : Type} [CommRing A] [CommRing B] [Algebra A[X] B]
    [IsLocalization.Away (X : A[X]) B] (v : I × I → (B →+* ℂ))
    (h : Continuous (fun j => (v j).comp ((algebraMap A[X] B).comp C)))
    (d : Continuous (fun j => v j (algebraMap A[X] B X))) : Continuous v := by
  let i := algebraMap A[X] B
  have hp (p : A[X]) : Continuous (fun j => v j (i p)) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow]
      exact (continuous_points.mp h a).mul (d.pow n)
  apply continuous_points.mpr
  intro b
  obtain ⟨n,p,e⟩ := IsLocalization.Away.surj (X : A[X]) b
  have hn (j) : v j (i X) ^ n ≠ 0 :=
    (((IsLocalization.Away.algebraMap_isUnit (X : A[X]) (S := B)).map (v j)).pow n).ne_zero
  refine ((hp p).div (d.pow n) hn).congr fun j => ?_
  apply (div_eq_iff (hn j)).mpr
  simpa using! congrArg (v j) e.symm

private theorem away_map {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (t : A) [IsLocalization.Away t B] :
    letI := (algebraMap A B).toAlgebra
    IsLocalization.Away t B := by
  rw [toAlgebra_algebraMap]
  infer_instance

private theorem domain_connected (A : Type) [CommRing A] [IsDomain A] :
    ConnectedSpace (PrimeSpectrum A) := by infer_instance

private theorem product_exists [IsDomain F.A] (ht : F.t ≠ 0) : Nonempty (Product F) := by
  let B := Localization.Away (X : F.A[X])
  let i := algebraMap F.A[X] B
  let δ := i X
  let j := i.comp C
  have hf : FreeUnit j δ := FreeUnit.away i
    (away_map (B := B) (X : F.A[X]))
  obtain ⟨g, base, one⟩ := hf.lift F.base 1 isUnit_one
  let t := j F.t * δ
  let P := Localization.Away t
  let : IsDomain B := IsLocalization.Away.isDomain _ (X_ne_zero (R := F.A))
  have nz : t ≠ 0 := by
    have hj : j F.t ≠ 0 := by
      obtain ⟨r, hr, _⟩ := hf.lift (RingHom.id _) 1 isUnit_one
      intro he
      exact ht ((RingHom.congr_fun hr F.t).symm.trans ((congrArg r he).trans (map_zero r)))
    exact mul_ne_zero hj hf.unit.ne_zero
  let : IsDomain P := IsLocalization.Away.isDomain _ nz
  let D : Edge R' P := {
    A := B
    t := t
    base := g
    loc := algebraMap B P
    smooth := hf.smooth F.smooth
    zero := by
      rw [show t = _ from rfl, map_mul, show g (j F.t) = _ from RingHom.congr_fun base F.t,
        F.zero, zero_mul]
    away := away_map (B := P) t
    conn := domain_connected P }
  exact ⟨⟨P, D, j, δ, hf, rfl, base, one, point_cont⟩⟩

private def trivial (F : Edge R' W') : UnitSquare F F where
  ambient := .id _
  face := .id _
  openMap := .id _
  pos := one_pos
  U := 1
  one := by simp
  power := by simp
  onFace := rfl
  onOpen := rfl

namespace Product

variable (P : Product F)

private theorem proj_unit : IsUnit ((P.D.loc.comp P.i) F.t) := by
  have h := P.D.loc_unit
  rw [P.param, map_mul] at h
  exact isUnit_of_mul_isUnit_left h

private def proj : W' →+* P.P :=
  F.unlock _ P.proj_unit

private theorem proj_loc : P.proj.comp F.loc = P.D.loc.comp P.i :=
  F.unlock_comp _ _

private def atUnit {A : Type} [CommRing A] (g : F.A →+* A) (v : A) (h : IsUnit v) :=
  (P.free.lift g v h).choose

private theorem restrict {A : Type} [CommRing A] (g : F.A →+* A) (v : A) (h : IsUnit v) :
    (P.atUnit g v h).comp P.i = g := (P.free.lift g v h).choose_spec.1

private theorem unit_at {A : Type} [CommRing A] (g : F.A →+* A) (v : A) (h : IsUnit v) :
    P.atUnit g v h P.δ = v := (P.free.lift g v h).choose_spec.2

private def back (f : UnitSquare E F) := P.atUnit f.ambient _ f.U⁻¹.isUnit

/-- Assign δ the inverse unit. This cancels the multiplier before applying
strict naturality to the arithmetic path. -/
private def strict (f : UnitSquare E F) : E.Square P.D :=
  E.square (P.back f) f.face ⟨f.e, f.pos⟩ (by
    rw [P.param, map_mul, back, unit_at, show P.atUnit _ _ _ (P.i F.t) = _ from
      RingHom.congr_fun (P.restrict f.ambient _ f.U⁻¹.isUnit) F.t, f.power, mul_assoc,
      Units.mul_inv, mul_one]
    rfl) (by
    apply P.free.ext
    · rw [RingHom.comp_assoc, P.face, f.onFace, RingHom.comp_assoc, back, restrict]
    · rw [RingHom.comp_apply, P.one, map_one, RingHom.comp_apply, back, unit_at]
      have h := congrArg E.base (Units.mul_inv f.U)
      rwa [map_mul, f.one, one_mul, map_one, eq_comm] at h)

/-- Forgetting the extra coordinate gives the original open map. -/
private theorem forget (f : UnitSquare E F) :
    (P.strict f).openMap.comp P.proj = f.openMap := by
  apply F.loc_ext
  rw [RingHom.comp_assoc, P.proj_loc, ← RingHom.comp_assoc, (P.strict f).onOpen,
    RingHom.comp_assoc, f.onOpen]
  exact congrArg (RingHom.comp E.loc) (P.restrict f.ambient _ f.U⁻¹.isUnit)

variable {x' : R' →+* ℂ} {u' : W' →+* ℂ} {b : Ray F.A}
    (l : C(I, ℂ)) (hl : l 0 = 0)

/-- Move the unit to one continuously, keeping the lift of the argument. -/
private def angle (s i : I) : ℂ := ((s : ℝ) - 1 : ℂ) * l i

private def ray (b : Ray F.A) (s : I) : Ray P.D.A where
  point i := P.atUnit (b.point i) (Puiseux.q (angle l s i)) (isUnit_iff_ne_zero.mpr
    (Puiseux.q_ne _))
  z i := b.z i + angle l s i

private theorem ray_proj (s i : I) :
    ((P.ray l b s).point i).comp P.i = b.point i :=
  P.restrict _ _ (isUnit_iff_ne_zero.mpr (Puiseux.q_ne _))

private theorem ray_unit (s i : I) :
    (P.ray l b s).point i P.δ = Puiseux.q (angle l s i) :=
  P.unit_at _ _ (isUnit_iff_ne_zero.mpr (Puiseux.q_ne _))

private theorem ray_param (s i : I) :
    (P.ray l b s).point i P.D.t = b.point i F.t * Puiseux.q (angle l s i) := by
  rw [P.param, map_mul, P.ray_unit]
  exact congrArg (· * _) (RingHom.congr_fun (P.ray_proj (b := b) l s i) F.t)

private theorem on_family (h : F.Runs b x' u') : P.D.Family (P.ray l b) := by
  have hc : Continuous (fun p : I × I => angle l p.1 p.2) := by unfold angle; fun_prop
  refine ⟨P.cont _ ?_ ?_, ?_⟩
  · simp_rw [P.ray_proj]
    exact h.cont.comp continuous_snd
  · simp_rw [P.ray_unit]
    exact Puiseux.continuous_q.comp hc
  · refine ContinuousOn.add (h.arg.comp continuous_snd.continuousOn ?_) hc.continuousOn
    intro p hp
    change (P.ray l b p.1).point p.2 P.D.t ≠ 0 at hp
    rw [P.ray_param] at hp
    exact left_ne_zero_of_mul hp

private theorem good_tip (h : F.Runs b x' u') (s : I) :
    IsUnit ((P.ray l b s).point 1 P.D.t) := by
  rw [P.ray_param, h.finish]
  exact (F.loc_unit.map u').mul (isUnit_iff_ne_zero.mpr (Puiseux.q_ne _))

private def tip (h : F.Runs b x' u') (s : I) : P.P →+* ℂ :=
  P.D.unlock _ (P.good_tip l h s)

private theorem tip_eq (h : F.Runs b x' u') (s : I) :
    (P.tip l h s).comp P.D.loc = (P.ray l b s).point 1 := P.D.unlock_comp _ _

private theorem tip_proj (h : F.Runs b x' u') (s : I) :
    (P.tip l h s).comp P.proj = u' := by
  apply F.loc_ext
  rw [RingHom.comp_assoc, P.proj_loc, ← RingHom.comp_assoc, P.tip_eq, P.ray_proj, h.finish]

private theorem tip_cont (h : F.Runs b x' u') : Continuous (P.tip l h) := by
  apply P.D.loc_cont
  simp_rw [P.tip_eq]
  exact (P.on_family l h).cont.comp (continuous_id.prodMk continuous_const)

include hl in
private theorem runs (h : F.Runs b x' u') (s : I) :
    P.D.Runs (P.ray l b s) x' (P.tip l h s) := by
  refine ⟨?_, (P.tip_eq l h s).symm, ?_, ?_, ?_⟩
  · apply P.free.ext
    · rw [P.ray_proj, h.start, RingHom.comp_assoc, P.face]
    · rw [P.ray_unit, RingHom.comp_apply, P.one]
      simp [angle, hl, Puiseux.q]
  · exact (P.on_family l h).cont.comp (continuous_const.prodMk continuous_id)
  · have hc : Continuous (angle l s) := by unfold angle; fun_prop
    refine (h.arg.mono ?_).add hc.continuousOn
    intro i hi
    change (P.ray l b s).point i P.D.t ≠ 0 at hi
    rw [P.ray_param] at hi
    exact left_ne_zero_of_mul hi
  · intro i hi
    rw [P.ray_param] at hi ⊢
    exact (Puiseux.q_add ..).trans (congrArg (· * _) (h.exp i (left_ne_zero_of_mul hi)))

variable {x : R →+* ℂ} {u : W →+* ℂ} {a : Ray E.A}

private theorem at_one : (P.strict (trivial F)).Sends b (P.ray l b 1) := by
  constructor
  · intro i
    change (b.point i).comp (P.back (trivial F)) = _
    apply P.free.ext
    · rw [RingHom.comp_assoc, back, restrict, P.ray_proj]
      rfl
    · rw [RingHom.comp_apply, back, unit_at, P.ray_unit]
      simp [angle, trivial, Puiseux.q]
  · intro i _
    change b.z i + angle l 1 i = b.z i * ((1 : ℕ) : ℂ)
    simp [angle]

private theorem at_zero (f : UnitSquare E F) (point : ∀ i, (a.point i).comp f.ambient = b.point i)
    (unit : ∀ i, Puiseux.q (l i) = a.point i f.U)
    (branch : ∀ i, a.point i E.t ≠ 0 → b.z i = a.z i * f.e + l i) :
    (P.strict f).Sends a (P.ray l b 0) := by
  constructor
  · intro i
    change (a.point i).comp (P.back f) = _
    apply P.free.ext
    · rw [RingHom.comp_assoc, back, restrict, P.ray_proj, point]
    · rw [RingHom.comp_apply, back, unit_at, P.ray_unit]
      apply mul_left_cancel₀ (Puiseux.q_ne (l i))
      rw [← Puiseux.q_add, unit, ← map_mul, Units.mul_inv, map_one]
      simp [angle, Puiseux.q]
  · intro i hi
    change b.z i + angle l 0 i = a.z i * f.e
    rw [branch i hi]
    simp [angle]

private theorem ends (f : UnitSquare E F) (h : E.Runs a x u) (k : F.Runs b x' u') (s : I)
    (e : (P.strict f).Sends a (P.ray l b s)) :
    u.comp (P.strict f).openMap = P.tip l k s := by
  apply P.D.loc_ext
  rw [RingHom.comp_assoc, (P.strict f).onOpen, ← RingHom.comp_assoc,
    ← h.finish, e.point, P.tip_eq]

include hl in
private theorem bridge [Current] (h : F.Runs b x' u') :
    send P.proj (P.tip_proj l h 0) (P.tip_proj l h 1)
      (P.D.up (P.runs l hl h 0) (P.runs l hl h 1) (.refl _)) = .refl _ := by
  let q : Path (P.tip l h 0) (P.tip l h 1) :=
    ⟨⟨P.tip l h, P.tip_cont l h⟩, rfl, rfl⟩
  rw [← sail_refl, P.D.up_sail _ _ _ q (P.ray l b) rfl rfl (P.runs l hl h)
    (P.on_family l h)]
  exact (send_sail _ _ _ q (Path.refl u') (P.tip_proj l h)).trans (sail_refl _)

/-- Compare two choices of lifted coordinates. On each side of
the arithmetic path the vertical comparison projects to a constant. -/
private theorem compare [Current] {x y : R' →+* ℂ} {u v : W' →+* ℂ}
    {a b c d : Ray P.D.A} {u₀ u₁ v₀ v₁ : P.P →+* ℂ}
    (h₀ : P.D.Runs a x u₀) (h₁ : P.D.Runs b x u₁)
    (k₀ : P.D.Runs c y v₀) (k₁ : P.D.Runs d y v₁)
    (i : u₀.comp P.proj = u) (j : u₁.comp P.proj = u)
    (s : v₀.comp P.proj = v) (t : v₁.comp P.proj = v)
    (left : send P.proj i j (P.D.up h₀ h₁ (.refl _)) = .refl _)
    (right : send P.proj s t (P.D.up k₀ k₁ (.refl _)) = .refl _) (p : Route x y) :
    send P.proj i s (P.D.up h₀ k₀ p) = send P.proj j t (P.D.up h₁ k₁ p) := by
  have eq : (P.D.up h₀ k₀ p).trans (P.D.up k₀ k₁ (.refl _)) =
      (P.D.up h₀ h₁ (.refl _)).trans (P.D.up h₁ k₁ p) := by
    rw [← P.D.up_trans h₀ k₀ k₁, ← P.D.up_trans h₀ h₁ k₁, Site.FPath.trans_refl,
      Site.FPath.refl_trans]
  have e := congrArg (send P.proj i t) eq
  rw [send_trans _ i s t, send_trans _ i j t, left, right, Site.FPath.trans_refl,
    Site.FPath.refl_trans] at e
  exact e

private theorem strict_eq [Current] (f : UnitSquare E F)
    {x y u v a b x' y' u' v' a' b' r w}
    (h : E.Runs a x u) (k : E.Runs b y v)
    (h' : P.D.Runs a' x' r) (k' : P.D.Runs b' y' w)
    (i : x.comp f.face = x') (j : y.comp f.face = y')
    (s : u.comp f.openMap = u') (t : v.comp f.openMap = v')
    (m : r.comp P.proj = u') (n : w.comp P.proj = v')
    (hr : u.comp (P.strict f).openMap = r) (hw : v.comp (P.strict f).openMap = w)
    (ha : (P.strict f).Sends a a') (hb : (P.strict f).Sends b b') (p : Route x y) :
    send f.openMap s t (E.up h k p) =
      send P.proj m n (P.D.up h' k' (send f.face i j p)) := by
  have sq := (P.strict f).send_up h k h' k' i j hr hw ha hb p
  refine Eq.trans ?_ (congrArg (send P.proj m n) sq)
  refine Eq.trans ?_ (send_send (P.strict f).openMap hr hw P.proj m n (E.up h k p)).symm
  exact send_congr (P.forget f).symm ..

end Product

/-- Compatibility for the same arithmetic path and all finite etale systems.
In the intended application F is a BoundaryPair edge. -/
theorem send_up [Current] [IsDomain F.A] (ht : F.t ≠ 0)
    {x y u v a b x' y' u' v' a' b'}
    (h : E.Runs a x u) (k : E.Runs b y v)
    (h' : F.Runs a' x' u') (k' : F.Runs b' y' v')
    (i : x.comp f.face = x') (j : y.comp f.face = y')
    (s : u.comp f.openMap = u') (t : v.comp f.openMap = v')
    (ha : f.Sends a a') (hb : f.Sends b b') (p : Route x y) :
    send f.openMap s t (E.up h k p) = F.up h' k' (send f.face i j p) := by
  obtain ⟨P⟩ := product_exists ht
  obtain ⟨l, hl, lv, la⟩ := ha.log
  obtain ⟨m, hm, mv, ma⟩ := hb.log
  have left := P.at_zero l f ha.point lv la
  have right := P.at_zero m f hb.point mv ma
  have start := P.at_one (b := a') l
  have finish := P.at_one (b := b') m
  refine (P.strict_eq f h k (P.runs l hl h' 0) (P.runs m hm k' 0) i j s t
    (P.tip_proj l h' 0) (P.tip_proj m k' 0) (P.ends l f h h' 0 left)
    (P.ends m f k k' 0 right) left right p).trans ?_
  refine (P.compare (P.runs l hl h' 0) (P.runs l hl h' 1) (P.runs m hm k' 0)
    (P.runs m hm k' 1) _ (P.tip_proj l h' 1) _ (P.tip_proj m k' 1)
    (P.bridge l hl h') (P.bridge m hm k') _).trans ?_
  have end_eq := P.strict_eq (trivial F) h' k' (P.runs l hl h' 1) (P.runs m hm k' 1)
    rfl rfl (u' := u') (v' := v') rfl rfl (P.tip_proj l h' 1) (P.tip_proj m k' 1)
    (P.ends l _ h' h' 1 start) (P.ends m _ k' k' 1 finish) start finish (send f.face i j p)
  dsimp only [trivial] at end_eq
  rw [send_id, send_id] at end_eq
  exact end_eq.symm

end UnitSquare

end SectionConjecture.LogBound.SeedEstimates
