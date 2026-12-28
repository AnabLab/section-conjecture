import SectionConjecture.LogBound.SeedEstimates.IssuedTips
import SectionConjecture.LogBound.SeedEstimates.RootedSweep
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TorsorFrame
import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.BranchComparison
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.LogRay

/-!
# Returning from a generating line in the issued frame

Trmark 155–174 and 187–220. Choose the source on the actual line
once, including its comparison with the straight home. At each
prescribed root follow the nominated sheet on the cap, then read
the frame in the very same finite level.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit Matrix HodgeBounds
open DiagramBounds FourierGates VolumeComparison Puiseux ArchSlice
open scoped Alphabet

variable {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}

/-- Full finite level on the rooted open and its extension over the face.
Only injectivity at the chosen point of the open is needed below. -/
structure Extension (E : Edge R W) where
  J : Type
  [ring : CommRing J]
  [alg : Algebra E.A J]
  [fin : Module.Finite E.A J]
  [et : Algebra.Etale E.A J]
  K : Type
  [ringK : CommRing K]
  [algK : Algebra W K]
  [finK : Module.Finite W K]
  [etK : Algebra.Etale W K]
  inc : J →+* K
  comm : inc.comp (algebraMap E.A J) = (algebraMap W K).comp E.loc
  inj (v : W →+* ℂ) (y z : Sol v K) :
    y.toRingHom.comp inc = z.toRingHom.comp inc → y = z

attribute [instance] Extension.ring Extension.alg Extension.fin Extension.et
  Extension.ringK Extension.algK Extension.finK Extension.etK

variable [ConnectedSpace (PrimeSpectrum E.A)]
    {b₀ b : R →+* ℂ} {u₀ u : W →+* ℂ} {a₀ a : Ray E.A}
    (C : Extension E) (h₀ : E.Runs a₀ b₀ u₀) (h : E.Runs a b u)
    {φ : Transit.Move} (base : φ.comp b₀ = b)

def Extension.over {v : W →+* ℂ} (m : Sol v C.K) : Sol (v.comp E.loc) C.J :=
  ⟨m.toRingHom.comp C.inc, fun j => by
    rw [RingHom.comp_apply, show C.inc (algebraMap _ _ j) = _ from RingHom.congr_fun C.comm j]
    exact m.commutes _⟩

/-- Compare at the central point, with no deck chosen from endpoint data. -/
def Extension.Follows (h : E.Runs a b u) (m₀ : Sol u₀ C.K) (m : Sol u C.K)
    (φ : Transit.Move) : Prop :=
  let centre := EtalePathAction.sol (sail h₀.path).symm (C.over m₀)
  ∃ q : unitInterval → C.J →+* ℂ, q 0 = φ.comp centre.toRingHom ∧
    q 1 = (C.over m).toRingHom ∧ (∀ j, Continuous (fun t => q t j)) ∧
    ∀ t j, q t (algebraMap E.A C.J j) = h.path t j

/-- Pull the evaluated sheet back to the cap. Naturality on the
punctured chart, then the logarithmic lift formula, identify the
sheet on the whole arithmetic path. -/
theorem Extension.arrive [Current] [ConnectedSpace (PrimeSpectrum W)]
    {m₀ : Sol u₀ C.K} {m : Sol u C.K} (pass : C.Follows h₀ h m₀ m φ) :
    EtalePathAction.sol (E.up h₀ h (via φ base)) m₀ = m := by
  obtain ⟨q, start, last, cont, along⟩ := pass
  let a := EtalePathAction.sol (sail h₀.path).symm (C.over m₀)
  have move : φ.comp (b₀.comp E.base) = b.comp E.base := by
    rw [← RingHom.comp_assoc, base]
  let v : Sol (b.comp E.base) C.J := EtalePathAction.sol (via φ move) a
  have hv : v.toRingHom = φ.comp a.toRingHom :=
    EtalePathAction.sol_field (carrier φ move) a
  have run : EtalePathAction.sol (sail h.path) v = C.over m :=
    Transit.tracks h.path v (C.over m) q (start.trans hv.symm) last cont along
  apply C.inj
  have eq := EtalePathAction.natural E.loc (seat _ rfl) (seat _ rfl)
    C.inc C.comm (E.up h₀ h (via φ base)) (C.over m₀) m₀ rfl
  refine eq.symm.trans (congrArg (fun x : Sol (u.comp E.loc) C.J => x.toRingHom)
    (show _ = C.over m from ?_))
  change EtalePathAction.sol (send E.loc rfl rfl (E.up h₀ h (via φ base)))
    (C.over m₀) = C.over m
  rw [E.loc_up, send_via, EtalePathAction.sol_trans, EtalePathAction.sol_trans]
  exact run

local instance : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {O : VariationTuple} {s τ : ℂ} {f : O.RayLift φ s τ}
    {H : Correction O} {L : TensorBand} (V : TensorPresentation O L.n)
    (p : End f H (Puiseux.q τ))
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : ArchSlice.Wire L ℓ σ} {l : w.Letters} {wet : w.Wet} {α : l.Program}
    {Z : Hall} {X : ArithmeticSystem 2 Z L.n} {integral : X.Integral}
    (tower : ArithmeticSystem.TorsorFrame integral) (n : ℕ)

/-- The carried starting mark on the perturbed line. Its arms start
on exactly the original face, even though their tips at the reference
radius need not coincide with the straight ones. -/
structure Origin (O : VariationTuple) where
  mark : O.Mark
  ray (k : O.J) : Ray (O.B k).A
  runs (k) : (O.B k).edge.Runs (ray k) (O.a k).base.toRingHom (O.loc mark k)

def Origin.prefix (o : Origin O) : O.Route O.home o.mark :=
  fun k => (O.B k).edge.up (O.a k).runs (o.runs k) (.refl _)

omit [ConnectedSpace (PrimeSpectrum E.A)] in
/-- For a base change, it suffices to lift the inverse push of the
canonical frame. The choice precedes all angles and all endpoints. -/
theorem start_frame {K : Type} [CommRing K] [Algebra W K]
    (o : Origin O) (y₀ : Z.Mark) (lift : tower.T n →+* K)
    (pull : ∀ z : Sol (Z.loc y₀).toRingHom (tower.T n),
      ∃ m : Sol u₀ K, m.toRingHom.comp lift = z.toRingHom) :
    ∃ m₀ : Sol u₀ K, (tower.frame n y₀).toRingHom =
      (tower.T n).push (ArithmeticSystem.toDigitRing n (V.tr o.prefix))
        (m₀.toRingHom.comp lift) := by
  let g := ArithmeticSystem.toDigitRing n (V.tr o.prefix)
  obtain ⟨m, hm⟩ := pull ((tower.T n).pushSol g⁻¹ (tower.frame n y₀))
  refine ⟨m, ?_⟩
  rw [hm, Torsor.pushSol_toRingHom, ← Torsor.push_mul, mul_inv_cancel, Torsor.push_one]

/-- The maps of the line, its fixed lift and the actual readout at the
full finite level. In particular the nominated formal sheet, its change
from the issued sheet and the prefix are fixed before either angle. -/
structure Source (C : Extension E) (h₀ : E.Runs a₀ b₀ u₀)
    (V : TensorPresentation O L.n) (tower : ArithmeticSystem.TorsorFrame integral)
    (n : ℕ) (α : l.Program) where
  o : Origin O
  y₀ : Z.Mark
  map : Z.A →+* W
  i : u₀.comp map = (Z.loc y₀).toRingHom
  leg : ∀ j, (O.U j).A →+* W
  start : ∀ j, u₀.comp (leg j) = O.loc o.mark j
  lift : tower.T n →+* C.K
  map_lift : lift.comp (algebraMap Z.A (tower.T n)) = (algebraMap W C.K).comp map
  read : w.M.F.A →+* tower.T n
  deck : GL L.n (ZMod (2 ^ n)) →* w.M.G
  push (g) (v : tower.T n →+* ℂ) :
    w.M.F.push (deck g) (v.comp read) = ((tower.T n).push g v).comp read
  reduce (A) : α.down (deck (ArithmeticSystem.toDigitRing n A)) = reduceP L.R A
  m₀ : Sol u₀ C.K
  first : (tower.frame n y₀).toRingHom =
    (tower.T n).push (ArithmeticSystem.toDigitRing n (V.tr o.prefix)) (m₀.toRingHom.comp lift)
  nom : w.M.MixedMarking w.U
  shift : w.M.G
  initial_shift : w.M.F.push shift (w.γ 0).1 = nom.1

namespace Source

variable {C h₀ V tower n}
    (d : Source C (h₀ : E.Runs a₀ b₀ u₀) (V : TensorPresentation O L.n)
      (tower : ArithmeticSystem.TorsorFrame integral) n α)
    (y : Z.Mark) (j : u.comp d.map = (Z.loc y).toRingHom)
    (finish : ∀ k, u.comp (d.leg k) = O.loc p.mark k)

/-- The two geometric inputs to transport. The first is functoriality
of the integral system on the actual walks. The second is the unit
square on the two *corrected* rays only. -/
def Projects (h : E.Runs a b u) (base : φ.comp b₀ = b)
    (j : u.comp d.map = (Z.loc y).toRingHom)
    (finish : ∀ k, u.comp (d.leg k) = O.loc p.mark k) : Prop :=
  (∀ r : Tangent.Route u₀ u, integral.trZ d.y₀ y (send d.map d.i j r) =
    V.tr (x := d.o.mark) (y := p.mark) (fun k => send (d.leg k) (d.start k) (finish k) r)) ∧
  ∀ k, send (d.leg k) (d.start k) (finish k) (E.up h₀ h (via φ base)) =
    (O.B k).edge.up (d.o.runs k) (p.runs k) (via φ (f k).via)

/-- The nominated series evaluates to the continuation of the same
source sheet. Winding and horizontal displacement are prescribed by
the two issued angles, without taking a sector representative again. -/
def Evaluates (h : E.Runs a b u) (x θ : Circle) (m : Sol u C.K) (φ : Transit.Move) : Prop :=
  C.Follows h₀ h d.m₀ m φ ∧
  ∀ b, eval σ (w.palette (pair x θ)) (w.s.run (d.nom.1 b)) = m (d.lift (d.read b))

open scoped Real

/-- Use the whole logarithm, exactly phase plus the integral turn. -/
def AtAngles (ℓ : PrescribedBranch ℂ) (x θ : Circle) (s τ : ℂ) : Prop :=
  s = swirl (ℓ.S true) (pair x θ) ∧
  τ = HodgeMetric.logRay (ℓ.S false) +
    (((ℓ.d : ℕ) * Complex.arg ((pair x θ) false) / (2 * π)) : ℝ)

/-- Test at all angles with one fixed arithmetic source. -/
def Returns : Prop :=
  ∀ (x θ : Circle) {s τ : ℂ}, AtAngles ℓ x θ s τ →
  ∀ {f : O.RayLift φ s τ} {H : Correction O} (p : End f H (Puiseux.q τ))
    {b : R →+* ℂ} {u : W →+* ℂ} {a : Ray E.A}
    (h : E.Runs a b u) (base : φ.comp b₀ = b) (y : Z.Mark)
    (j : u.comp d.map = (Z.loc y).toRingHom)
    (finish : ∀ k, u.comp (d.leg k) = O.loc p.mark k) (m : Sol u C.K),
    d.Projects p y h base j finish → d.Evaluates h x θ m φ →
    ∀ {T : Type} [TopologicalSpace T] {P : MarkedLines T} {B : MarkedBlock P L.n}
      {t : T} (F : l.Frames wet α x B t) (D : ArchChart B) (z : P.Y),
      P.base z = t → F.fr z = (tower.frame n y).toRingHom.comp d.read →
      D.B z = V.B → D.F z = V.F p.mark →
      l.Return wet d.shift F D θ (p.paid V)

omit [ConnectedSpace (PrimeSpectrum E.A)] in
/-- The fixed prefix contributes on the right, just as in the
source-frame condition. Only the second route is projected. -/
theorem transport (hp : d.Projects p y h base j finish) :
    V.tr p.route = integral.trZ d.y₀ y (send d.map d.i j (E.up h₀ h (via φ base))) *
      V.tr d.o.prefix := by
  rw [hp.1, ← V.tr_then]
  apply congrArg V.tr
  funext k
  dsimp only [VariationTuple.Route.then, Origin.prefix, End.route]
  rw [hp.2]
  refine Eq.trans ?_ ((O.B k).edge.up_trans (O.a k).runs (d.o.runs k) (p.runs k)
    (.refl _) (via φ (f k).via))
  rw [Site.FPath.refl_trans]
  rfl

omit [ConnectedSpace (PrimeSpectrum E.A)] in
/-- The full section on the original adjusted frame torsor, evaluated
by the endpoint of the very lift used for the period calculation. -/
def continued (j : u.comp d.map = (Z.loc y).toRingHom)
    (m : Sol u C.K) : Sol (Z.loc y).toRingHom (tower.T n) :=
  ⟨m.toRingHom.comp d.lift, fun z => by
    rw [RingHom.comp_apply, show d.lift (algebraMap _ _ z) = _ from RingHom.congr_fun d.map_lift z]
    exact (m.commutes _).trans (RingHom.congr_fun j z)⟩

/-- The full transport and the issued reading share the same section.
The prefix acts before the endpoint transport. No injectivity of the
restriction to the issued chart is needed. -/
theorem full_frame (hp : d.Projects p y h base j finish)
    {x θ : Circle} {m : Sol u C.K} (he : d.Evaluates h x θ m φ) :
    let g := d.continued y j m
    (tower.T n).pushSol (ArithmeticSystem.toDigitRing n (V.tr p.route)) g =
      tower.frame n y ∧
    w.M.F.push d.shift (Wire.lift wet x θ 0) = g.toRingHom.comp d.read := by
  intro sectionAt
  let := E.conn
  let r := E.up h₀ h (via φ base)
  have moved : EtalePathAction.sol r d.m₀ = m := C.arrive h₀ h base he.1
  let r' : Z.Route (Z.loc d.y₀) (Z.loc y) := send d.map d.i j r
  let g := ArithmeticSystem.toDigitRing n (V.tr d.o.prefix)
  let read₀ := d.lift.comp ((tower.T n).act g⁻¹).toAlgHom.toRingHom
  have map₀ : read₀.comp (algebraMap Z.A (tower.T n)) = (algebraMap W C.K).comp d.map := by
    rw [← d.map_lift]
    ext a
    exact congrArg d.lift (((tower.T n).act g⁻¹).commutes a)
  have carried : (r'.sol (tower.frame n d.y₀)).toRingHom =
      (tower.T n).push g (m.toRingHom.comp d.lift) := by
    have eq := EtalePathAction.natural d.map (seat _ d.i) (seat _ j)
      read₀ map₀ r (tower.frame n d.y₀) d.m₀ d.first
    rw [moved] at eq
    exact eq
  have start : w.M.F.push d.shift (Wire.lift wet x θ 0) =
      (m.toRingHom.comp d.lift).comp d.read := by
    ext b
    have val := he.2 b
    rw [← d.initial_shift] at val
    exact val
  refine ⟨?_, start⟩
  have eq := congrArg Sol.toRingHom (tower.tr_frame n d.y₀ y r')
  rw [Torsor.pushSol_toRingHom, carried, ← Torsor.push_mul] at eq
  rw [d.transport h base p y j finish hp, map_mul]
  ext z
  exact DFunLike.congr_fun eq z

/-- Returning in the issued frame uses the reduction at the full
level. Projection to the requested band comes only afterwards. -/
theorem returns : d.Returns (φ := φ) (wet := wet) := by
  intro x θ s τ _ f H p b u a h base y j finish m hp he T _ P B t F D z
    location frame pair flag
  obtain ⟨full, start⟩ := d.full_frame h base p y j finish (wet := wet) hp he
  refine ⟨z, d.deck (ArithmeticSystem.toDigitRing n (V.tr p.route)), V.tr p.route, location,
    ?_, rfl, d.reduce _, pair, flag⟩
  rw [start, d.push, frame]
  exact congrArg (fun z => Sol.toRingHom z |>.comp d.read) full

end Source

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
