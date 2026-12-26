import SectionConjecture.LogBound.SeedEstimates.MarkedLoops
import OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration.PuncturedLines
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration.ChangeSlotProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.ChangeProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameBoundsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameProof

/-!
# Written transports on a marked cover

For each edge in Section 21 use the same cover for all replicas
and the same two moving endpoints in both directions. Evaluate
the two rectangular frames on that cover and then compare with
the arithmetic page labels.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open Arena ShearCalibration AnnularComparison SurfaceMetric
open Transport
open Puiseux MarkedCharts MovingGates Adapter
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates Seating
open scoped Grid Alphabet UpperHalfPlane Topology

variable {S : Bottom} {M : MarkedChart S}

/-- The diagonal construction has algebraic coefficients only
in the form of ones. In particular its frame laws work at every
point of the moving base, including in the Taylor rings. -/
theorem live_marked (M : MarkedChart S) (σ : qbar →+* ℂ) (x : M.F.A →+* ℂ) :
    Jet.Live S.C M.F M.frame.kit σ x := by
  have := CompositeHeights.countable_cage S.C
  have laws := Jet.DiagonalFrame.of_prerequisites.laws M.frame
  have ev {R : Type} [CommRing R] (φ : qbar →+* R) (y : M.F.A →+* R) :
      Jet.price φ y ∘ (fun u => [(1, u)]) = y := by
    ext; simp [Jet.price]
  have key {R : Type} [CommRing R] (φ : qbar →+* R) (y : M.F.A →+* R) :
      M.frame.kit.Sound (Jet.price φ y) ∧ ∀ g,
        M.frame.kit.Deck g (Jet.price φ y) (Jet.price φ (M.F.push g y)) := by
    simp only [Jet.Diagonal.kit, Jet.Parts.map_sound_iff, Jet.Parts.map_deck_iff, ev]
    exact ⟨laws.sound.map y, fun g => (laws.deck g).map y⟩
  exact ⟨(key σ x).1, (key σ x).2, fun s => (key _ (Jet.slide S.C M.F x s)).1,
    fun g s => by
      rw [Jet.cut, Jet.cut, Jet.slide_push]
      exact (key _ (Jet.slide S.C M.F x s)).2 g⟩

section Cover

variable [Digit] {U : TopologicalSpace.Opens ℂ} {p : ℍ → U}
    {X : Type} [PeriodBounds.Alphabet X]

/-- The given marked component on a roof of the punctured line.
The representation is in home labels, on one pair of registers. -/
structure ChartCover (M : MarkedChart S) (p : ℍ → U) (X : Type) where
  base : S.A →+* ℂ
  r : Roof p
  u : Jet.Buoy S.C M.F base r
  ρ : M.G →* Equiv.Perm (X × X)
  C : ℕ

namespace ChartCover

variable {F : ThermalInput} (c : ChartCover M p X) (σ : qbar →+* ℂ)

/-- The single lifted limit is common to every replica. -/
structure Vertex (F : ThermalInput) where
  base : ℍ
  lift : ℕ → F.ι → c.r.T
  tends (n : ℕ) : Tendsto (lift n) F.C.mood.U (𝓝 (c.r.q base))

/-- A vertex held fixed through every replica and every page. -/
def fixed (F : ThermalInput) (x : ℍ) : c.Vertex F where
  base := x
  lift _ _ := c.r.q x
  tends _ := tendsto_const_nhds

/-- A moving vertex in a local section of the covering.
Convergence is required only for the base coordinates. -/
def moving (x : ℍ) (localLift : ℂ → c.r.T)
    (cont : ContinuousAt localLift (p x)) (center : localLift (p x) = c.r.q x)
    (z : ℕ → F.ι → ℂ) (hz : ∀ n, Tendsto (z n) F.C.mood.U (𝓝 (p x : ℂ))) :
    c.Vertex F where
  base := x
  lift n := localLift ∘ z n
  tends n := by rw [← center]; exact cont.tendsto.comp (hz n)

/-- Amplify the same representation onto each page. -/
def action (l : ℕ) : M.G →* Equiv.Perm (Joint l X X) where
  toFun g := pageBoth id (c.ρ g) l
  map_one' := by rw [map_one, pageBoth_one]
  map_mul' g h := by rw [map_mul, pageBoth_mul]

/-- Action on a single pair of registers, before replication. -/
def monodromy : deck p →* Equiv.Perm (X × X) :=
  c.ρ.comp (c.u.ι.comp c.r.ψ)

/-- The rectangular matrices use the two lifted evaluations
at each sampled page, with the same intermediate multiplier. -/
def transport (η : ℝ) (x y : c.Vertex F) : LoopOperators F η X X :=
  fun n i => step σ (c.action (pageLen F.B n i)) (parts F η n i) (c.C * parts F η n i)
    (c.u.eval (x.lift n i)) (c.u.eval (y.lift n i))

/-- A single dictionary for the given component gives all the
Taylor identities and all the frame bounds for this leg. -/
theorem leg {η D : ℝ} (x y : c.Vertex F) (hc : 1 ≤ c.C) (hd : (c.C : ℝ) ≤ D) :
    Leg F η p c.monodromy x.base y.base D (c.transport σ η x y) := by
  obtain ⟨b, read⟩ := Jet.Anchorage.holds.reads c.u (fun a => live_marked M σ (c.u.eval a))
  refine ⟨c.r, c.ρ.comp c.u.ι, fun _ => rfl, fun n =>
    ⟨c.C, hc, hd, b, true, x.lift n, y.lift n, x.tends n, y.tends n, ?_⟩⟩
  refine .of_forall fun i => ?_
  let ρ := c.action (pageLen F.B n i)
  exact ⟨_, _, _, _, _, read.covers ρ, read.step ρ (x.lift n i) (y.lift n i)
    true (parts F η n i) (c.C * parts F η n i)⟩

/-- The arithmetic action in the labelling of the principal
register. Its inverse permutation is the row shear convention. -/
def arithmetic (s : Equiv.Perm X) (l : ℕ) : M.G →* Equiv.Perm (Joint l X X) :=
  (MulAut.conj (pageBoth id (s.prodCongr (Equiv.refl X)) l)⁻¹).toMonoidHom.comp
    (c.action l)

/-- Intertwining by the main permutation, amplified to every
mode. The statement holds before passage to the cloud. -/
theorem relabel (s : Equiv.Perm X) (l d m : ℕ) (x y : M.F.A →+* ℂ) :
    backbeat (l := l) (Y := X) s (step σ (c.action l) d m x y) =
      step σ (c.arithmetic s l) d m x y := by
  let e := pageBoth id (s.prodCongr (Equiv.refl X)) l
  have comm (g : M.G) : (c.arithmetic s l g).pmat ℂ * (e⁻¹).pmat ℂ =
      (e⁻¹).pmat ℂ * (c.action l g).pmat ℂ := by
    rw [← OAI.Analysis.PermutationMatrix.pmat_mul_perm,
      ← OAI.Analysis.PermutationMatrix.pmat_mul_perm]
    change (e⁻¹ * c.action l g * (e⁻¹)⁻¹ * e⁻¹).pmat ℂ = _
    rw [mul_assoc, inv_mul_cancel, mul_one]
  have moves : Jet.Moves S.C M.F M.frame.kit σ x y true d m (c.action l) :=
    Jet.Change.of_prerequisites.moves
  exact (Jet.turn_of (moves.intertwine (c.arithmetic s l) _ comm)).symm

theorem onPage_eq (s : Equiv.Perm X) (η : ℝ) (x y : c.Vertex F) (n : ℕ) (i : F.ι) :
    onPage F η s n i (c.transport σ η x y) =
      step σ (c.arithmetic s (pageLen F.B n i)) (parts F η n i) (c.C * parts F η n i)
        (c.u.eval (x.lift n i)) (c.u.eval (y.lift n i)) :=
  c.relabel σ s _ _ _ _ _

section Geometry

variable [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] [AddCommGroup X]
    {t : Therm} {D ε : ℝ} {L : ℕ} {x z : F.A X}

/-- A pair of cuts from one oval and the common marked cover. -/
def crossing (η : ℝ) {f : ℍ → F.A (X × X)} (oval : Oval t F.k D ε p c.monodromy f)
    (hc : 1 ≤ c.C) (hd : (c.C : ℝ) ≤ D) (v w : c.Vertex F)
    (e : Edges U (p v.base) (p w.base) D F.k) :
    Crossing F η t D ε (f v.base) (f w.base) where
  U := U
  p := p
  ρ := c.monodromy
  f := f
  a := v.base
  b := w.base
  source := rfl
  target := rfl
  oval := oval
  edge := e
  op b := if b then c.transport σ η w v else c.transport σ η v w
  out := c.leg σ v w hc hd
  ret := c.leg σ w v hc hd

/-- One geometric path on the punctured line. The shears
are tested at the field values before any residue choices. -/
structure Tour (t : Therm) (D ε : ℝ) (L : ℕ) (x z : F.A X) where
  pos : 1 ≤ c.C
  size : (c.C : ℝ) ≤ D
  m : ℕ
  bound : 2*m+1 ≤ L
  f : ℍ → F.A (X × X)
  oval : Oval t F.k D ε p c.monodromy f
  v : Fin (m+1) → c.Vertex F
  edge (j : Fin m) : Edges U (p (v j.castSucc).base) (p (v j.succ).base) D F.k
  start : f (v 0).base = x ⊠ z
  stop : f (v (Fin.last m)).base = x ⊠ z
  shear : Fin (m+1) → Equiv.Perm (X × X)
  add (j a b) : shear j (a + b) = shear j a + shear j b
  move (j) : dist (run (shear j) (f (v j).base)) (f (v j).base) ≤ D

namespace Tour

variable {c} (u : c.Tour t D ε L x z)

/-- The route is independent of all choices of written witnesses
for the steps. Its operations are the evaluated jets themselves. -/
def circuit (η : ℝ) : CircuitPath F η t D ε L x z where
  m := u.m
  bound := u.bound
  before i := u.f (u.v i).base
  after i := u.f (u.v i).base
  start := u.start
  stop := u.stop
  shear := u.shear
  move j := ⟨u.oval.caps _, u.oval.caps _, u.add j, u.move j⟩
  cut j := c.crossing σ η u.oval u.pos u.size (u.v j.castSucc) (u.v j.succ) (u.edge j)

variable {P : Pool} {o : Extras} {d : ℕ}

/-- The arithmetic path, after evaluating its markings, uses
these lifts. This comparison mentions no matrix entries. The
price witnesses and the unevaluated series may vary by page. -/
inductive AtPage (s : Equiv.Perm X) (n : ℕ) (i : F.ι) :
    (y : MarkedPath P o d (Joint (pageLen F.B n i) X X)) →
      (Fin (y.n+1) → (y.M.F.A →+* ℂ)) → Prop where
  | mk {depth γ forth back} : AtPage s n i
      ⟨S, M, c.arithmetic s (pageLen F.B n i), u.m, depth,
        fun j => arithmeticShear (pageLen F.B n i) s (u.shear j),
        γ, c.C, forth, back⟩
      (fun j => c.u.eval ((u.v j).lift n i))

theorem matches_page (η : ℝ) (s : Equiv.Perm X) (n : ℕ) (i : F.ι)
    (y : MarkedPath P o d (Joint (pageLen F.B n i) X X))
    (γ : Fin (y.n+1) → (y.M.F.A →+* ℂ)) (h : u.AtPage s n i y γ) :
    (u.circuit σ η).Matches s n i y σ γ := by
  cases h
  refine ⟨rfl, fun _ => rfl, ?_, ?_⟩
  · intro j
    exact c.onPage_eq σ s η (u.v j.castSucc) (u.v j.succ) n i
  · intro j
    exact c.onPage_eq σ s η (u.v j.succ) (u.v j.castSucc) n i

end Tour

end Geometry

end ChartCover

end Cover

section Main

open Transport.PeriodCalibration

variable {U : TopologicalSpace.Opens ℂ} {p : ℍ → U}
    {k : ℝ} {a : ThermalData k} {b : TensorBand} {t : Therm} {D ε : ℝ}
    {c : ChartCover M p b.X}

/-- For monodromy on the main register alone the auxiliary grid
can be inserted with no extra price. -/
theorem main_oval {ρ : deck p →* Equiv.Perm b.X}
    (h : c.monodromy = (left b).comp ρ) {f : ℍ → a.c.fuel.A b.X}
    (o : Oval t k D ε p ρ f) (W : GridW a t) :
    Oval t k D ε p c.monodromy (fun j => f j ⊠ witness b W) := by
  have := Arena.Facts.holds
  have := Expo.FinitePricing.holds
  have := ArenaPricing.holds
  have := CoverDepthLaw.holds
  rw [h]
  refine o.map (isometry_pack_right (witness b W))
    (StateCross.wMap_right PreservesInterpolation.wMap_pack _) ?_
    (fun j => (o.caps j).pack (caps_witness ..)) (fun γ => left_add _ (o.sum γ))
  intro γ j
  rw [o.eqv, MonoidHom.comp_apply, run_left]

end Main

namespace HodgeState

open Transport.PeriodCalibration

variable {U : TopologicalSpace.Opens ℂ} {π : ℍ → U} {k : ℝ} {a : ThermalData k}
    {t : Therm} {B : Type} [Fintype B] {ι : B → Type}
    [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {R : B → ℕ → Type} {N : ℕ} {p : Plan R N} {z : B × Fin N}
    {W : GridW a t} {v : Marks ι R} {P : Pool} {o : Extras} {d L : ℕ}
    {s : Bool → ℝ} {σ : qbar →+* ℂ} {r η D δ : ℝ}
    {path : MarkedPath.Family P o d (band ι p z)}
    {θ : Spin} {c : ChartCover M π (p.M ι z)}

local notation "span" => Transport.TensorBand.span

/-- Supply the two endpoint tests and the geometric tour.
Identifying the lifted points on sampled pages suffices for
all the required comparisons, in both orientations. -/
def traversal (hr : MarkedPath.Converges path σ s)
    (low : t.width * √(width (AllReal (fun _ : Unit => ι z.1) →
      Word ((p.bin z).r.high 0))) ≤
      dist (home W (selected p v z θ) (p.bin z).r) (a.c.fuel.A.anchor _ t.l) +
        t.width * (r * √(Real.log k)))
    (high : t.width * √(width (AllReal (fun _ : Unit => ι z.1) →
      Word ((p.bin z).r.low 0))) ≤
      dist (home W (selected p v z θ) (p.bin z).r) (a.c.fuel.A.anchor _ t.u) +
        t.width * (r * √(Real.log k)))
    (u : c.Tour t D (δ*η) L (home W (selected p v z θ) (p.bin z).r)
      (witness (band ι p z) W))
    (read : ∀ n, ∀ᶠ (i : ℕ) in a.c.pod.b.U,
      u.AtPage (labels (selected p v z θ) (p.bin z).r).toEquiv n i
        (path (span n) i) (evalMarkings σ (P.tint s θ) (hr θ (span n) i))) :
    Traversal W v r η L D δ z path hr θ where
  low := low
  high := high
  route := u.circuit σ η
  marked n := (read n).mono fun i hi => u.matches_page σ η _ n i _ _ hi

end HodgeState

end
end SectionConjecture.LogBound.SeedEstimates
