import SectionConjecture.LogBound.MarkedCharts.OrderedLevel
import SectionConjecture.LogBound.SeedEstimates.HallColumns
import SectionConjecture.LogBound.SeedEstimates.IssuedReturn

/-!
# The return in the ordered frame

Trmark 188–220. The comparison on the cap, the horizontal columns and
the issued letters use the same level of the marked punctured line.
The frame at the endpoint is the one carried by its marked placement.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.Source

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit Matrix HodgeBounds
open DiagramBounds FourierGates VolumeComparison Puiseux ArchSlice
open MarkedCharts HallFrames
open scoped Alphabet

local instance : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    {b₀ b : R →+* ℂ} {u₀ u : W →+* ℂ} {a₀ a : Ray E.A}
    {C : Extension E} {h₀ : E.Runs a₀ b₀ u₀}
    {O : VariationTuple} {L : TensorBand} {V : TensorPresentation O L.n}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : ArchSlice.Wire L ℓ σ} {l : w.Letters} {α : l.Program}
    {H : Hall} {D : Cage H}
    {X : ArithmeticSystem 2 D.W L.n} {hX : X.Integral}
    {T : ∀ k : ℕ, Torsor D.W.A (GL L.n (ZMod (2 ^ k)))}
    (full : ∀ k, LevelTorsors.IsFrameTorsor hX.onAnchorZ k (T k))
    {n : ℕ}

/-- Use the two maps of the ordered chart. Pick one lift of the inverse
push of the starting frame before choosing any endpoint. -/
def of_level (C : Extension E) (h₀ : E.Runs a₀ b₀ u₀)
    (V : TensorPresentation O L.n) (n : ℕ) (α : l.Program)
    (o : Origin O) (y₀ : D.W.Mark) (map : D.W.A →+* W)
    (i : u₀.comp map = (D.W.loc y₀).toRingHom)
    (leg : ∀ j, (O.U j).A →+* W) (start : ∀ j, u₀.comp (leg j) = O.loc o.mark j)
    (lift : T n →+* C.K)
    (map_lift : lift.comp (algebraMap D.W.A (T n)) = (algebraMap W C.K).comp map)
    (pull : ∀ z : Sol (D.W.loc y₀).toRingHom (T n),
      ∃ m : Sol u₀ C.K, m.toRingHom.comp lift = z.toRingHom)
    (read : w.M.F.A →+* T n) (deck : GL L.n (ZMod (2 ^ n)) →* w.M.G)
    (push : ∀ g (v : T n →+* ℂ),
      w.M.F.push (deck g) (v.comp read) = ((T n).push g v).comp read)
    (reduce : ∀ {m : ℕ} (size : m ≤ n) (down : w.M.G →* GL L.n (ZMod (2 ^ m))),
      down.comp deck = LevelTorsors.reduce size → ∀ A : GL L.n ℤ_[2],
        down (deck (ArithmeticSystem.toDigitRing n A)) = ArithmeticSystem.toDigitRing m A)
    (size : L.R.len ≤ n) (down : α.down.comp deck = LevelTorsors.reduce size)
    (nom : w.M.MixedMarking w.U) (shift : w.M.G)
    (initial_shift : w.M.F.push shift (w.γ 0).1 = nom.1) :
    Source C h₀ V (chosen full) n α :=
  let first := start_frame V (chosen full) n o y₀ lift pull
  { o, y₀, map, i, leg, start, lift, map_lift, read, deck, push,
    reduce := reduce size α.down down
    m₀ := first.choose
    first := first.choose_spec
    nom, shift, initial_shift }

variable [ConnectedSpace (PrimeSpectrum E.A)] {φ : Transit.Move}
    {wet : w.Wet} {x θ : Circle} {s τ : ℂ} {f : O.RayLift φ s τ} {corr : Correction O}
    {Y : Type} [TopologicalSpace Y] {P : MarkedLines Y}
    {loc : Y → H.A →+* ℂ} {B : MarkedBlock P L.n} {t : Y}

/-- Apply the return to the same frames that carry the columns. Only the
placement of the prescribed endpoint is needed to identify the frame. -/
theorem hall_return (d : Source C h₀ V (chosen full) n α)
    (placement : Placement D P loc)
    (F : l.Frames wet α x B t)
    (frame : F.fr = fun y => ((full n).tag.frame (placement.mark y)).toRingHom.comp d.read)
    (D₀ : ArchChart B) (z : P.Y) (hz : P.base z = t)
    (angles : AtAngles ℓ x θ s τ) (p : End f corr (Puiseux.q τ))
    (h : E.Runs a b u) (base : φ.comp b₀ = b)
    (j : u.comp d.map = (D.W.loc (placement.mark z)).toRingHom)
    (finish : ∀ k, u.comp (d.leg k) = O.loc p.mark k) (m : Sol u C.K)
    (hp : d.Projects p (placement.mark z) h base j finish)
    (he : d.Evaluates h x θ m φ)
    (pair : D₀.B z = V.B) (flag : D₀.F z = V.F p.mark) :
    l.Return wet d.shift F D₀ θ (p.paid V) :=
  d.returns (wet := wet) x θ angles p h base (placement.mark z) j finish m hp he
    F D₀ z hz (congrFun frame z) pair flag

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.Source
