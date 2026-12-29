import SectionConjecture.LogBound.SeedEstimates.RoomSquare
import SectionConjecture.LogBound.SeedEstimates.HotRead
import SectionConjecture.LogBound.SeedEstimates.ClosedTransfer
import SectionConjecture.LogBound.MarkedCharts.TableLevel
import SectionConjecture.LogBound.SeedEstimates.CapMotion
import SectionConjecture.LogBound.SeedEstimates.FrameVisits
import SectionConjecture.LogBound.SeedEstimates.CuspRail

/-!
# The hot tensor and the seed on a common desk

Trmark 188–211 and 299–318. The H instruction needs the finite comparison
on all loops at the chosen point. Use the same sheet for the initial
opening and the limiting deck action. The two maps into the desk ring
identify the face routes before the transport matrices are compared.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration Tangent Transport
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems EtalePathAction
open RootedSweep RoomCap GeneratingLine ArchSlice MarkedCharts HallFrames CuspLine
open HodgeBounds HodgeBounds.FourierGates VolumeComparison
open Transport.PeriodCalibration Puiseux LocalSplitting TraceCharts DiagramBounds MovingGates
open HodgeBounds.PuiseuxBounds (Room)
open scoped Grid Alphabet

local instance hotDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {I : Type} [Fintype I] [DecidableEq I] {N bound : ℕ}
    {F : FrameCover I N bound}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : ArchSlice.Wire ⟨FI.of I, K⟩ ℓ σ} (a : TablePoint F.G w)
    {H : Hall} (d : SectionPorts H F.O) (p : H.Mark)
    (r : Room w.S.c w.M.F w.M.e) [ConnectedSpace (PrimeSpectrum r.D)]

local notation "edge₀" => rooted F.C F.G.cusp ℓ.d
local notation "proj₀" => projection F.C F.G.cusp ℓ.d
local notation "rail₀" => rail F.C F.G.cusp ℓ.d a.table.base.toRingHom

/-- Compare two openings on the same room along a route between
their base points. Each opening retains its own prefix and frame. -/
theorem hot_along (full : FullRoom r) (hr : RoomCap.Reads r)
    (sq : ∀ i, UnitSquare (edge₀) (F.O.B i).edge)
    (maps : ∀ i, (proj₀).comp (F.f i).ψ = (sq i).openMap)
    {x : F.J.A →+* ℂ} {u : (edge F.C F.G.cusp).Deck ℓ.d →+* ℂ}
    {b : Ray (edge₀).A} (h : (edge₀).Runs b x u)
    {m : F.C.W.Mark} (i : u.comp (proj₀) = (F.C.W.loc m).toRingHom)
    (s : Origin (withArcs F.O (d.arcs p)))
    (hs : AtOrigin (O := F.O) sq x b (α := d.arcs p) s)
    (sx : s.mark = projected F.O F.f m)
    (j : r.D →+* (edge₀).A) (hj : j.comp (algebraMap (Polynomial w.S.A) r.D) = rail₀)
    (e : Sol ((x.comp (edge₀).base).comp j) r.E)
    (B : GL I ℤ_[2])
    (initial : let z := sol (sail (h.path.map (compC j).continuous)) e
      let v := (chosen F.G.full).frame a.n m
      ∃ hz, ((F.G.levels a.n).push (ArithmeticSystem.toDigitRing a.n (B * (F.A.tr s.prefix)⁻¹))
        v.toRingHom).comp a.table.read.toRingHom = RoomMarks.mark r z.toRingHom hz)
    {p' : H.Mark} {y : F.J.A →+* ℂ} {u' : (edge F.C F.G.cusp).Deck ℓ.d →+* ℂ}
    {b' : Ray (edge₀).A} (h' : (edge₀).Runs b' y u')
    {m' : F.C.W.Mark} (i' : u'.comp (proj₀) = (F.C.W.loc m').toRingHom)
    (s' : Origin (withArcs F.O (d.arcs p')))
    (hs' : AtOrigin (O := F.O) sq y b' (α := d.arcs p') s')
    (sx' : s'.mark = projected F.O F.f m')
    (e' : Sol ((y.comp (edge₀).base).comp j) r.E)
    (B' : GL I ℤ_[2])
    (last : let z := sol (sail (h'.path.map (compC j).continuous)) e'
      let v := (chosen F.G.full).frame a.n m'
      ∃ hz, ((F.G.levels a.n).push (ArithmeticSystem.toDigitRing a.n (B' * (F.A.tr s'.prefix)⁻¹))
        v.toRingHom).comp a.table.read.toRingHom = RoomMarks.mark r z.toRingHom hz)
    (γ : Tangent.Route x y) (Q : w.M.G)
    (lim : (sol (send ((edge₀).base.comp j) rfl rfl γ) e).comp
      (full.deck Q).choose = e') :
    let M := ArithmeticSystem.toDigitRing a.n B
    let hot : F.O.Route (d.home p) (d.home p') := fun k =>
      (F.O.B k).edge.up (d.arcs p k).runs (d.arcs p' k).runs
        (send (sq k).face (hs.face k) (hs'.face k) γ)
    ArithmeticSystem.toDigitRing a.n B' * ArithmeticSystem.toDigitRing a.n (F.A.tr hot) =
      a.table.deck.symm Q * M := by
  let q := send (proj₀) i i' ((edge₀).up h h' γ)
  let Z := (composite_integral F.A F.f).trZ m m' q
  let P := F.A.tr (x := d.home p) (y := d.home p') (fun k =>
    (F.O.B k).edge.up (d.arcs p k).runs (d.arcs p' k).runs
      (send (sq k).face (hs.face k) (hs'.face k) γ))
  have square : Z * F.A.tr s.prefix = F.A.tr s'.prefix * P := by
    have hz := cap_walk sq F.A F.f (proj₀) maps h h' i i' hs hs' sx sx' γ
    exact (congrArg (· * F.A.tr s.prefix) hz).trans
      (d.prefix_along s s' F.A (fun k => send (sq k).face (hs.face k) (hs'.face k) γ))
  let v := (chosen F.G.full).frame a.n m
  let v' := (chosen F.G.full).frame a.n m'
  have frame : (F.G.levels a.n).push (ArithmeticSystem.toDigitRing a.n Z)
      (sol q v).toRingHom = v'.toRingHom := by
    have eq := congrArg Sol.toRingHom ((chosen F.G.full).tr_frame a.n m m' q)
    rw [Torsor.pushSol_toRingHom] at eq
    exact eq
  have base := rail_base F.C F.G.cusp ℓ.d a.table.base.toRingHom a.table.line a.table.line_base
  have time : (proj₀) (a.table.line w.S.C.w) =
      (edge₀).loc ((rail₀) (Polynomial.C w.S.c + Polynomial.X ^ w.M.e.val)) := by
    rw [← wire_order w]
    exact rail_time F.C F.G.cusp ℓ.d a.table.base.toRingHom a.table.line a.table.coord a.at_cusp
  obtain ⟨η, extend, take⟩ := (full.deck Q).choose_spec
  exact room_square a.table r h h' full hr (rail₀) (rail_X ..) j hj (proj₀)
    base time i i' γ e e' v v' P Z (F.A.tr s.prefix) (F.A.tr s'.prefix) B B'
    square frame initial last Q (full.deck Q).choose η extend take lim

/-- At each loop the same initial sheet gives the intertwiner from
the hot tensor to the limiting seed, at the full ledger level.

Use cap_walk for the open route and
prefix_along for the square between that route and the lifted face route.
Apply the room comparison at the same origin on both ends, retaining
the factor from the inverse prefix in the initial sheet equation. -/
theorem hot_transport (full : FullRoom r) (hr : RoomCap.Reads r)
    (sq : ∀ i, UnitSquare (edge₀) (F.O.B i).edge)
    (maps : ∀ i, (proj₀).comp (F.f i).ψ = (sq i).openMap)
    {x : F.J.A →+* ℂ} {u : (edge F.C F.G.cusp).Deck ℓ.d →+* ℂ}
    {b : Ray (edge₀).A} (h : (edge₀).Runs b x u)
    {m : F.C.W.Mark} (i : u.comp (proj₀) = (F.C.W.loc m).toRingHom)
    (s : Origin (withArcs F.O (d.arcs p)))
    (hs : AtOrigin (O := F.O) sq x b (α := d.arcs p) s)
    (sx : s.mark = projected F.O F.f m)
    (j : r.D →+* (edge₀).A) (hj : j.comp (algebraMap (Polynomial w.S.A) r.D) = rail₀)
    (e : Sol ((x.comp (edge₀).base).comp j) r.E)
    (B : GL I ℤ_[2])
    (initial : let z := sol (sail (h.path.map (compC j).continuous)) e
      let v := (chosen F.G.full).frame a.n m
      ∃ hz, ((F.G.levels a.n).push (ArithmeticSystem.toDigitRing a.n (B * (F.A.tr s.prefix)⁻¹))
        v.toRingHom).comp a.table.read.toRingHom = RoomMarks.mark r z.toRingHom hz)
    (γ : Tangent.Route x x) (Q : w.M.G)
    (lim : (sol (send ((edge₀).base.comp j) rfl rfl γ) e).comp
      (full.deck Q).choose = e) :
    let M := ArithmeticSystem.toDigitRing a.n B
    let hot : F.O.Route (d.home p) (d.home p) := fun k =>
      (F.O.B k).edge.up (d.arcs p k).runs (d.arcs p k).runs
        (send (sq k).face (hs.face k) (hs.face k) γ)
    M * ArithmeticSystem.toDigitRing a.n (F.A.tr hot) = a.table.deck.symm Q * M := by
  exact hot_along a d p r full hr sq maps h i s hs sx j hj e B initial
    h i s hs sx e B initial γ Q lim

/-- Extend the transport read on embedding returns to every loop at the
chosen mark. Use a sail from that mark to a generic point and conjugate
the loop there. Apply via_full at that point and remove the two sails,
both on the arithmetic system and on each lifted arm of the tensor. -/
theorem reads_hot_loop {X : ArithmeticSystem 2 H I} (hX : X.Integral)
    (reads : ∀ q : EmbeddingReturn H, Motion.liftTurn (F.A.tr (d.route q)) = q.move X)
    (atFace : ∀ k, (H.loc p).toRingHom.comp (d.face k).ψ = (d.arcs p k).base.toRingHom)
    (γ : Tangent.Route (H.loc p).toRingHom (H.loc p).toRingHom) :
    hX.trZ p p γ = F.A.tr (fun k =>
      (F.O.B k).edge.up (d.arcs p k).runs (d.arcs p k).runs
        (send (d.face k).ψ (atFace k) (atFace k) γ)) := by
  exact d.reads_hot_route F.A hX reads p p γ

/-- Project one desk path to both bases. The comparison at the
target is read on the transported sheet after its own prefix. -/
theorem desk_hot_along (full : FullRoom r) (hr : RoomCap.Reads r)
    (sq : ∀ i, UnitSquare (edge₀) (F.O.B i).edge)
    (maps : ∀ i, (proj₀).comp (F.f i).ψ = (sq i).openMap)
    {x : F.J.A →+* ℂ} {u : (edge F.C F.G.cusp).Deck ℓ.d →+* ℂ}
    {b : Ray (edge₀).A} (h : (edge₀).Runs b x u)
    {m : F.C.W.Mark} (i : u.comp (proj₀) = (F.C.W.loc m).toRingHom)
    (s : Origin (withArcs F.O (d.arcs p)))
    (hs : AtOrigin (O := F.O) sq x b (α := d.arcs p) s)
    (sx : s.mark = projected F.O F.f m)
    (j : r.D →+* (edge₀).A) (hj : j.comp (algebraMap (Polynomial w.S.A) r.D) = rail₀)
    (e : Sol ((x.comp (edge₀).base).comp j) r.E)
    (B : GL I ℤ_[2])
    (initial : let z := sol (sail (h.path.map (compC j).continuous)) e
      let v := (chosen F.G.full).frame a.n m
      ∃ hz, ((F.G.levels a.n).push (ArithmeticSystem.toDigitRing a.n (B * (F.A.tr s.prefix)⁻¹))
        v.toRingHom).comp a.table.read.toRingHom = RoomMarks.mark r z.toRingHom hz)
    {p' : H.Mark} {y : F.J.A →+* ℂ} {u' : (edge F.C F.G.cusp).Deck ℓ.d →+* ℂ}
    {b' : Ray (edge₀).A} (h' : (edge₀).Runs b' y u')
    {m' : F.C.W.Mark} (i' : u'.comp (proj₀) = (F.C.W.loc m').toRingHom)
    (s' : Origin (withArcs F.O (d.arcs p')))
    (hs' : AtOrigin (O := F.O) sq y b' (α := d.arcs p') s')
    (sx' : s'.mark = projected F.O F.f m')
    (e' : Sol ((y.comp (edge₀).base).comp j) r.E)
    (B' : GL I ℤ_[2])
    (last : let z := sol (sail (h'.path.map (compC j).continuous)) e'
      let v := (chosen F.G.full).frame a.n m'
      ∃ hz, ((F.G.levels a.n).push (ArithmeticSystem.toDigitRing a.n (B' * (F.A.tr s'.prefix)⁻¹))
        v.toRingHom).comp a.table.read.toRingHom = RoomMarks.mark r z.toRingHom hz)
    {R : Type} [CommRing R] (u₀ u₁ : R →+* ℂ)
    (seed : F.J.A →+* R) (hot : H.A →+* R) (room : r.D →+* R)
    (seedPt : u₀.comp seed = x) (hotPt : u₀.comp hot = (H.loc p).toRingHom)
    (seedPt' : u₁.comp seed = y) (hotPt' : u₁.comp hot = (H.loc p').toRingHom)
    (face : ∀ k, seed.comp (sq k).face = hot.comp (d.face k).ψ)
    (closed : seed.comp ((edge₀).base.comp j) = room)
    {X : ArithmeticSystem 2 H I} (hX : X.Integral)
    (reads : ∀ q : EmbeddingReturn H, Motion.liftTurn (F.A.tr (d.route q)) = q.move X)
    (γ : Tangent.Route u₀ u₁) (Q : w.M.G)
    (lim :
      let pt : u₀.comp room = (x.comp (edge₀).base).comp j := by
        rw [← closed, ← seedPt]
        rfl
      let pt' : u₁.comp room = (y.comp (edge₀).base).comp j := by
        rw [← closed, ← seedPt']
        rfl
      (sol (send room pt pt' γ) e).comp (full.deck Q).choose = e') :
    let M := ArithmeticSystem.toDigitRing a.n B
    ArithmeticSystem.toDigitRing a.n B' *
      ArithmeticSystem.toDigitRing a.n (hX.trZ p p' (send hot hotPt hotPt' γ)) =
        a.table.deck.symm Q * M := by
  have atFace (k) : (H.loc p).toRingHom.comp (d.face k).ψ = (d.arcs p k).base.toRingHom := by
    rw [← hotPt, RingHom.comp_assoc, ← face k, ← RingHom.comp_assoc, seedPt]
    exact hs.face k
  have atFace' (k) : (H.loc p').toRingHom.comp (d.face k).ψ = (d.arcs p' k).base.toRingHom := by
    rw [← hotPt', RingHom.comp_assoc, ← face k, ← RingHom.comp_assoc, seedPt']
    exact hs'.face k
  have leg (k) : send (d.face k).ψ (atFace k) (atFace' k) (send hot hotPt hotPt' γ) =
      send (sq k).face (hs.face k) (hs'.face k) (send seed seedPt seedPt' γ) := by
    rw [send_send, send_send]
    exact send_congr (face k).symm _ _ _ _ γ
  have endpt : u₀.comp room = (x.comp (edge₀).base).comp j := by
    rw [← closed, ← seedPt]
    rfl
  have endpt' : u₁.comp room = (y.comp (edge₀).base).comp j := by
    rw [← closed, ← seedPt']
    rfl
  have through : send ((edge₀).base.comp j) rfl rfl (send seed seedPt seedPt' γ) =
      send room endpt endpt' γ := by
    rw [send_send]
    exact send_congr closed _ _ _ _ γ
  have turn : hX.trZ p p' (send hot hotPt hotPt' γ) =
      F.A.tr (x := d.home p) (y := d.home p') (fun k =>
        (F.O.B k).edge.up (d.arcs p k).runs (d.arcs p' k).runs
          (send (d.face k).ψ (atFace k) (atFace' k) (send hot hotPt hotPt' γ))) :=
    d.reads_hot_route F.A hX reads p p' (send hot hotPt hotPt' γ)
  simp only [leg] at turn
  rw [turn]
  apply hot_along a d p r full hr sq maps h i s hs sx j hj e B initial
    h' i' s' hs' sx' e' B' last
    (send seed seedPt seedPt' γ) Q
  rw [through]
  exact lim
/-- The desk loop acts on both frames through the same central ring.
The opening on the selected sheet fixes the comparison before the loop. -/
theorem desk_hot_transport (full : FullRoom r) (hr : RoomCap.Reads r)
    (sq : ∀ i, UnitSquare (edge₀) (F.O.B i).edge)
    (maps : ∀ i, (proj₀).comp (F.f i).ψ = (sq i).openMap)
    {x : F.J.A →+* ℂ} {u : (edge F.C F.G.cusp).Deck ℓ.d →+* ℂ}
    {b : Ray (edge₀).A} (h : (edge₀).Runs b x u)
    {m : F.C.W.Mark} (i : u.comp (proj₀) = (F.C.W.loc m).toRingHom)
    (s : Origin (withArcs F.O (d.arcs p)))
    (hs : AtOrigin (O := F.O) sq x b (α := d.arcs p) s)
    (sx : s.mark = projected F.O F.f m)
    (j : r.D →+* (edge₀).A) (hj : j.comp (algebraMap (Polynomial w.S.A) r.D) = rail₀)
    (e : Sol ((x.comp (edge₀).base).comp j) r.E)
    (B : GL I ℤ_[2])
    (initial : let z := sol (sail (h.path.map (compC j).continuous)) e
      let v := (chosen F.G.full).frame a.n m
      ∃ hz, ((F.G.levels a.n).push (ArithmeticSystem.toDigitRing a.n (B * (F.A.tr s.prefix)⁻¹))
        v.toRingHom).comp a.table.read.toRingHom = RoomMarks.mark r z.toRingHom hz)
    {R : Type} [CommRing R] (u₀ : R →+* ℂ)
    (seed : F.J.A →+* R) (hot : H.A →+* R) (room : r.D →+* R)
    (seedPt : u₀.comp seed = x) (hotPt : u₀.comp hot = (H.loc p).toRingHom)
    (face : ∀ k, seed.comp (sq k).face = hot.comp (d.face k).ψ)
    (closed : seed.comp ((edge₀).base.comp j) = room)
    {X : ArithmeticSystem 2 H I} (hX : X.Integral)
    (reads : ∀ q : EmbeddingReturn H, Motion.liftTurn (F.A.tr (d.route q)) = q.move X)
    (γ : Tangent.Route u₀ u₀) (Q : w.M.G)
    (lim :
      let pt : u₀.comp room = (x.comp (edge₀).base).comp j := by
        rw [← closed, ← seedPt]
        rfl
      (sol (send room pt pt γ) e).comp (full.deck Q).choose = e) :
    let M := ArithmeticSystem.toDigitRing a.n B
    M * ArithmeticSystem.toDigitRing a.n (hX.trZ p p (send hot hotPt hotPt γ)) = a.table.deck.symm Q * M := by
  exact desk_hot_along a d p r full hr sq maps h i s hs sx j hj e B initial
    h i s hs sx e B initial u₀ u₀ seed hot room seedPt hotPt seedPt hotPt
    face closed hX reads γ Q lim

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts
