import SectionConjecture.LogBound.TraceCharts.HReduction
import SectionConjecture.LogBound.SeedEstimates.HotReduction

/-!
# The hot-to-seed arrow of the H diagram

Trmark 188–211 and 299–318 (#2120, H certificate). The hot block of section-manager-codex
(`SectionPorts.desk_hot_transport`, #5313) compares the hot tensor with the limiting seed frame on
every loop of a common ring. This file reads that comparison as the central arrow from an ordinary
vertex `v₁`, carrying the hot system, to a cusp vertex `v₂`, carrying the limiting seed frame, on
their actual desk. Its incidence fills the `hot` slot of `SeedLines.HDiagram` (#5316).

The inputs that tie the two settings together:

* (B1) the mixed comparison of `v₁` and `v₂` is `PairComparison.ofTipCusp` (#5316);
* (B2) the dictionary at the cusp: a ring isomorphism `φ` from the room of the wire to the room
  of `v₂`, over an isomorphism `φD` of the bases (`hφ`, `hroom`), carrying the decks of the wire
  (`FullRoom.deck`) to `roomDeck` through a map `τ` (`hτ`), and the room point `e'` of the wire
  to `e` (`hpoint`). The deck group of the table and that of `v₂` agree at the precision `K'`
  (`htable`), up to a reindexing `ιx` of the frames;
* (B3) the desk maps: the hall enters the desk base through the tip base of `v₁` and a pass `f`
  of its cage to the hall, the seed through `seed`, the room of the wire through `σ₂ ∘ φD`; they
  satisfy `face` and `closed`;
* (B4) the base point `u` of the desk lies over the opening point `x` (`seedPt`);
* (B5) the tip monodromy of `v₁` is the transport of the hall system along the sent loop
  (`tipMonodromy_eq_hall`, from `trZ_pull`).

* `exists_lim`: every loop has its deck element in the room of the wire.
* `cuspMonodromy₂_eq_of_lim`: through the dictionary, that deck element is the cusp monodromy
  of `e`.
* `hot_intertwines`: the matrix `B` of the opening, read at the precision `K'`, intertwines the
  tip monodromy at `v₁` with the cusp monodromy at `v₂` on every loop of the desk.

Everything here is proved: the only open goals behind `hotInc` are those of `desk_hot_transport`
(`hot_transport` and `reads_hot_loop`, #5313). The inputs (B2)–(B4) are hypotheses, to be supplied
where the hot vertex and the cusp vertex of the H diagram are chosen.
* `hotArrow`, `hotInc`, `hotSlot`: the central arrow, its incidence through the spread, and that
  incidence with its equivariance, the `hot` slot of `HDiagram`.

The intermediate results are `private`: public theorems over the long lists of hypotheses of this
file make writing its `.olean` very slow (Lean 4.34.1 scans public statements).

The opening frames of the fuel occurrences of a plan (`Plan.changesOf`, #5306) are not normalized
by the arrows of the plan (`Plan.Normal` is `True` there). They are read from this incidence, once
the hot vertex and the cusp vertex of each occurrence are fixed in the H diagram of the plan.
-/

set_option autoImplicit false
-- The section-variable linter does not terminate on the long `include` lists below.
set_option linter.unusedSectionVars false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration Tangent Transport
open SeedEstimates.CircleSeed.GeometricTree SeedEstimates.CircleSeed.GeometricTree.Ordinary
open SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts
open SeedEstimates.RootedSweep SeedEstimates.RootedSweep.RoomCap SeedEstimates.GeneratingLine
open SeedEstimates.ArchSlice MarkedCharts.HallFrames SeedEstimates.CuspLine EtalePathAction
open HodgeBounds.FourierGates

attribute [local instance] SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts.hotDigit

section Opening

variable {I₁ I₂ : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]

/-- The matrix of an opening `B`, read at the precision `K` from the frame `I₁` to the frame `I₂`
(rows reindexed by `ι`). -/
def openingMatrix (B : GL I₁ ℤ_[2]) (ι : I₂ ≃ I₁) (K : ℕ) : Matrix I₂ I₁ (ZMod (2 ^ K)) :=
  (Matrix.GeneralLinearGroup.map (PadicInt.toZModPow K) B).val.submatrix ι id

/-- **The matrix algebra of the hot arrow.** If `B` intertwines `T` with `D` at the precision
`n` (the conclusion of `desk_hot_transport`), `t` reads as `T` and `c` as `D` (reindexed) at the
precision `K`, then the matrix of `B` intertwines `t` with `c` at the precision `K`. -/
theorem openingMatrix_intertwines {n l₁ l₂ K : ℕ} (hK : K ≤ n) (le₁ : K ≤ l₁) (le₂ : K ≤ l₂)
    (B T : GL I₁ ℤ_[2]) (D : GL I₁ (ZMod (2 ^ n))) (t : GL I₁ (ZMod (2 ^ l₁)))
    (c : GL I₂ (ZMod (2 ^ l₂))) (ι : I₂ ≃ I₁)
    (E : Matrix.GeneralLinearGroup.map (PadicInt.toZModPow n) B *
      Matrix.GeneralLinearGroup.map (PadicInt.toZModPow n) T =
      D * Matrix.GeneralLinearGroup.map (PadicInt.toZModPow n) B)
    (ht : reduce le₁ t = Matrix.GeneralLinearGroup.map (PadicInt.toZModPow K) T)
    (hc : (reduce hK D).val.submatrix ι ι = (reduce le₂ c).val) :
    openingMatrix B ι K * (reduce le₁ t).val = (reduce le₂ c).val * openingMatrix B ι K := by
  have E₃ := congrArg (fun g => (reduce hK g).val) E
  simp only [map_mul, Units.val_mul, reduce_map_toZModPow] at E₃
  rw [ht, ← hc]
  unfold openingMatrix
  rw [← Matrix.submatrix_id_id (Matrix.GeneralLinearGroup.map (PadicInt.toZModPow K) T).val,
    ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    ← Matrix.submatrix_mul _ _ _ _ _ ι.bijective, E₃]

end Opening

section SolLemmas

variable {R L A B : Type} [CommRing R] [CommRing L] [CommRing A] [CommRing B] [Algebra R A]
  [Algebra R B] {ι : R →+* L}

theorem sol_toRingHom_comp (x : Sol ι B) (f : A →ₐ[R] B) :
    (x.comp f).toRingHom = x.toRingHom.comp f.toRingHom := rfl

theorem sol_eq_of_toRingHom {x y : Sol ι A} (h : x.toRingHom = y.toRingHom) : x = y :=
  Sol.ext fun a => RingHom.congr_fun h a

end SolLemmas

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} {a : SeedLines C}
  {F : ∀ t, SeedFrames (a.line t).cage.W}
  [Fintype S] {levels : S → ℕ}
  {e₀ : ℕ+} {he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val}
  [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [Nontrivial (C.P.Cover B.ring)]

section Tip

variable {v₁ v₂ : Σ t, J t}
  (hc : (a.line v₁.1).M.centre v₁.2 ∉ (a.line v₁.1).M.line.holes)
  {u : (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀ →+* ℂ} {s₁ : (a.line v₁.1).cage.W.Mark}
  (hs₁ : u.comp ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc) =
    ((a.line v₁.1).cage.W.loc s₁).toRingHom)
  {Hl : Hall} (f : Pass (a.line v₁.1).cage.W Hl)
  {X : ArithmeticSystem 2 Hl (F v₁.1).I} (hX : X.Integral) (hX₁ : (F v₁.1).system = X.pull f)

include hX₁ in
omit [Fintype S] [∀ i, Fintype (J i)] in
/-- **(B5) The tip monodromy is the transport of the hall system.** When the system of `v₁` is
pulled back from `X` on the hall along `f`, the tip monodromy along a loop of the desk is the
integral transport of `X` along the loop sent through the tip base and `f`, between the lifted
marks. -/
private theorem tipMonodromy_eq_hall
    (γ : EtPath (EtalePathAction.seat u) (EtalePathAction.seat u)) :
    (a.actualDesk F levels e₀ he₀ v₁ v₂).tipMonodromy hc hs₁ γ =
      ArithmeticSystem.toDigitRing (levels v₁.1) (hX.trZ (f.lift s₁) (f.lift s₁)
        (send (((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc).comp f.ψ)
          (desk_lift f _ hs₁) (desk_lift f _ hs₁) γ)) := by
  unfold PairDesk.tipMonodromy
  rw [trZ_of_eq _ (hX.pull f) hX₁, trZ_pull hX f, sendLift_deskRoute]
  rfl

end Tip

section Cusp

variable {v₁ v₂ : Σ t, J t}
  {u : (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀ →+* ℂ}
  (e : Sol (u.comp (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂) (AtOrder.room a F levels e₀ he₀ v₂).E)
  [Tangent.Current] {Nc bound : ℕ} {Fc : FrameCover (F v₁.1).I Nc bound}
  {ℓ : PrescribedBranch ℂ} {σq : qbar →+* ℂ} {Kr : Region}
  {w : SeedEstimates.ArchSlice.Wire ⟨Groups.FI.of (F v₁.1).I, Kr⟩ ℓ σq}
  {r : HodgeBounds.PuiseuxBounds.Room w.S.c w.M.F w.M.e} [ConnectedSpace (PrimeSpectrum r.D)]
  (full : FullRoom r)
  {x : Fc.J.A →+* ℂ} {j : r.D →+* (rooted Fc.C Fc.G.cusp ℓ.d).A}
  (e' : Sol ((x.comp (rooted Fc.C Fc.G.cusp ℓ.d).base).comp j) r.E)
  (seed : Fc.J.A →+* (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀)
  (room : r.D →+* (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀)
  (seedPt : u.comp seed = x)
  (closed : seed.comp ((rooted Fc.C Fc.G.cusp ℓ.d).base.comp j) = room)
  (φ : r.E ≃+* (AtOrder.room a F levels e₀ he₀ v₂).E)
  (φD : r.D ≃+* (AtOrder.room a F levels e₀ he₀ v₂).D)
  (hφ : φ.toRingHom.comp (algebraMap r.D r.E) =
    (algebraMap (AtOrder.room a F levels e₀ he₀ v₂).D (AtOrder.room a F levels e₀ he₀ v₂).E).comp
      φD.toRingHom)
  (hroom : room = (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂.comp φD.toRingHom)
  (τ : w.M.G → GL (F v₂.1).I (ZMod (2 ^ levels v₂.1)))
  (hτ : ∀ Q, φ.toRingHom.comp ((full.deck Q).choose : r.E →ₐ[r.D] r.E).toRingHom =
    (a.roomDeck F levels e₀ he₀ v₂ (τ Q)).toRingHom.comp φ.toRingHom)
  (hpoint : e'.toRingHom = e.toRingHom.comp φ.toRingHom)

/-- The point of the room base of the wire below the base point of the desk. -/
private theorem room_pt (seedPt : u.comp seed = x)
    (closed : seed.comp ((rooted Fc.C Fc.G.cusp ℓ.d).base.comp j) = room) :
    u.comp room = (x.comp (rooted Fc.C Fc.G.cusp ℓ.d).base).comp j := by
  rw [← closed, ← seedPt]
  rfl

/-- **The deck element of a loop in the room of the wire**: the room point `e'`, transported
along the loop sent into the room base and moved by `(full.deck Q).choose`, comes back to `e'`
(the hypothesis `lim` of `desk_hot_transport`). -/
def Lim (γ : Tangent.Route u u) (Q : w.M.G) : Prop :=
  (sol (send room (room_pt seed room seedPt closed) (room_pt seed room seedPt closed) γ) e').comp
    (full.deck Q).choose = e'

/-- The decks of a full room act transitively on its points over one base point
(`FullRoom.exists_deck_eq`). -/
private theorem exists_deck_comp {b : r.D →+* ℂ} (t t' : Sol b r.E) :
    ∃ Q, t.comp (full.deck Q).choose = t' := by
  obtain ⟨Q, hQ⟩ := FullRoom.exists_deck_eq full (fun Q => (full.deck Q).choose)
    (fun Q => (full.deck Q).choose_spec) t.toRingHom t'.toRingHom
    (RingHom.ext fun d => (t.commutes d).trans (t'.commutes d).symm)
  exact ⟨Q, Sol.ext fun y => (RingHom.congr_fun hQ y).symm⟩

/-- **Every loop has its deck element** in the room of the wire. -/
private theorem exists_lim (γ : Tangent.Route u u) :
    ∃ Q, Lim full e' seed room seedPt closed γ Q :=
  exists_deck_comp full _ e'

include hφ hroom hτ hpoint in
/-- **(B2) Through the dictionary at the cusp vertex, the deck element of a loop is the cusp
monodromy.** The dictionary: a ring isomorphism `φ` from the room of the wire onto the room of
`v₂`, over an isomorphism `φD` of their bases (`hφ`), the room base of the wire entering the desk
as `σ₂ ∘ φD` (`hroom`), the decks of the wire going to `roomDeck` through `τ` (`hτ`) and the room
point `e'` of the wire to `e` (`hpoint`). Transport commutes with `φ`
(`EtalePathAction.natural`), so `lim` moved by `φ` says that the transported `e`, moved by
`roomDeck (τ Q)`, is `e`; this is `cuspIndex_unique`. -/
private theorem cuspMonodromy₂_eq_of_lim
    (γ : EtPath (EtalePathAction.seat u) (EtalePathAction.seat u)) (Q : w.M.G)
    (lim : Lim full e' seed room seedPt closed γ Q) :
    τ Q = (a.actualDesk F levels e₀ he₀ v₁ v₂).cuspMonodromy₂ e γ := by
  have := room_connectedSpace (a := a) (F := F) (levels := levels) (e₀ := e₀) (he₀ := he₀) v₂
  have pt' : (u.comp (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂).comp φD.toRingHom =
      (x.comp (rooted Fc.C Fc.G.cusp ℓ.d).base).comp j := by
    rw [← room_pt seed room seedPt closed, hroom]
    rfl
  have hs : send room (room_pt seed room seedPt closed) (room_pt seed room seedPt closed) γ =
      send φD.toRingHom pt' pt' (send (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂ rfl rfl γ) := by
    subst hroom
    exact (send_send (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂ rfl rfl φD.toRingHom pt' pt' γ).symm
  have nat := EtalePathAction.natural φD.toRingHom (Tangent.seat φD.toRingHom pt')
    (Tangent.seat φD.toRingHom pt') φ.toRingHom hφ
    (send (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂ rfl rfl γ) e' e hpoint
  have l : (EtalePathAction.sol (send φD.toRingHom pt' pt'
      (send (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂ rfl rfl γ)) e').toRingHom.comp
      ((full.deck Q).choose : r.E →ₐ[r.D] r.E).toRingHom = e'.toRingHom := by
    have l₀ := (sol_toRingHom_comp _ _).symm.trans (congrArg Sol.toRingHom lim)
    exact (congrArg (fun q : Tangent.Route ((x.comp (rooted Fc.C Fc.G.cusp ℓ.d).base).comp j)
      ((x.comp (rooted Fc.C Fc.G.cusp ℓ.d).base).comp j) =>
        (EtalePathAction.sol q e').toRingHom.comp
          ((full.deck Q).choose : r.E →ₐ[r.D] r.E).toRingHom) hs).symm.trans l₀
  have hρ : ((EtalePathAction.sol (send (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂ rfl rfl γ)
      e).toRingHom.comp (a.roomDeck F levels e₀ he₀ v₂ (τ Q)).toRingHom).comp φ.toRingHom =
      e.toRingHom.comp φ.toRingHom :=
    (RingHom.comp_assoc _ _ _).trans <|
      (congrArg ((EtalePathAction.sol (send (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂ rfl rfl γ)
        e).toRingHom.comp ·) (hτ Q).symm).trans <| (RingHom.comp_assoc _ _ _).symm.trans <|
      (congrArg (fun g : r.E →+* ℂ => g.comp ((full.deck Q).choose : r.E →ₐ[r.D] r.E).toRingHom)
        nat.symm).trans (l.trans hpoint)
  have key : (EtalePathAction.sol (send (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂ rfl rfl γ) e).comp
      (a.roomDeck F levels e₀ he₀ v₂ (τ Q)) = e :=
    sol_eq_of_toRingHom ((sol_toRingHom_comp _ _).trans
      ((RingHom.cancel_right (f := φ.toRingHom) φ.surjective).mp hρ))
  exact cuspIndex_unique _ key

end Cusp

section Arrow

variable {v₁ v₂ : Σ t, J t}
  (hc : (a.line v₁.1).M.centre v₁.2 ∉ (a.line v₁.1).M.line.holes)
  {u : (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀ →+* ℂ} {s₁ : (a.line v₁.1).cage.W.Mark}
  (hs₁ : u.comp ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc) =
    ((a.line v₁.1).cage.W.loc s₁).toRingHom)
  (e : Sol (u.comp (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂) (AtOrder.room a F levels e₀ he₀ v₂).E)
  [Tangent.Current] {Nc bound : ℕ} {Fc : FrameCover (F v₁.1).I Nc bound}
  {ℓ : PrescribedBranch ℂ} {σq : qbar →+* ℂ} {Kr : Region}
  {w : SeedEstimates.ArchSlice.Wire ⟨Groups.FI.of (F v₁.1).I, Kr⟩ ℓ σq} (tp : TablePoint Fc.G w)
  {Hl : Hall} (dp : SectionPorts Hl Fc.O) (f : Pass (a.line v₁.1).cage.W Hl)
  {r : HodgeBounds.PuiseuxBounds.Room w.S.c w.M.F w.M.e} [ConnectedSpace (PrimeSpectrum r.D)]
  (full : FullRoom r) (hr : RoomCap.Reads r)
  (sq : ∀ i, SeedEstimates.UnitSquare (rooted Fc.C Fc.G.cusp ℓ.d) (Fc.O.B i).edge)
  (maps : ∀ i, (projection Fc.C Fc.G.cusp ℓ.d).comp (Fc.f i).ψ = (sq i).openMap)
  {x : Fc.J.A →+* ℂ} {uc : (edge Fc.C Fc.G.cusp).Deck ℓ.d →+* ℂ}
  {b : Ray (rooted Fc.C Fc.G.cusp ℓ.d).A} (h : (rooted Fc.C Fc.G.cusp ℓ.d).Runs b x uc)
  {m : Fc.C.W.Mark} (i : uc.comp (projection Fc.C Fc.G.cusp ℓ.d) = (Fc.C.W.loc m).toRingHom)
  (so : Origin (withArcs Fc.O (dp.arcs (f.lift s₁))))
  (hso : AtOrigin (O := Fc.O) sq x b (α := dp.arcs (f.lift s₁)) so)
  (sx : so.mark = projected Fc.O Fc.f m)
  (j : r.D →+* (rooted Fc.C Fc.G.cusp ℓ.d).A)
  (hj : j.comp (algebraMap (Polynomial w.S.A) r.D) =
    rail Fc.C Fc.G.cusp ℓ.d tp.table.base.toRingHom)
  (e' : Sol ((x.comp (rooted Fc.C Fc.G.cusp ℓ.d).base).comp j) r.E)
  (B : GL (F v₁.1).I ℤ_[2])
  (initial : let z := sol (sail (h.path.map (compC j).continuous)) e'
    let v := (chosen Fc.G.full).frame tp.n m
    ∃ hz, ((Fc.G.levels tp.n).push (ArithmeticSystem.toDigitRing tp.n
      (B * (Fc.A.tr so.prefix)⁻¹)) v.toRingHom).comp tp.table.read.toRingHom =
        RoomMarks.mark r z.toRingHom hz)
  (seed : Fc.J.A →+* (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀)
  (room : r.D →+* (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀)
  (seedPt : u.comp seed = x)
  (face : ∀ k, seed.comp (sq k).face =
    (((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc).comp f.ψ).comp (dp.face k).ψ)
  (closed : seed.comp ((rooted Fc.C Fc.G.cusp ℓ.d).base.comp j) = room)
  {X : ArithmeticSystem 2 Hl (F v₁.1).I} (hX : X.Integral) (hX₁ : (F v₁.1).system = X.pull f)
  (reads : ∀ q : EmbeddingReturn Hl, Motion.liftTurn (Fc.A.tr (dp.route q)) = q.move X)
  {K' : ℕ} (le₁ : K' ≤ levels v₁.1) (le₂ : K' ≤ levels v₂.1) (hK : K' ≤ tp.n)
  (φ : r.E ≃+* (AtOrder.room a F levels e₀ he₀ v₂).E)
  (φD : r.D ≃+* (AtOrder.room a F levels e₀ he₀ v₂).D)
  (hφ : φ.toRingHom.comp (algebraMap r.D r.E) =
    (algebraMap (AtOrder.room a F levels e₀ he₀ v₂).D (AtOrder.room a F levels e₀ he₀ v₂).E).comp
      φD.toRingHom)
  (hroom : room = (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂.comp φD.toRingHom)
  (τ : w.M.G → GL (F v₂.1).I (ZMod (2 ^ levels v₂.1)))
  (hτ : ∀ Q, φ.toRingHom.comp ((full.deck Q).choose : r.E →ₐ[r.D] r.E).toRingHom =
    (a.roomDeck F levels e₀ he₀ v₂ (τ Q)).toRingHom.comp φ.toRingHom)
  (hpoint : e'.toRingHom = e.toRingHom.comp φ.toRingHom)
  (ιx : (F v₂.1).I ≃ (F v₁.1).I)
  (htable : ∀ Q, ((reduce hK (tp.table.deck.symm Q)).val).submatrix ιx ιx =
    (reduce le₂ (τ Q)).val)

include hr maps h i hso sx hj initial seedPt face closed hX hX₁ reads hφ hroom hτ hpoint htable in
/-- **The hot-to-seed intertwining on the desk.** The matrix of the opening, read at the
precision `K'`, intertwines the tip monodromy at `v₁` with the cusp monodromy of `e` at `v₂`
on every loop of the desk: `desk_hot_transport` (#5313) at the base point `u`, with the tip
monodromy read on the hall (`tipMonodromy_eq_hall`) and the deck element of the loop read as
the cusp monodromy through the dictionary (`cuspMonodromy₂_eq_of_lim`). -/
private theorem hot_intertwines (γ : EtPath (EtalePathAction.seat u) (EtalePathAction.seat u)) :
    openingMatrix B ιx K' * (reduce le₁
        ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipMonodromy hc hs₁ γ)).val =
      (reduce le₂ ((a.actualDesk F levels e₀ he₀ v₁ v₂).cuspMonodromy₂ e γ)).val *
        openingMatrix B ιx K' := by
  obtain ⟨Q, lim⟩ := exists_lim full e' seed room seedPt closed γ
  -- `cuspMonodromy₂_eq_of_lim`, inlined: applying that theorem here exhausts the heartbeats.
  have hτQ : τ Q = (a.actualDesk F levels e₀ he₀ v₁ v₂).cuspMonodromy₂ e γ := by
    have := room_connectedSpace (a := a) (F := F) (levels := levels) (e₀ := e₀) (he₀ := he₀) v₂
    have pt' : (u.comp (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂).comp φD.toRingHom =
        (x.comp (rooted Fc.C Fc.G.cusp ℓ.d).base).comp j := by
      rw [← room_pt seed room seedPt closed, hroom]
      rfl
    have hs : send room (room_pt seed room seedPt closed) (room_pt seed room seedPt closed) γ =
        send φD.toRingHom pt' pt' (send (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂ rfl rfl γ) := by
      subst hroom
      exact (send_send (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂ rfl rfl φD.toRingHom pt' pt' γ).symm
    have nat := EtalePathAction.natural φD.toRingHom (Tangent.seat φD.toRingHom pt')
      (Tangent.seat φD.toRingHom pt') φ.toRingHom hφ
      (send (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂ rfl rfl γ) e' e hpoint
    have l : (EtalePathAction.sol (send φD.toRingHom pt' pt'
        (send (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂ rfl rfl γ)) e').toRingHom.comp
        ((full.deck Q).choose : r.E →ₐ[r.D] r.E).toRingHom = e'.toRingHom := by
      have l₀ := (sol_toRingHom_comp _ _).symm.trans (congrArg Sol.toRingHom lim)
      exact (congrArg (fun q : Tangent.Route ((x.comp (rooted Fc.C Fc.G.cusp ℓ.d).base).comp j)
        ((x.comp (rooted Fc.C Fc.G.cusp ℓ.d).base).comp j) =>
          (EtalePathAction.sol q e').toRingHom.comp
            ((full.deck Q).choose : r.E →ₐ[r.D] r.E).toRingHom) hs).symm.trans l₀
    have hρ : ((EtalePathAction.sol (send (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂ rfl rfl γ)
        e).toRingHom.comp (a.roomDeck F levels e₀ he₀ v₂ (τ Q)).toRingHom).comp φ.toRingHom =
        e.toRingHom.comp φ.toRingHom :=
      (RingHom.comp_assoc _ _ _).trans <|
        (congrArg ((EtalePathAction.sol (send (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂ rfl rfl γ)
          e).toRingHom.comp ·) (hτ Q).symm).trans <| (RingHom.comp_assoc _ _ _).symm.trans <|
        (congrArg (fun g : r.E →+* ℂ => g.comp ((full.deck Q).choose : r.E →ₐ[r.D] r.E).toRingHom)
          nat.symm).trans (l.trans hpoint)
    have key : (EtalePathAction.sol (send (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂ rfl rfl γ) e).comp
        (a.roomDeck F levels e₀ he₀ v₂ (τ Q)) = e :=
      sol_eq_of_toRingHom ((sol_toRingHom_comp _ _).trans
        ((RingHom.cancel_right (f := φ.toRingHom) φ.surjective).mp hρ))
    exact cuspIndex_unique _ key
  refine openingMatrix_intertwines hK le₁ le₂ B _ (tp.table.deck.symm Q) _ _ ιx
    (desk_hot_transport tp dp (f.lift s₁) r full hr sq maps h i so hso sx j hj e' B
      initial u seed (((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc).comp f.ψ) room seedPt
      (desk_lift f _ hs₁) face closed hX reads γ Q lim) ?_ ?_
  · rw [tipMonodromy_eq_hall hc hs₁ f hX hX₁ γ]
    exact reduce_map_toZModPow le₁ _
  · rw [← hτQ]
    exact htable Q

/-- **The hot-to-seed arrow**: the central arrow from the ordinary vertex `v₁` to the cusp vertex
`v₂` of the matrix of the opening (`PairComparison.arrowOfTipCusp`). -/
def hotArrow : a.CentralArrow F levels e₀ he₀ v₁ v₂ :=
  PairComparison.arrowOfTipCusp hc hs₁ e le₁ le₂ (openingMatrix B ιx K')
    (hot_intertwines hc hs₁ e tp dp f full hr sq maps h i so hso sx j hj e' B initial seed room
      seedPt face closed hX hX₁ reads le₁ le₂ hK φ φD hφ hroom τ hτ hpoint ιx htable)

variable (a F levels e₀ he₀) in
/-- **The hot incidence** of the H diagram, read through the actual spread: the `hot` slot of
`HDiagram`. -/
def hotInc : SpreadIncidence (AtSpread.jointSpread a F levels e₀ he₀) :=
  SpreadIncidence.ofCentralArrow a F levels e₀ he₀ (hotArrow hc hs₁ e tp dp f full hr sq maps h i
    so hso sx j hj e' B initial seed room seedPt face closed hX hX₁ reads le₁ le₂ hK φ φD hφ hroom τ
    hτ hpoint ιx htable)

variable (a F levels e₀ he₀) in
/-- **The hot slot of `HDiagram`**: the hot incidence together with its equivariance (the fields
`hot` and `hot_equivariant`). It is a definition rather than a theorem: a public theorem over this
list of hypotheses makes writing the `.olean` take very long (Lean 4.34.1 scans the statements of
public theorems). -/
def hotSlot : {i : SpreadIncidence (AtSpread.jointSpread a F levels e₀ he₀) //
    i.Equivariant (AtSpread.decks a F levels e₀ he₀)} :=
  ⟨hotInc a F levels e₀ he₀ hc hs₁ e tp dp f full hr sq maps h i so hso sx j hj e' B initial seed
      room seedPt face closed hX hX₁ reads le₁ le₂ hK φ φD hφ hroom τ hτ hpoint ιx htable,
    SpreadIncidence.ofCentralArrow_equivariant _⟩

end Arrow


end SeedLines

end SectionConjecture.LogBound.TraceCharts
