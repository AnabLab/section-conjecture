import SectionConjecture.LogBound.TraceCharts.HReduction

/-!
# Central arrows at the original point of the spread

The geometric edge comparison of the H certificate (#2120): the clause of
`RegisteredFrames.at_mark` for a central arrow between two ordinary vertices.

At a point `t` of the spread `T` over a point `w` of its base, the point of the actual desk of
two vertices (`SpreadIncidence.ofActualPair`, through `DeskPairs.pairMap`) restricts on the
room of each vertex `v` to the room point `t ∘ frame v`. The tip comparison of an ordinary
vertex at a desk point therefore only depends on the room point of that vertex: it is the change
moving the room point, read on the frame torsor of the seed, to the frame at the mark below
(`RoomFramed`).

* `DeskPairs.pairMap_inl`, `DeskPairs.pairMap_inr`: the point of the product of two rooms
  over a desk reads the given frame on each room.
* `RoomPoints.exists_seat_path`: a map to `ℂ` over the point `u` of the base is a point over
  the seat of `u`, carried to the raw point of the map by the path of the identity embedding.
* `SeedLines.PairDesk.tipComparison_cmp_of_framed`,
  `SeedLines.PairDesk.tipComparison₂_cmp_of_framed`: the two tip comparisons of a desk point
  are the comparisons of its two room points.
* `SeedLines.exists_roomFramed`: over every point of the room base above a mark, every change
  is the comparison of some room point (a change of frame of the room, `roomDeck`, moves the
  comparison by its inverse).
* `SeedLines.actualDesk_tipBase_at`, `SeedLines.actualDesk_tipBase₂_at`: a seat at the point of
  the desk base below `w` lies over the mark of a vertex once the room point below `w` does.
* `SeedLines.arrowOfHall_at_mark`: the central arrow of two systems on one hall
  (`PairComparison.arrowOfHall`) reads its integral intertwiner at the desk point of `t`, along
  the field embedding of the original fibre, once the room points `t ∘ frame v` of its two
  vertices are registered at one mark of the hall.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry
open OAI.NumberTheory.Transcendence.OverPoint

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace DeskPairs

variable {R₀ T : Type} [CommRing R₀] [CommRing T]
  {D₁ E₁ D₂ E₂ : Type} [CommRing D₁] [CommRing E₁] [CommRing D₂] [CommRing E₂]
  [Algebra D₁ E₁] [Algebra D₂ E₂] [alg₁ : Algebra D₁ R₀] [alg₂ : Algebra D₂ R₀]
  {κ : R₀ →+* T} {ρ₁ : E₁ →+* T} {ρ₂ : E₂ →+* T}
  (h₁ : κ.comp (algebraMap D₁ R₀) = ρ₁.comp (algebraMap D₁ E₁))
  (h₂ : κ.comp (algebraMap D₂ R₀) = ρ₂.comp (algebraMap D₂ E₂))

/-- **The first endpoint reads the frame of its vertex**: the map of the product reads `ρ₁` on
the first room. -/
theorem pairMap_inl (x : E₁) :
    pairMap κ ρ₁ ρ₂ h₁ h₂ (inl R₀ D₂ E₂ x) = ρ₁ x := by
  rw [inl_apply, pairMap_tmul, map_one, mul_one, pullMap_tmul, map_one, one_mul]

/-- **The second endpoint reads the frame of its vertex**: the map of the product reads `ρ₂` on
the second room. -/
theorem pairMap_inr (x : E₂) :
    pairMap κ ρ₁ ρ₂ h₁ h₂ (inr R₀ D₁ E₁ x) = ρ₂ x := by
  rw [inr_apply, pairMap_tmul, map_one, one_mul, pullMap_tmul, map_one, one_mul]

end DeskPairs

namespace RoomPoints

variable {R A : Type} [CommRing R] [CommRing A] [ConnectedSpace (PrimeSpectrum R)]
  [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]

/-- **The raw point of a seat.** A map `ζ` of `A` to `ℂ` over the point `u` of `R` is a point
over the seat of `u`, and the path of the identity embedding of the seat into the raw geometric
point of `ζ` carries it to the raw point of `ζ`. -/
theorem exists_seat_path {u : R →+* ℂ} (ζ : A →+* ℂ) (hζ : ζ.comp (algebraMap R A) = u) :
    ∃ g : EtPath (EtalePathAction.seat u) (ofRing (ζ.comp (algebraMap R A))),
      g.trSol ((EtalePathAction.read u).symm ⟨ζ, fun r => RingHom.congr_fun hζ r⟩) =
        point ζ := by
  have he : (RingHom.id ℂ).comp (EtalePathAction.seat u).rv =
      (ofRing (ζ.comp (algebraMap R A))).rv := by
    rw [RingHom.id_comp, rv_ofRing, hζ]
    exact Sp.toRingHom_pt _
  let e : EtEmbedding (EtalePathAction.seat u) (ofRing (ζ.comp (algebraMap R A))) :=
    EtEmbedding.ofRing (RingHom.id ℂ) he
  exact ⟨e.path, DFunLike.ext _ _
    (e.path_trSol ((EtalePathAction.read u).symm ⟨ζ, fun r => RingHom.congr_fun hζ r⟩))⟩

end RoomPoints

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)
variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

local instance : Digit := ⟨2, Nat.prime_two⟩

/-- **A room point registered against a frame.** The point `p` of the room of the ordinary
vertex `v`, read on the frame torsor of its seed (`TipRead.frameRead`), is moved by the change
`b` to the frame of that torsor at the mark `s₀`: `b` is the comparison of `p` at `s₀`. -/
def RoomFramed (v : Σ t, J t) (hc : (a.line v.1).M.centre v.2 ∉ (a.line v.1).M.line.holes)
    (p : (AtOrder.room a F levels e₀ he₀ v).E →+* ℂ) (s₀ : (a.line v.1).cage.W.Mark)
    (b : GL (F v.1).I (ZMod (2 ^ levels v.1))) : Prop :=
  ((HallFrames.chosen (F v.1).frames).T (levels v.1)).push b
      (p.comp (TipRead.frameRead (AtOrder.room a F levels e₀ he₀ v) hc)) =
    ((HallFrames.chosen (F v.1).frames).frame (levels v.1) s₀).toRingHom

variable {a F levels e₀ he₀}

omit [Fintype S] [∀ i, Fintype (J i)] [DecidableEq S] [∀ i, DecidableEq (J i)] in
/-- **Every comparison is that of a room point.** Over a point `b₀` of the base of the room of
an ordinary vertex lying over the mark `s₀`, every change `b` is the comparison of a room point
at `s₀`. The room has a point over `b₀` (`Room.full`); a change of frame of the room
(`roomDeck`) moves its comparison by the inverse change. -/
theorem exists_roomFramed (v : Σ t, J t)
    (hc : (a.line v.1).M.centre v.2 ∉ (a.line v.1).M.line.holes)
    {b₀ : (AtOrder.room a F levels e₀ he₀ v).D →+* ℂ} {s₀ : (a.line v.1).cage.W.Mark}
    (hs : b₀.comp (TipRead.line (AtOrder.room a F levels e₀ he₀ v) hc) =
      ((a.line v.1).cage.W.loc s₀).toRingHom)
    (b : GL (F v.1).I (ZMod (2 ^ levels v.1))) :
    ∃ p : Sol b₀ (AtOrder.room a F levels e₀ he₀ v).E,
      RoomFramed a F levels e₀ he₀ v hc p.toRingHom s₀ b := by
  have := room_connectedSpace (a := a) (F := F) (levels := levels) (e₀ := e₀) (he₀ := he₀) v
  obtain ⟨p₀⟩ := (AtOrder.room a F levels e₀ he₀ v).full b₀
  obtain ⟨c, hc'⟩ := (((HallFrames.chosen (F v.1).frames).T (levels v.1)).bijective_pushSol
    (SeedEstimates.RootedSweep.deskPoint (HallFrames.chosen (F v.1).frames) (levels v.1)
      (TipRead.line (AtOrder.room a F levels e₀ he₀ v) hc)
      (TipRead.frameRead (AtOrder.room a F levels e₀ he₀ v) hc)
      (TipRead.frameRead_algebraMap (AtOrder.room a F levels e₀ he₀ v) hc) hs p₀)).2
    ((HallFrames.chosen (F v.1).frames).frame (levels v.1) s₀)
  obtain ⟨η, hη, ht⟩ := roomDeck_spec (a := a) (F := F) (levels := levels) (e₀ := e₀)
    (he₀ := he₀) v (b⁻¹ * c)
  have hd : ∀ y, a.roomDeck F levels e₀ he₀ v (b⁻¹ * c)
      (TipRead.frameRead (AtOrder.room a F levels e₀ he₀ v) hc y) =
      TipRead.frameRead (AtOrder.room a F levels e₀ he₀ v) hc
        (((F v.1).level (levels v.1)).act (b⁻¹ * c)⁻¹ y) :=
    fun y => TipRead.frameRead_deck (AtOrder.room a F levels e₀ he₀ v) hc hη ht y
  have h := SeedEstimates.RootedSweep.deskPoint_comp (HallFrames.chosen (F v.1).frames)
    (levels v.1) (TipRead.line (AtOrder.room a F levels e₀ he₀ v) hc)
    (TipRead.frameRead (AtOrder.room a F levels e₀ he₀ v) hc)
    (TipRead.frameRead_algebraMap (AtOrder.room a F levels e₀ he₀ v) hc) hs hd p₀
  refine ⟨p₀.comp (a.roomDeck F levels e₀ he₀ v (b⁻¹ * c)), ?_⟩
  unfold RoomFramed
  exact congrArg Sol.toRingHom ((congrArg (Torsor.pushSol _ b) h).trans
    (((Torsor.pushSol_mul _ b (b⁻¹ * c) _).symm.trans
      (congrArg (fun g => Torsor.pushSol _ g _) (mul_inv_cancel_left b c))).trans hc'))

variable {v₁ v₂ : Σ t, J t} (W : a.PairDesk F levels e₀ he₀ v₁ v₂)
  (hc : (a.line v₁.1).M.centre v₁.2 ∉ (a.line v₁.1).M.line.holes)
  (hc₂ : (a.line v₂.1).M.centre v₂.2 ∉ (a.line v₂.1).M.line.holes)

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- **The tip comparison of the first vertex is the comparison of its room point**: of the
restriction of the desk point to the room of the first vertex (`PairDesk.inl₁`). -/
theorem PairDesk.tipComparison_cmp_of_framed {u : W.R₀ →+* ℂ}
    {s₁ : (a.line v₁.1).cage.W.Mark}
    (hs₁ : u.comp (W.tipBase hc) = ((a.line v₁.1).cage.W.loc s₁).toRingHom)
    (x : Sol (EtalePathAction.seat u).rv W.Alg) {b : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1))}
    (hb : RoomFramed a F levels e₀ he₀ v₁ hc (x.toRingHom.comp W.inl₁) s₁ b) :
    (W.tipComparison hc hs₁).cmp x = b :=
  SeedEstimates.RootedSweep.deskCmp_eq (HallFrames.chosen (F v₁.1).frames) (levels v₁.1)
    (W.tipBase hc) (W.tipRead hc) (W.tipRead_algebraMap hc) hs₁
    (Sol.ext fun y => RingHom.congr_fun hb y)

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- **The tip comparison of the second vertex is the comparison of its room point**: of the
restriction of the desk point to the room of the second vertex (`PairDesk.inr₂`). -/
theorem PairDesk.tipComparison₂_cmp_of_framed {u : W.R₀ →+* ℂ}
    {s₂ : (a.line v₂.1).cage.W.Mark}
    (hs₂ : u.comp (W.tipBase₂ hc₂) = ((a.line v₂.1).cage.W.loc s₂).toRingHom)
    (x : Sol (EtalePathAction.seat u).rv W.Alg) {b : GL (F v₂.1).I (ZMod (2 ^ levels v₂.1))}
    (hb : RoomFramed a F levels e₀ he₀ v₂ hc₂ (x.toRingHom.comp W.inr₂) s₂ b) :
    (W.tipComparison₂ hc₂ hs₂).cmp x = b :=
  SeedEstimates.RootedSweep.deskCmp_eq (HallFrames.chosen (F v₂.1).frames) (levels v₂.1)
    (W.tipBase₂ hc₂) (W.tipRead₂ hc₂) (W.tipRead₂_algebraMap hc₂) hs₂
    (Sol.ext fun y => RingHom.congr_fun hb y)

variable [Nontrivial (C.P.Cover B.ring)]

/-- Below a point `w` of the base of the spread, the cage algebra of the first vertex reads the
desk base as the room base of that vertex below `w`: the location of a seat at `w` is that of
the room point. -/
theorem actualDesk_tipBase_at (w : AtSpread.W a →+* ℂ) :
    (w.comp (AtSpread.deskToW a v₁ v₂)).comp ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc) =
      (w.comp ((AtSpread.jointSpread a F levels e₀ he₀).centre v₁)).comp
        (TipRead.line (AtOrder.room a F levels e₀ he₀ v₁) hc) :=
  RingHom.ext fun _ =>
    congrArg w (RingHom.congr_fun (AtSpread.deskToW_σ₁ a F levels e₀ he₀ v₁ v₂) _)

/-- Below a point `w` of the base of the spread, the cage algebra of the second vertex reads the
desk base as the room base of that vertex below `w`. -/
theorem actualDesk_tipBase₂_at (w : AtSpread.W a →+* ℂ) :
    (w.comp (AtSpread.deskToW a v₁ v₂)).comp
        ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase₂ hc₂) =
      (w.comp ((AtSpread.jointSpread a F levels e₀ he₀).centre v₂)).comp
        (TipRead.line (AtOrder.room a F levels e₀ he₀ v₂) hc₂) :=
  RingHom.ext fun _ =>
    congrArg w (RingHom.congr_fun (AtSpread.deskToW_σ₂ a F levels e₀ he₀ v₁ v₂) _)

open SeedEstimates.RootedSweep in
/-- **The edge comparison at the original point.** Let `t` be a point of the spread over the
point `w` of its base, and let the seat `u` of the central arrow of two systems on one hall
(`PairComparison.arrowOfHall`) be the point of the desk base below `w`. If the room points
`t ∘ frame v` of the two vertices are registered at one mark `m₀` of the hall (their
comparisons at the marks `s₁`, `s₂` are the dock transports from `m₀` to the lifted marks), then
the arrow, read on the desk point of `t` along the field embedding of the original fibre, is the
integral intertwiner `C` reduced modulo `2 ^ K`. This is the clause of `RegisteredFrames.at_mark`
for a central arrow. -/
theorem arrowOfHall_at_mark {w : AtSpread.W a →+* ℂ} (t : Sol w (AtSpread.T a F levels e₀ he₀))
    {u : (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀ →+* ℂ}
    (hu : u = w.comp (AtSpread.deskToW a v₁ v₂))
    {s₁ : (a.line v₁.1).cage.W.Mark} {s₂ : (a.line v₂.1).cage.W.Mark}
    (hs₁ : u.comp ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc) =
      ((a.line v₁.1).cage.W.loc s₁).toRingHom)
    (hs₂ : u.comp ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase₂ hc₂) =
      ((a.line v₂.1).cage.W.loc s₂).toRingHom)
    {D₀ : Hall} {X₁ : ArithmeticSystem 2 D₀ (F v₁.1).I} {X₂ : ArithmeticSystem 2 D₀ (F v₂.1).I}
    (h₁ : X₁.Integral) (h₂ : X₂.Integral)
    (f₁ : Pass (a.line v₁.1).cage.W D₀) (f₂ : Pass (a.line v₂.1).cage.W D₀)
    (hX₁ : (F v₁.1).system = X₁.pull f₁) (hX₂ : (F v₂.1).system = X₂.pull f₂)
    (common : ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc).comp f₁.ψ =
      ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase₂ hc₂).comp f₂.ψ)
    {K : ℕ} (le₁ : K ≤ levels v₁.1) (le₂ : K ≤ levels v₂.1)
    (C : Matrix (F v₂.1).I (F v₁.1).I ℤ_[2])
    (hC : ∀ s t r, C * (h₁.trZ s t r).val = (h₂.trZ s t r).val * C)
    {m₀ : D₀.Mark} (e₁ : D₀.loc m₀ = D₀.loc (f₁.lift s₁))
    (e₂ : D₀.loc m₀ = D₀.loc (f₂.lift s₂))
    (hv₁ : RoomFramed a F levels e₀ he₀ v₁ hc
      (t.toRingHom.comp ((AtSpread.jointSpread a F levels e₀ he₀).frame v₁)) s₁
      (Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (levels v₁.1))
        (h₁.trZ m₀ (f₁.lift s₁) (D₀.dock e₁))))
    (hv₂ : RoomFramed a F levels e₀ he₀ v₂ hc₂
      (t.toRingHom.comp ((AtSpread.jointSpread a F levels e₀ he₀).frame v₂)) s₂
      (Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (levels v₂.1))
        (h₂.trZ m₀ (f₂.lift s₂) (D₀.dock e₂)))) :
    let α := SpreadIncidence.ofCentralArrow a F levels e₀ he₀
      (PairComparison.arrowOfHall hc hc₂ hs₁ hs₂ h₁ h₂ f₁ f₂ hX₁ hX₂ common le₁ le₂ C hC)
    let ζ := t.toRingHom.comp α.θ
    ∃ y : Sol α.inc.base.rv α.inc.P,
      (∃ g : EtPath α.inc.base (ofRing (ζ.comp (algebraMap α.inc.R₀ α.inc.P))),
        g.trSol y = RoomPoints.point ζ) ∧
      α.inc.coord y = C.map (PadicInt.toZModPow K) := by
  intro α ζ
  let ζ' : (a.actualDesk F levels e₀ he₀ v₁ v₂).Alg →+* ℂ := ζ
  have hζ : ζ'.comp
      (algebraMap (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀
        (a.actualDesk F levels e₀ he₀ v₁ v₂).Alg) = u :=
    RingHom.ext fun r => (congrArg t (α.θ_base r)).trans
      ((t.commutes _).trans (RingHom.congr_fun hu.symm r))
  obtain ⟨g, hg⟩ := RoomPoints.exists_seat_path (R := (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀)
    (A := (a.actualDesk F levels e₀ he₀ v₁ v₂).Alg) ζ' hζ
  have hl : ((EtalePathAction.read u).symm ⟨ζ', fun r => RingHom.congr_fun hζ r⟩).toRingHom.comp
      (a.actualDesk F levels e₀ he₀ v₁ v₂).inl₁ =
      t.toRingHom.comp ((AtSpread.jointSpread a F levels e₀ he₀).frame v₁) :=
    RingHom.ext fun x => congrArg t.toRingHom (DeskPairs.pairMap_inl
      (alg₁ := (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₁.toAlgebra)
      (alg₂ := (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂.toAlgebra) _ _ x)
  have hr : ((EtalePathAction.read u).symm ⟨ζ', fun r => RingHom.congr_fun hζ r⟩).toRingHom.comp
      (a.actualDesk F levels e₀ he₀ v₁ v₂).inr₂ =
      t.toRingHom.comp ((AtSpread.jointSpread a F levels e₀ he₀).frame v₂) :=
    RingHom.ext fun x => congrArg t.toRingHom (DeskPairs.pairMap_inr
      (alg₁ := (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₁.toAlgebra)
      (alg₂ := (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂.toAlgebra) _ _ x)
  generalize (EtalePathAction.read u).symm ⟨ζ', fun r => RingHom.congr_fun hζ r⟩ = y at hg hl hr
  refine ⟨y, ⟨g, hg⟩, ?_⟩
  refine PairComparison.arrowOfHall_matrix_registered hc hc₂ hs₁ hs₂ h₁ h₂ f₁ f₂ hX₁ hX₂
    common le₁ le₂ C hC e₁ e₂ y ?_ ?_
  · rw [show (PairComparison.ofTips hc hc₂ hs₁ hs₂).cmp₁ y = _ from
      (a.actualDesk F levels e₀ he₀ v₁ v₂).tipComparison_cmp_of_framed hc hs₁ y
        (hl ▸ hv₁)]
    exact reduce_map_toZModPow le₁ _
  · rw [show (PairComparison.ofTips hc hc₂ hs₁ hs₂).cmp₂ y = _ from
      (a.actualDesk F levels e₀ he₀ v₁ v₂).tipComparison₂_cmp_of_framed hc₂ hs₂ y
        (hr ▸ hv₂)]
    exact reduce_map_toZModPow le₂ _

end SeedLines

end SectionConjecture.LogBound.TraceCharts
