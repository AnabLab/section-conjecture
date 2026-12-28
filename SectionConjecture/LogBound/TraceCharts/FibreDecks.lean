import SectionConjecture.LogBound.TraceCharts.PairSpread

/-!
# One orbit in each fibre of the spread: the frame changes

Item (c) of the H instruction (#2120). `JointSpread.FibreOrbit` (#5031) is the one hypothesis of
`JointDiagram.oneOrbit_ofIncidences`. This file reduces it to the change of each coordinate under
the frames, and proves everything else on the actual frames over the spread:

* `RoomPoints.coordAt_comp`: an equivariant coordinate changes the same way at every point
  (`trSol_comp` of openai/math).
* `SeedLines.JointSpread.Decks`: frame changes on `T`, transitive on each fibre of `W`.
  `SeedLines.SpreadIncidence.Equivariant`: frame changes of the descent algebra of an incidence,
  compatible with `θ`, change its coordinate as `act` says. `JointSpread.fibreOrbit_of_decks`:
  together they give `FibreOrbit`.
* `FullRoom.exists_deck_eq`: in a full room over a connected base, the frame changes act
  transitively on the points over one point of the base. This also holds over the centre of a
  cusp, where these points do not extend to the punctured room. Both points move along an étale
  path to a point off the centre (`FullRoom.exists_offCentre`), where they extend
  (`Room.pass`) and are compared by the torsor of frames (`Torsor.unique`, `FullRoom.ext`).
* `SeedLines.AtSpread.decks`: the frame changes on the actual frames over the spread, `roomDeck`
  (#4989) on every sheet, transitive on each fibre of `W`.
* `SpreadIncidence.ofRoom_equivariant`, `SpreadIncidence.ofActualPair_equivariant`: incidences in
  the frames of one or two vertices are equivariant once their coordinate is.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry Polynomial
open OAI.NumberTheory.Transcendence.OverPoint
open scoped TensorProduct

/-! ### Equivariant coordinates -/

namespace RoomPoints

variable {R A : Type} [CommRing R] [CommRing A] [ConnectedSpace (PrimeSpectrum R)]
  [Algebra R A] [Algebra.Etale R A] [Module.Finite R A] {x : (EtSite (Sp R)).pt} {V : Type}

/-- **An equivariant coordinate.** If composing with an automorphism `d` of the algebra changes
the coordinate by `f` at the base point, it does so at every point. -/
theorem coordAt_comp {c : Sol x.rv A → V} (hc : ∀ (g : EtPath x x) p, c (g.trSol p) = c p)
    (d : A →ₐ[R] A) (f : V → V) (hd : ∀ s, c (s.comp d) = f (c s)) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] (t : A →+* Ω) : coordAt x c (t.comp d.toRingHom) = f (coordAt x c t) := by
  have he : (RingHom.id Ω).comp (ofRing (t.comp (algebraMap R A))).rv =
      (ofRing ((t.comp d.toRingHom).comp (algebraMap R A))).rv := by
    rw [RingHom.id_comp, rv_ofRing, rv_ofRing]
    exact RingHom.ext fun r => by simp
  rw [coordAt_eq_coordOf, coordAt_eq_coordOf, coordOf_embedding hc
    (EtEmbedding.ofRing (RingHom.id Ω) he) ((point t).comp d) (point (t.comp d.toRingHom))
    fun _ => rfl]
  unfold coordOf
  rw [← Site.FPath.trSol_symm, Site.FPath.trSol_comp]
  exact hd _

end RoomPoints

/-! ### Ring maps from a sheet -/

namespace SheetAlgebras

variable {A G E : Type} [CommRing A] [Group G] [CommRing E]
  {C : PuncturedLineData A} {c : A} {F : Torsor C.B G} {e : ℕ+} (r : Room c F e)
  {base : A →+* E} (h : ClearOver C c base)

/-- Two ring maps from a sheet agree if they agree on its base and on the room. -/
theorem sheet_ext {Ω : Type} [CommRing Ω] {f f' : Sheet r h →+* Ω}
    (h₁ : f.comp (algebraMap E (Sheet r h)) = f'.comp (algebraMap E (Sheet r h)))
    (h₂ : f.comp (res r h) = f'.comp (res r h)) : f = f' := by
  let := (central r h).toAlgebra
  let g : E ⊗[r.D] r.E →+* Ω := f
  let g' : E ⊗[r.D] r.E →+* Ω := f'
  have hg : g = g' := by
    refine RingHom.ext fun x => ?_
    induction x with
    | tmul w y =>
      have hw : g (w ⊗ₜ 1) = g' (w ⊗ₜ 1) := RingHom.congr_fun h₁ w
      have hy : g (1 ⊗ₜ y) = g' (1 ⊗ₜ y) := RingHom.congr_fun h₂ y
      have hm : w ⊗ₜ[r.D] y = (w ⊗ₜ (1 : r.E)) * ((1 : E) ⊗ₜ y) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hm, map_mul, map_mul, hw, hy]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  exact hg

end SheetAlgebras

/-! ### The frame changes act transitively on the points of a full room -/

namespace FullRoom

variable {A G : Type} [CommRing A] [Group G] {C : PuncturedLineData A} {c : A} {e : ℕ+}
  {F : Torsor C.B G} {r : Room c F e}

/-- **A point of the base of a room off the centre.** Its line coordinate `z` is not zero. -/
theorem exists_offCentre (d₀ : r.D →+* ℂ) :
    ∃ (d₁ : r.D →+* ℂ) (b : A →+* ℂ) (z : ℂ), z ≠ 0 ∧
      d₁.comp (algebraMap A[X] r.D) = eval₂RingHom b z := by
  classical
  let b : A →+* ℂ := (d₀.comp (algebraMap A[X] r.D)).comp Polynomial.C
  have monic : (shade C c e).Monic := by
    classical
    exact monic_prod_of_monic _ _ fun i _ => monic_X_pow_add_C _ e.pos.ne'
  have hP : (X * (shade C c e).map b) ≠ 0 := (monic_X.mul (monic.map b)).ne_zero
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (X * (shade C c e).map b).roots.toFinset
  have hz' : (X * (shade C c e).map b).eval z ≠ 0 := fun h0 =>
    hz (Multiset.mem_toFinset.mpr ((mem_roots hP).mpr h0))
  rw [eval_mul, eval_X] at hz'
  have unit : IsUnit (eval₂RingHom b z (shade C c e)) := by
    rw [coe_eval₂RingHom, eval₂_eq_eval_map]
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hz')
  exact ⟨IsLocalization.Away.lift (S := r.D) (shade C c e) unit, b, z, left_ne_zero_of_mul hz',
    IsLocalization.lift_comp _⟩

/-- **The frame changes act transitively on the points of a full room over one point of its
base.** Here `σ g` is a change of frame `g` (`FullRoom.deck`). The points need not extend to the
punctured room: over the centre of a cusp they do not. Move both along an étale path of the
connected base to a point off the centre. There they extend (`Room.pass`), the torsor of frames
relates them (`Torsor.unique`), and `FullRoom.ext` gives the change of frame. Move back
(`trSol_comp`). -/
theorem exists_deck_eq (hr : FullRoom r) [ConnectedSpace (PrimeSpectrum r.D)]
    (σ : G → (r.E →ₐ[r.D] r.E))
    (hσ : ∀ g, ∃ η : r.M →+* r.M, (∀ x, η (algebraMap r.E r.M x) = algebraMap r.E r.M (σ g x)) ∧
      ∀ y, η (r.take y) = r.take (F.act g⁻¹ y))
    (s s' : r.E →+* ℂ) (h : s.comp (algebraMap r.D r.E) = s'.comp (algebraMap r.D r.E)) :
    ∃ g, s' = s.comp (σ g).toRingHom := by
  classical
  obtain ⟨d₁, b, z, hz, hd₁⟩ := exists_offCentre (r := r) (s.comp (algebraMap r.D r.E))
  obtain ⟨γ⟩ := EtSite.path_nonempty (ofRing (s.comp (algebraMap r.D r.E))) (ofRing d₁)
  let p : Sol (ofRing (s.comp (algebraMap r.D r.E))).rv r.E := RoomPoints.point s
  let p' : Sol (ofRing (s.comp (algebraMap r.D r.E))).rv r.E :=
    ⟨s', fun x => (RingHom.congr_fun h x).symm.trans
      (RingHom.congr_fun (rv_ofRing (s.comp (algebraMap r.D r.E))) x).symm⟩
  have hover (q : Sol (ofRing d₁).rv r.E) :
      (q.toRingHom : r.E →+* ℂ).comp r.rail = eval₂RingHom b z := by
    refine RingHom.ext fun x => ?_
    have h1 := q.commutes (algebraMap A[X] r.D x)
    have h2 := RingHom.congr_fun (rv_ofRing d₁) (algebraMap A[X] r.D x)
    exact (h1.trans h2).trans (RingHom.congr_fun hd₁ x)
  have hu : c ∈ C.holes → IsUnit z := fun _ => isUnit_iff_ne_zero.mpr hz
  obtain ⟨k, hk, hkA, hkw⟩ := r.pass b z hu (γ.trSol p).toRingHom (hover _)
  obtain ⟨k', hk', hkA', hkw'⟩ := r.pass b z hu (γ.trSol p').toRingHom (hover _)
  have hC (a : A) : algebraMap A[X] C.B (Polynomial.C a) = algebraMap A C.B a := by
    rw [IsScalarTower.algebraMap_apply A A[X] C.B a, Polynomial.algebraMap_eq]
  let x₀ : C.B →+* ℂ := (k.comp r.take).comp (algebraMap C.B F)
  have hx : (k'.comp r.take).comp (algebraMap C.B F) = x₀ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers C.divisor)
      (Polynomial.ringHom_ext (fun a => ?_) ?_)
    · simp only [x₀, RingHom.comp_apply, hC, hkA, hkA']
    · simp only [x₀, RingHom.comp_apply]
      exact hkw'.trans hkw.symm
  let y : Sol x₀ F := ⟨k.comp r.take, fun _ => rfl⟩
  let y' : Sol x₀ F := ⟨k'.comp r.take, fun b' => RingHom.congr_fun hx b'⟩
  obtain ⟨g, hg, -⟩ := F.unique x₀ y y'
  obtain ⟨η, hη, hηt⟩ := hσ g
  have hkk : k.comp η = k' := by
    refine hr.ext _ _ (fun q => ?_) (fun a => ?_)
    · change k (η (algebraMap r.E r.M (r.rail q))) = _
      rw [hη, show σ g (r.rail q) = r.rail q from (σ g).commutes _, hk, hk']
      exact (RingHom.congr_fun (hover _) q).trans (RingHom.congr_fun (hover _) q).symm
    · change k (η (r.take a)) = k' (r.take a)
      rw [hηt]
      exact congrArg (fun t : Sol x₀ F => t a) hg
  have hq : (γ.trSol p).comp (σ g) = γ.trSol p' := Sol.ext fun x => by
    have h3 := RingHom.congr_fun hkk (algebraMap r.E r.M x)
    rw [RingHom.comp_apply, hη, hk, hk'] at h3
    exact h3
  have hp : p.comp (σ g) = p' :=
    γ.trSol.injective ((Site.FPath.trSol_comp γ p (σ g)).trans hq)
  exact ⟨g, RingHom.ext fun x => (congrArg (fun t : Sol _ r.E => t x) hp).symm⟩

/-- **The frame changes act transitively on the points with values in a subfield of `ℂ`.** -/
theorem exists_deck_eq' (hr : FullRoom r) [ConnectedSpace (PrimeSpectrum r.D)]
    (σ : G → (r.E →ₐ[r.D] r.E))
    (hσ : ∀ g, ∃ η : r.M →+* r.M, (∀ x, η (algebraMap r.E r.M x) = algebraMap r.E r.M (σ g x)) ∧
      ∀ y, η (r.take y) = r.take (F.act g⁻¹ y))
    {K : Type} [Field K] (ι : K →+* ℂ) (s s' : r.E →+* K)
    (h : s.comp (algebraMap r.D r.E) = s'.comp (algebraMap r.D r.E)) :
    ∃ g, s' = s.comp (σ g).toRingHom := by
  obtain ⟨g, hg⟩ := exists_deck_eq hr σ hσ (ι.comp s) (ι.comp s')
    (by rw [RingHom.comp_assoc, h, ← RingHom.comp_assoc])
  exact ⟨g, RingHom.ext fun x => ι.injective (RingHom.congr_fun hg x)⟩

end FullRoom

/-! ### Changes of frame and the products of two pullbacks -/

namespace DeskPairs

variable {R₀ T : Type} [CommRing R₀] [CommRing T] (κ : R₀ →+* T) (Φ : T →+* T)

/-- A change of frame of one room, pulled back to the desk, followed into `T`. -/
theorem pullMap_pullDeck {D E : Type} [CommRing D] [CommRing E] [Algebra D E] [Algebra D R₀]
    (ρ : E →+* T) (h : κ.comp (algebraMap D R₀) = ρ.comp (algebraMap D E)) (dk : E →ₐ[D] E)
    (hκ : Φ.comp κ = κ) (hρ : Φ.comp ρ = ρ.comp dk.toRingHom) :
    (pullMap κ ρ h).comp (pullDeck dk).toRingHom = Φ.comp (pullMap κ ρ h) := by
  refine RingHom.ext fun p => ?_
  induction p with
  | tmul r x =>
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pullDeck_tmul,
      pullMap_tmul, map_mul]
    rw [← RingHom.comp_apply Φ κ, hκ, ← RingHom.comp_apply Φ ρ, hρ]
    rfl
  | add x y hx hy => simp only [RingHom.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]

variable {D₁ E₁ D₂ E₂ : Type} [CommRing D₁] [CommRing E₁] [CommRing D₂] [CommRing E₂]
  [Algebra D₁ E₁] [Algebra D₂ E₂] [alg₁ : Algebra D₁ R₀] [alg₂ : Algebra D₂ R₀]

/-- Changes of frame of both rooms, on the product over the desk, followed into `T`. -/
theorem pairMap_pairDeck (ρ₁ : E₁ →+* T) (ρ₂ : E₂ →+* T)
    (h₁ : κ.comp (algebraMap D₁ R₀) = ρ₁.comp (algebraMap D₁ E₁))
    (h₂ : κ.comp (algebraMap D₂ R₀) = ρ₂.comp (algebraMap D₂ E₂))
    (dk₁ : E₁ →ₐ[D₁] E₁) (dk₂ : E₂ →ₐ[D₂] E₂) (hκ : Φ.comp κ = κ)
    (hρ₁ : Φ.comp ρ₁ = ρ₁.comp dk₁.toRingHom) (hρ₂ : Φ.comp ρ₂ = ρ₂.comp dk₂.toRingHom) :
    (pairMap κ ρ₁ ρ₂ h₁ h₂).comp (pairDeck dk₁ dk₂).toRingHom =
      Φ.comp (pairMap κ ρ₁ ρ₂ h₁ h₂) := by
  refine RingHom.ext fun p => ?_
  induction p using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pairDeck_tmul,
      pairMap_tmul, map_mul]
    have e₁ := RingHom.congr_fun (pullMap_pullDeck κ Φ ρ₁ h₁ dk₁ hκ hρ₁) x
    have e₂ := RingHom.congr_fun (pullMap_pullDeck κ Φ ρ₂ h₂ dk₂ hκ hρ₂) y
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e₁ e₂
    rw [e₁, e₂]
  | add x y hx hy => simp only [RingHom.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]

end DeskPairs

/-! ### The criterion -/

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

variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

/-- **Frame changes on the frames over the spread**, transitive on each fibre of `W`. -/
structure JointSpread.Decks (Js : a.JointSpread F levels e₀ he₀) where
  /-- The change of the frames by `g`. -/
  deck : a.VertexChanges F levels → (Js.T →ₐ[Js.W] Js.T)
  /-- Two points of `T` over one point of `W` differ by a change of the frames. -/
  torsor : ∀ t t' : Js.T →+* qbar,
    t.comp (algebraMap Js.W Js.T) = t'.comp (algebraMap Js.W Js.T) →
      ∃ g, t' = t.comp (deck g).toRingHom

/-- **An equivariant incidence.** Changes of frame `d g` of its descent algebra, compatible with
`θ` and the frame changes on `T`, change its coordinate as its `act g` says. -/
def SpreadIncidence.Equivariant {Js : a.JointSpread F levels e₀ he₀} (Δ : Js.Decks)
    (x : SpreadIncidence Js) : Prop :=
  ∃ d : a.VertexChanges F levels → (x.inc.P →ₐ[x.inc.R₀] x.inc.P),
    (∀ g, x.θ.comp (d g).toRingHom = (Δ.deck g).toRingHom.comp x.θ) ∧
      ∀ g s, x.inc.coord (s.comp (d g)) = x.inc.act g (x.inc.coord s)

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- **One orbit in each fibre of the spread** for equivariant incidences. Two points of `T` over
one point of `W` differ by a change of the frames `g`. It changes every coordinate by `act g`
(`RoomPoints.coordAt_comp`). -/
theorem JointSpread.fibreOrbit_of_decks {Js : a.JointSpread F levels e₀ he₀} (Δ : Js.Decks)
    {Λ : Type} (inc : Λ → SpreadIncidence Js) (h : ∀ α, (inc α).Equivariant Δ) :
    Js.FibreOrbit inc := by
  intro t t' htt
  obtain ⟨g, rfl⟩ := Δ.torsor t t' htt
  refine ⟨g, fun α => ?_⟩
  obtain ⟨d, hθ, hc⟩ := h α
  unfold SpreadIncidence.readT
  rw [RingHom.comp_assoc, ← hθ g, ← RingHom.comp_assoc]
  exact (RoomPoints.coordAt_comp (inc α).inc.invariant (d g) _ (hc g) _).symm

/-! ### The frame changes on the actual frames over the spread -/

namespace AtSpread

variable (a F levels e₀ he₀)

/-- The change of frame `γ` at a vertex, on its sheet over the base of the continuation. -/
def sheetDeck (v : Σ t, J t) (γ : GL (F v.1).I (ZMod (2 ^ levels v.1))) :
    sheet a F levels e₀ he₀ v →ₐ[W a] sheet a F levels e₀ he₀ v :=
  letI := (SheetAlgebras.central (AtOrder.room a F levels e₀ he₀ v) (clearW a v)).toAlgebra
  Algebra.TensorProduct.map (AlgHom.id (W a) (W a)) (a.roomDeck F levels e₀ he₀ v γ)

omit [DecidableEq S] [∀ i, DecidableEq (J i)] in
theorem sheetDeck_res (v : Σ t, J t) (γ : GL (F v.1).I (ZMod (2 ^ levels v.1)))
    (x : (AtOrder.room a F levels e₀ he₀ v).E) :
    sheetDeck a F levels e₀ he₀ v γ (SheetAlgebras.res _ (clearW a v) x) =
      SheetAlgebras.res _ (clearW a v) (a.roomDeck F levels e₀ he₀ v γ x) := by
  let := (SheetAlgebras.central (AtOrder.room a F levels e₀ he₀ v) (clearW a v)).toAlgebra
  change Algebra.TensorProduct.map _ _ ((1 : W a) ⊗ₜ[_] x) = (1 : W a) ⊗ₜ[_] _
  simp

omit [DecidableEq S] [∀ i, DecidableEq (J i)] in
theorem sheetDeck_commutes (g : a.VertexChanges F levels) (v : Σ t, J t) (w : W a) :
    (sheetDeck a F levels e₀ he₀ v (g v.1 v.2)).toRingHom (algebraMap (W a) _ w) =
      algebraMap (W a) (sheet a F levels e₀ he₀ v) (RingHom.id (W a) w) :=
  (sheetDeck a F levels e₀ he₀ v (g v.1 v.2)).commutes w

/-- **The changes of the frames** on the frames over the spread: `roomDeck` on every sheet. -/
def deck (g : a.VertexChanges F levels) : T a F levels e₀ he₀ →ₐ[W a] T a F levels e₀ he₀ :=
  { PiBase.map (RingHom.id (W a))
      (fun v => (sheetDeck a F levels e₀ he₀ v (g v.1 v.2)).toRingHom)
      (sheetDeck_commutes a F levels e₀ he₀ g) with
    commutes' := fun w => PiBase.map_algebraMap _ _ (sheetDeck_commutes a F levels e₀ he₀ g) w }

theorem deck_single (g : a.VertexChanges F levels) (v : Σ t, J t)
    (x : sheet a F levels e₀ he₀ v) :
    deck a F levels e₀ he₀ g (PiTensorProduct.singleAlgHom (R := W a)
      (A := sheet a F levels e₀ he₀) v x) =
      PiTensorProduct.singleAlgHom (R := W a) (A := sheet a F levels e₀ he₀) v
        (sheetDeck a F levels e₀ he₀ v (g v.1 v.2) x) :=
  PiBase.map_single _ _ (sheetDeck_commutes a F levels e₀ he₀ g) v x

variable [Nontrivial (C.P.Cover B.ring)]

/-- The frame changes on the frames are the changes of frame of the rooms. -/
theorem deck_frame (g : a.VertexChanges F levels) (v : Σ t, J t) :
    (deck a F levels e₀ he₀ g).toRingHom.comp ((jointSpread a F levels e₀ he₀).frame v) =
      ((jointSpread a F levels e₀ he₀).frame v).comp
        (a.roomDeck F levels e₀ he₀ v (g v.1 v.2)).toRingHom := by
  refine RingHom.ext fun x => ?_
  change deck a F levels e₀ he₀ g (PiTensorProduct.singleAlgHom (R := W a)
      (A := sheet a F levels e₀ he₀) v (SheetAlgebras.res _ (clearW a v) x)) =
    PiTensorProduct.singleAlgHom (R := W a) (A := sheet a F levels e₀ he₀) v
      (SheetAlgebras.res _ (clearW a v) (a.roomDeck F levels e₀ he₀ v (g v.1 v.2) x))
  rw [deck_single, sheetDeck_res]

/-- **The changes of the frames on the actual frames over the spread** are transitive on each
fibre of `W`: on each sheet by `FullRoom.exists_deck_eq'`, as the rooms are full
(`seedRoom_full`). -/
def decks : (jointSpread a F levels e₀ he₀).Decks where
  deck := deck a F levels e₀ he₀
  torsor t t' h := by
    classical
    have hv (v : Σ t, J t) : ∃ γ, t'.comp ((jointSpread a F levels e₀ he₀).frame v) =
        (t.comp ((jointSpread a F levels e₀ he₀).frame v)).comp
          (a.roomDeck F levels e₀ he₀ v γ).toRingHom := by
      have := (a.line v.1).M.D.isDomain
      have : IsDomain (AtOrder.room a F levels e₀ he₀ v).D := SheetAlgebras.isDomain _
      have : IrreducibleSpace (PrimeSpectrum (AtOrder.room a F levels e₀ he₀ v).D) :=
        PrimeSpectrum.irreducibleSpace
      have : ConnectedSpace (PrimeSpectrum (AtOrder.room a F levels e₀ he₀ v).D) :=
        IrreducibleSpace.connectedSpace _
      refine FullRoom.exists_deck_eq' ((a.line v.1).seedRoom_full (he₀ v.1) v.2)
        (a.roomDeck F levels e₀ he₀ v)
        (roomDeck_spec (a := a) (F := F) (levels := levels) (e₀ := e₀) (he₀ := he₀) v)
        (algebraMap qbar ℂ) _ _ (RingHom.ext fun x => ?_)
      simp only [RingHom.comp_apply]
      rw [(jointSpread a F levels e₀ he₀).frame_base]
      exact RingHom.congr_fun h _
    choose γ hγ using hv
    refine ⟨fun t j => γ ⟨t, j⟩, ?_⟩
    let _ : Algebra (W a) qbar := (t.comp (algebraMap (W a) (T a F levels e₀ he₀))).toAlgebra
    let f' : T a F levels e₀ he₀ →ₐ[W a] qbar :=
      { t' with commutes' := fun w => (RingHom.congr_fun h w).symm }
    let f : T a F levels e₀ he₀ →ₐ[W a] qbar :=
      { t.comp (deck a F levels e₀ he₀ fun t j => γ ⟨t, j⟩).toRingHom with
        commutes' := fun w => congrArg t ((deck a F levels e₀ he₀ _).commutes w) }
    have hff : f' = f := PiTensorProduct.algHom_ext fun v => by
      refine AlgHom.coe_ringHom_injective (SheetAlgebras.sheet_ext _ (clearW a v) ?_ ?_)
      · exact RingHom.ext fun w => ((f'.comp _).commutes w).trans ((f.comp _).commutes w).symm
      · have e₂ := congrArg (fun φ => t.comp φ)
          (deck_frame a F levels e₀ he₀ (fun t j => γ ⟨t, j⟩) v)
        exact (hγ v).trans e₂.symm
    exact RingHom.ext fun x => congrArg (fun φ : T a F levels e₀ he₀ →ₐ[W a] qbar => φ x) hff

end AtSpread

/-! ### Incidences in one or two vertex frames are equivariant -/

namespace SpreadIncidence

variable [Nontrivial (C.P.Cover B.ring)]

/-- **An incidence in the frame of one vertex is equivariant** once its coordinate changes by
`act γ` under the change of frame `roomDeck v γ`. -/
theorem ofRoom_equivariant (v : Σ t, J t) (kind : DiagramKind)
    [ConnectedSpace (PrimeSpectrum (AtOrder.room a F levels e₀ he₀ v).D)] {Value : Type}
    [Finite Value] (base : (EtSite (Sp (AtOrder.room a F levels e₀ he₀ v).D)).pt)
    (coord : Sol base.rv (AtOrder.room a F levels e₀ he₀ v).E → Value)
    (invariant : ∀ (g : EtPath base base) s, coord (g.trSol s) = coord s)
    (act : GL (F v.1).I (ZMod (2 ^ levels v.1)) → Value → Value)
    (hc : ∀ γ s, coord (s.comp (a.roomDeck F levels e₀ he₀ v γ)) = act γ (coord s)) :
    (ofRoom (AtSpread.jointSpread a F levels e₀ he₀) v kind base coord invariant act).Equivariant
      (AtSpread.decks a F levels e₀ he₀) :=
  ⟨fun g => a.roomDeck F levels e₀ he₀ v (g v.1 v.2),
    fun g => (AtSpread.deck_frame a F levels e₀ he₀ g v).symm, fun g s => hc (g v.1 v.2) s⟩

/-- **An incidence on two vertex frames over the actual desk is equivariant** once its
coordinate changes by `act γ₁ γ₂` under the changes of frame `PairDesk.deck γ₁ γ₂`. -/
theorem ofActualPair_equivariant (v₁ v₂ : Σ t, J t) (kind : DiagramKind) {Value : Type}
    [Finite Value] (base : (EtSite (Sp (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀)).pt)
    (coord : Sol base.rv (a.actualDesk F levels e₀ he₀ v₁ v₂).Alg → Value)
    (invariant : ∀ (g : EtPath base base) p, coord (g.trSol p) = coord p)
    (act : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1)) → GL (F v₂.1).I (ZMod (2 ^ levels v₂.1)) →
      Value → Value)
    (hc : ∀ γ₁ γ₂ s, coord (s.comp ((a.actualDesk F levels e₀ he₀ v₁ v₂).deck γ₁ γ₂)) =
      act γ₁ γ₂ (coord s)) :
    (ofActualPair v₁ v₂ kind base coord invariant act).Equivariant
      (AtSpread.decks a F levels e₀ he₀) := by
  refine ⟨fun g => (a.actualDesk F levels e₀ he₀ v₁ v₂).deck (g v₁.1 v₁.2) (g v₂.1 v₂.2),
    fun g => ?_, fun g s => hc _ _ s⟩
  have h := DeskPairs.pairMap_pairDeck (R₀ := (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀)
    (D₁ := (AtOrder.room a F levels e₀ he₀ v₁).D) (E₁ := (AtOrder.room a F levels e₀ he₀ v₁).E)
    (D₂ := (AtOrder.room a F levels e₀ he₀ v₂).D) (E₂ := (AtOrder.room a F levels e₀ he₀ v₂).E)
    (alg₁ := (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₁.toAlgebra)
    (alg₂ := (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂.toAlgebra)
    (T := AtSpread.T a F levels e₀ he₀)
    ((algebraMap (AtSpread.W a) (AtSpread.T a F levels e₀ he₀)).comp (AtSpread.deskToW a v₁ v₂))
    (AtSpread.deck a F levels e₀ he₀ g).toRingHom
    ((AtSpread.jointSpread a F levels e₀ he₀).frame v₁)
    ((AtSpread.jointSpread a F levels e₀ he₀).frame v₂)
    (frame_section (AtSpread.jointSpread a F levels e₀ he₀) (a.actualDesk F levels e₀ he₀ v₁ v₂)
      (AtSpread.deskToW a v₁ v₂) (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₁
      (AtSpread.deskToW_σ₁ a F levels e₀ he₀ v₁ v₂))
    (frame_section (AtSpread.jointSpread a F levels e₀ he₀) (a.actualDesk F levels e₀ he₀ v₁ v₂)
      (AtSpread.deskToW a v₁ v₂) (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂
      (AtSpread.deskToW_σ₂ a F levels e₀ he₀ v₁ v₂))
    (a.roomDeck F levels e₀ he₀ v₁ (g v₁.1 v₁.2)) (a.roomDeck F levels e₀ he₀ v₂ (g v₂.1 v₂.2))
    (RingHom.ext fun w => (AtSpread.deck a F levels e₀ he₀ g).commutes _)
    (AtSpread.deck_frame a F levels e₀ he₀ g v₁) (AtSpread.deck_frame a F levels e₀ he₀ g v₂)
  exact h

end SpreadIncidence

end SeedLines

end SectionConjecture.LogBound.TraceCharts
