import SectionConjecture.LogBound.SeedEstimates.DeskFrames
import SectionConjecture.LogBound.TraceCharts.RoomOrbits

/-!
# The frame comparison on a desk at an ordinary vertex

Part of #2120 (H instruction (c), trmark 189–220: the auxiliary vector at a tip). Off the holes
the punctured room is the room itself (`notch = 1`), so the frame torsor maps into the room
(`TipRead.frameRead`), over the line of the room (`TipRead.line`, `w ↦ c + X ^ e`). Through the
first factor of a desk (`DeskPairs.inl`) this gives the two maps that
`RootedSweep.FrameComparison.ofFrame` needs: `PairDesk.tipBase` from the cage algebra to the
desk base and `PairDesk.tipRead` from the frame torsor to the desk algebra, compatible with each
other (`PairDesk.tipRead_algebraMap`) and with the changes of frame (`PairDesk.deck_tipRead`).
`PairDesk.tipComparison` is the resulting frame comparison on a desk of one ordinary vertex.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry
open Polynomial Matrix
open OAI.NumberTheory.Transcendence.OverPoint
open scoped TensorProduct

/-! ### The frame torsor in a room off the holes -/

namespace TipRead

variable {A G : Type} [CommRing A] [Group G] {C : PuncturedLineData A} {c : A} {e : ℕ+}
  {F : Torsor C.B G} (r : Room c F e) (hc : c ∉ C.holes)

include hc in
theorem peg_eq_one : r.peg = 1 := by
  simp [Room.peg, notch, hc]

/-- Off the holes the punctured room is the room. -/
def roomEquiv : r.E ≃ₐ[r.E] r.M :=
  haveI : IsLocalization.Away (1 : r.E) r.M := by
    rw [← peg_eq_one r hc]
    exact r.away
  IsLocalization.atUnit r.E r.M 1 isUnit_one

theorem roomEquiv_apply (x : r.E) : roomEquiv r hc x = algebraMap r.E r.M x := rfl

/-- **The frame torsor in the room**, off the holes. -/
def frameRead : F.A →+* r.E :=
  (roomEquiv r hc).symm.toRingEquiv.toRingHom.comp r.take

theorem algebraMap_frameRead (y : F.A) : algebraMap r.E r.M (frameRead r hc y) = r.take y :=
  (roomEquiv r hc).apply_symm_apply _

include hc in
theorem frameRead_injective_comp {x y : r.E} (h : algebraMap r.E r.M x = algebraMap r.E r.M y) :
    x = y :=
  (roomEquiv r hc).injective h

/-- **The line of the room**: the punctured line into the base of the room, `w ↦ c + X ^ e`. -/
def line : C.B →+* r.D :=
  C.ptHom ((algebraMap A[X] r.D).comp Polynomial.C)
    ((algebraMap A[X] r.D).comp Polynomial.C c + algebraMap A[X] r.D X ^ e.val)
    (fun i hi => by
      classical
      have unit : IsUnit (∏ i ∈ C.holes, (algebraMap A[X] r.D X ^ e.val +
          ((algebraMap A[X] r.D).comp Polynomial.C c - (algebraMap A[X] r.D).comp Polynomial.C i)))
          := by
        rw [← Finset.erase_eq_of_notMem hc, ← eval_shade]
        have eq : eval₂RingHom ((algebraMap A[X] r.D).comp Polynomial.C)
            (algebraMap A[X] r.D X) = algebraMap A[X] r.D :=
          Polynomial.ringHom_ext (fun x => eval₂_C ..) (eval₂_X ..)
        rw [← coe_eval₂RingHom, eq]
        exact IsLocalization.Away.algebraMap_isUnit _
      rw [add_comm, add_sub_assoc]
      exact (IsUnit.prod_iff ..).mp unit i hi)

/-- On the punctured line, the frame torsor read in the room lies over the line of the room. -/
theorem frameRead_algebraMap :
    (frameRead r hc).comp (algebraMap C.B F.A) = (algebraMap r.D r.E).comp (line r hc) := by
  refine C.hom_ext (fun a => frameRead_injective_comp r hc ?_) (frameRead_injective_comp r hc ?_)
  · rw [RingHom.comp_apply, algebraMap_frameRead, r.base, RingHom.comp_apply, line,
      PuncturedLineData.ptHom_base, RingHom.comp_apply]
  · rw [RingHom.comp_apply, algebraMap_frameRead, r.line, RingHom.comp_apply, line,
      PuncturedLineData.ptHom_w, RingHom.comp_apply, map_add, map_pow]

/-- A change of frame of the room acts on the frame torsor read in the room as `act g⁻¹`. -/
theorem frameRead_deck {g : G} {σ : r.E →ₐ[r.D] r.E} {η : r.M →+* r.M}
    (hη : ∀ x, η (algebraMap r.E r.M x) = algebraMap r.E r.M (σ x))
    (ht : ∀ y, η (r.take y) = r.take (F.act g⁻¹ y)) (y : F.A) :
    σ (frameRead r hc y) = frameRead r hc (F.act g⁻¹ y) := by
  apply frameRead_injective_comp r hc
  rw [← hη, algebraMap_frameRead, algebraMap_frameRead, ht]

end TipRead

/-! ### Frame indices of room points, also over the centre -/

namespace CuspRead

variable {A G : Type} [CommRing A] [Group G] {C : PuncturedLineData A} {c : A} {e : ℕ+}
  {F : Torsor C.B G} {r : Room c F e}

/-- **Changes agreeing on the frames move room points alike.** Two changes `τ`, `τ'` of a full
room, with lifts `η`, `η'` to the punctured room that agree on the frame torsor, move every
complex point of the room in the same way, also over the centre of a cusp. Move the point along
an étale path of the connected base off the centre. There it extends (`Room.pass`), and
`FullRoom.ext` compares the lifts. Then move back. -/
theorem comp_eq_of_take (hr : FullRoom r) [ConnectedSpace (PrimeSpectrum r.D)]
    {τ τ' : r.E →ₐ[r.D] r.E} {η η' : r.M →+* r.M}
    (hη : ∀ x, η (algebraMap r.E r.M x) = algebraMap r.E r.M (τ x))
    (hη' : ∀ x, η' (algebraMap r.E r.M x) = algebraMap r.E r.M (τ' x))
    (ht : ∀ y, η (r.take y) = η' (r.take y)) (s : r.E →+* ℂ) :
    s.comp τ.toRingHom = s.comp τ'.toRingHom := by
  classical
  obtain ⟨d₁, b, z, hz, hd₁⟩ := FullRoom.exists_offCentre (r := r) (s.comp (algebraMap r.D r.E))
  obtain ⟨γ⟩ := EtSite.path_nonempty (ofRing (s.comp (algebraMap r.D r.E))) (ofRing d₁)
  let p : Sol (ofRing (s.comp (algebraMap r.D r.E))).rv r.E := RoomPoints.point s
  have hover : ((γ.trSol p).toRingHom : r.E →+* ℂ).comp r.rail = eval₂RingHom b z := by
    refine RingHom.ext fun x => ?_
    have h1 := (γ.trSol p).commutes (algebraMap A[X] r.D x)
    have h2 := RingHom.congr_fun (rv_ofRing d₁) (algebraMap A[X] r.D x)
    exact (h1.trans h2).trans (RingHom.congr_fun hd₁ x)
  obtain ⟨k, hk, -, -⟩ := r.pass b z (fun _ => isUnit_iff_ne_zero.mpr hz)
    (γ.trSol p).toRingHom hover
  have hkk : k.comp η = k.comp η' := by
    refine hr.ext _ _ (fun q => ?_) (fun y => congrArg k (ht y))
    change k (η (algebraMap r.E r.M (r.rail q))) = k (η' (algebraMap r.E r.M (r.rail q)))
    rw [hη, hη', show τ (r.rail q) = r.rail q from τ.commutes _,
      show τ' (r.rail q) = r.rail q from τ'.commutes _]
  have hq : (γ.trSol p).comp τ = (γ.trSol p).comp τ' := Sol.ext fun x => by
    have h3 := RingHom.congr_fun hkk (algebraMap r.E r.M x)
    rw [RingHom.comp_apply, RingHom.comp_apply, hη, hη', hk, hk] at h3
    exact h3
  have hp : p.comp τ = p.comp τ' := γ.trSol.injective
    ((Site.FPath.trSol_comp γ p τ).trans (hq.trans (Site.FPath.trSol_comp γ p τ').symm))
  exact RingHom.ext fun x => congrArg (fun t : Sol _ r.E => t x) hp

variable (hr : FullRoom r) [ConnectedSpace (PrimeSpectrum r.D)] (σ : G → (r.E →ₐ[r.D] r.E))
  (hσ : ∀ g, ∃ η : r.M →+* r.M, (∀ x, η (algebraMap r.E r.M x) = algebraMap r.E r.M (σ g x)) ∧
    ∀ y, η (r.take y) = r.take (F.act g⁻¹ y))

include hσ in
/-- **Changes of frame act freely on the points of a room**, also over the centre. Off the
centre the lifts of the two changes agree on the extended point, so the frames are moved alike,
and the torsor is free (`Torsor.unique`). -/
theorem deck_injective (s : r.E →+* ℂ) {g g' : G}
    (h : s.comp (σ g).toRingHom = s.comp (σ g').toRingHom) : g = g' := by
  classical
  obtain ⟨d₁, b, z, hz, hd₁⟩ := FullRoom.exists_offCentre (r := r) (s.comp (algebraMap r.D r.E))
  obtain ⟨γ⟩ := EtSite.path_nonempty (ofRing (s.comp (algebraMap r.D r.E))) (ofRing d₁)
  let p : Sol (ofRing (s.comp (algebraMap r.D r.E))).rv r.E := RoomPoints.point s
  have hover : ((γ.trSol p).toRingHom : r.E →+* ℂ).comp r.rail = eval₂RingHom b z := by
    refine RingHom.ext fun x => ?_
    have h1 := (γ.trSol p).commutes (algebraMap A[X] r.D x)
    have h2 := RingHom.congr_fun (rv_ofRing d₁) (algebraMap A[X] r.D x)
    exact (h1.trans h2).trans (RingHom.congr_fun hd₁ x)
  obtain ⟨k, hk, -, -⟩ := r.pass b z (fun _ => isUnit_iff_ne_zero.mpr hz)
    (γ.trSol p).toRingHom hover
  obtain ⟨η, hη, hηt⟩ := hσ g
  obtain ⟨η', hη', hηt'⟩ := hσ g'
  have hp : p.comp (σ g) = p.comp (σ g') := Sol.ext fun x => RingHom.congr_fun h x
  have hq : (γ.trSol p).comp (σ g) = (γ.trSol p).comp (σ g') :=
    (Site.FPath.trSol_comp γ p (σ g)).symm.trans
      ((congrArg γ.trSol hp).trans (Site.FPath.trSol_comp γ p (σ g')))
  have := r.away
  have hkk : k.comp η = k.comp η' := IsLocalization.ringHom_ext (Submonoid.powers r.peg)
    (RingHom.ext fun x => by
      change k (η (algebraMap r.E r.M x)) = k (η' (algebraMap r.E r.M x))
      rw [hη, hη', hk, hk]
      exact congrArg (fun t : Sol _ r.E => t x) hq)
  let x₀ : C.B →+* ℂ := (k.comp r.take).comp (algebraMap C.B F)
  let y : Sol x₀ F := ⟨k.comp r.take, fun _ => rfl⟩
  have e₁ : y.comp (F.act g'⁻¹ : F →ₐ[C.B] F) = y.comp (F.act g⁻¹ : F →ₐ[C.B] F) :=
    Sol.ext fun a => by
    change k (r.take (F.act g'⁻¹ a)) = k (r.take (F.act g⁻¹ a))
    rw [← hηt, ← hηt']
    exact (RingHom.congr_fun hkk (r.take a)).symm
  obtain ⟨g₀, -, hu⟩ := F.unique x₀ y (y.comp (F.act g⁻¹ : F →ₐ[C.B] F))
  exact (hu g rfl).trans (hu g' e₁).symm

include hr hσ in
/-- **Changes of frame compose as a left action on the points of a full room**: `g` and then
`h` is `h * g`. No embedding of the room in the punctured room is needed. -/
theorem comp_deck_comp (s : r.E →+* ℂ) (g h : G) :
    (s.comp (σ g).toRingHom).comp (σ h).toRingHom = s.comp (σ (h * g)).toRingHom := by
  obtain ⟨ηg, hgE, hgT⟩ := hσ g
  obtain ⟨ηh, hhE, hhT⟩ := hσ h
  obtain ⟨ηhg, hhgE, hhgT⟩ := hσ (h * g)
  exact comp_eq_of_take hr (τ := (σ g).comp (σ h)) (τ' := σ (h * g)) (η := ηg.comp ηh)
    (η' := ηhg) (fun x => by rw [RingHom.comp_apply, hhE, hgE]; rfl) hhgE
    (fun y => by
      rw [RingHom.comp_apply, hhT, hgT, hhgT, _root_.mul_inv_rev, map_mul]
      rfl) s

/-- **The frame index** of a point `s` of a full room against a fixed point `e` over the same
point of the base: the change `c` with `s.comp (σ c) = e` (`exists_deck_eq`, unique by
`deck_injective`). -/
def deckIndex {b : r.D →+* ℂ} (e s : Sol b r.E) : G :=
  (FullRoom.exists_deck_eq hr σ hσ s.toRingHom e.toRingHom
    ((RingHom.ext fun d => s.commutes d).trans (RingHom.ext fun d => e.commutes d).symm)).choose

theorem deckIndex_spec {b : r.D →+* ℂ} (e s : Sol b r.E) :
    s.comp (σ (deckIndex hr σ hσ e s)) = e :=
  Sol.ext fun x => (RingHom.congr_fun (FullRoom.exists_deck_eq hr σ hσ s.toRingHom e.toRingHom
    ((RingHom.ext fun d => s.commutes d).trans
      (RingHom.ext fun d => e.commutes d).symm)).choose_spec x).symm

theorem deckIndex_unique {b : r.D →+* ℂ} {e s : Sol b r.E} {c' : G} (h : s.comp (σ c') = e) :
    c' = deckIndex hr σ hσ e s :=
  deck_injective σ hσ s.toRingHom (RingHom.ext fun x =>
    (congrArg (fun t : Sol b r.E => t x) h).trans
      (congrArg (fun t : Sol b r.E => t x) (deckIndex_spec hr σ hσ e s)).symm)

/-- A change of frame of the point moves its index on the right. -/
theorem deckIndex_comp {b : r.D →+* ℂ} (e s : Sol b r.E) (g : G) :
    deckIndex hr σ hσ e (s.comp (σ g)) = deckIndex hr σ hσ e s * g⁻¹ :=
  (deckIndex_unique hr σ hσ (Sol.ext fun x => by
    have h := RingHom.congr_fun (comp_deck_comp hr σ hσ s.toRingHom g
      (deckIndex hr σ hσ e s * g⁻¹)) x
    rw [inv_mul_cancel_right] at h
    exact h.trans (congrArg (fun t : Sol b r.E => t x) (deckIndex_spec hr σ hσ e s)))).symm

/-- **The index along a loop of the base.** Transporting the point along a loop `p` moves its
index on the left by the index of the transported fixed point. -/
theorem deckIndex_sol {b : r.D →+* ℂ} (p : EtalePathAction.Line b b) (e s : Sol b r.E) :
    deckIndex hr σ hσ e (EtalePathAction.sol p s) =
      deckIndex hr σ hσ e (EtalePathAction.sol p e) * deckIndex hr σ hσ e s := by
  refine (deckIndex_unique hr σ hσ (Sol.ext fun x => ?_)).symm
  have h := RingHom.congr_fun (comp_deck_comp hr σ hσ (EtalePathAction.sol p s).toRingHom
    (deckIndex hr σ hσ e s) (deckIndex hr σ hσ e (EtalePathAction.sol p e))) x
  refine h.symm.trans ?_
  have h₁ : (EtalePathAction.sol p s).comp (σ (deckIndex hr σ hσ e s)) =
      EtalePathAction.sol p e := by
    rw [← EtalePathAction.sol_comp, deckIndex_spec]
  have h₂ := deckIndex_spec hr σ hσ e (EtalePathAction.sol p e)
  exact (congrArg (fun t : Sol b r.E => t (σ _ x)) h₁).trans
    (congrArg (fun t : Sol b r.E => t x) h₂)

end CuspRead

/-! ### The two rooms in the product over a desk -/

namespace DeskPairs

variable {R₀ : Type} [CommRing R₀]
  {D₁ E₁ D₂ E₂ : Type} [CommRing D₁] [CommRing E₁] [CommRing D₂] [CommRing E₂]
  [Algebra D₁ E₁] [Algebra D₂ E₂] [alg₁ : Algebra D₁ R₀] [alg₂ : Algebra D₂ R₀]

variable (R₀ D₂ E₂) in
/-- The first room in the product: `x ↦ (1 ⊗ x) ⊗ 1`. -/
def inl : E₁ →+* Pair R₀ D₁ E₁ D₂ E₂ :=
  (Algebra.TensorProduct.includeLeftRingHom (R := R₀) (A := R₀ ⊗[D₁] E₁)
    (B := R₀ ⊗[D₂] E₂)).comp
    (Algebra.TensorProduct.includeRight : E₁ →ₐ[D₁] R₀ ⊗[D₁] E₁).toRingHom

theorem inl_apply (x : E₁) :
    inl R₀ D₂ E₂ x = ((1 : R₀) ⊗ₜ[D₁] x) ⊗ₜ[R₀] (1 : R₀ ⊗[D₂] E₂) := rfl

theorem inl_algebraMap (d : D₁) :
    inl R₀ D₂ E₂ (algebraMap D₁ E₁ d) =
      algebraMap R₀ (Pair R₀ D₁ E₁ D₂ E₂) (algebraMap D₁ R₀ d) := by
  rw [inl_apply, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one d, ← TensorProduct.smul_tmul]

theorem pairDeck_inl (τ₁ : E₁ →ₐ[D₁] E₁) (τ₂ : E₂ →ₐ[D₂] E₂) (x : E₁) :
    pairDeck (R₀ := R₀) τ₁ τ₂ (inl R₀ D₂ E₂ x) = inl R₀ D₂ E₂ (τ₁ x) := by
  rw [inl_apply, pairDeck_tmul, pullDeck_tmul, map_one]
  rfl

variable (R₀ D₁ E₁) in
/-- The second room in the product: `x ↦ 1 ⊗ (1 ⊗ x)`. -/
def inr : E₂ →+* Pair R₀ D₁ E₁ D₂ E₂ :=
  (Algebra.TensorProduct.includeRight (R := R₀) (A := R₀ ⊗[D₁] E₁)
    (B := R₀ ⊗[D₂] E₂)).toRingHom.comp
    (Algebra.TensorProduct.includeRight : E₂ →ₐ[D₂] R₀ ⊗[D₂] E₂).toRingHom

theorem inr_apply (x : E₂) :
    inr R₀ D₁ E₁ x = (1 : R₀ ⊗[D₁] E₁) ⊗ₜ[R₀] ((1 : R₀) ⊗ₜ[D₂] x) := rfl

theorem inr_algebraMap (d : D₂) :
    inr R₀ D₁ E₁ (algebraMap D₂ E₂ d) =
      algebraMap R₀ (Pair R₀ D₁ E₁ D₂ E₂) (algebraMap D₂ R₀ d) := by
  change Algebra.TensorProduct.includeRight (R := R₀) (A := R₀ ⊗[D₁] E₁)
    (Algebra.TensorProduct.includeRight (R := D₂) (A := R₀) (algebraMap D₂ E₂ d)) = _
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply D₂ R₀ (R₀ ⊗[D₂] E₂), AlgHom.commutes]

theorem pairDeck_inr (τ₁ : E₁ →ₐ[D₁] E₁) (τ₂ : E₂ →ₐ[D₂] E₂) (x : E₂) :
    pairDeck (R₀ := R₀) τ₁ τ₂ (inr R₀ D₁ E₁ x) = inr R₀ D₁ E₁ (τ₂ x) := by
  rw [inr_apply, pairDeck_tmul, pullDeck_tmul, map_one]
  rfl

end DeskPairs

/-! ### The frame comparison on a desk of an ordinary vertex -/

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
variable {v₁ v₂ : Σ t, J t} (W : a.PairDesk F levels e₀ he₀ v₁ v₂)
  (hc : (a.line v₁.1).M.centre v₁.2 ∉ (a.line v₁.1).M.line.holes)

/-- The cage algebra of the first vertex on the desk base, through the line of its room. -/
def PairDesk.tipBase : (a.line v₁.1).cage.W.A →+* W.R₀ :=
  W.σ₁.comp (TipRead.line (AtOrder.room a F levels e₀ he₀ v₁) hc)

/-- The frame torsor of the first vertex in the desk algebra, through its room. -/
def PairDesk.tipRead : (F v₁.1).level (levels v₁.1) →+* W.Alg :=
  letI := W.σ₁.toAlgebra
  letI := W.σ₂.toAlgebra
  (DeskPairs.inl W.R₀ (AtOrder.room a F levels e₀ he₀ v₂).D
    (AtOrder.room a F levels e₀ he₀ v₂).E).comp
    (TipRead.frameRead (AtOrder.room a F levels e₀ he₀ v₁) hc)

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- The two maps are compatible. -/
theorem PairDesk.tipRead_algebraMap :
    (W.tipRead hc).comp (algebraMap (a.line v₁.1).cage.W.A ((F v₁.1).level (levels v₁.1))) =
      (algebraMap W.R₀ W.Alg).comp (W.tipBase hc) :=
  RingHom.ext fun x =>
    (congrArg (DeskPairs.inl W.R₀ (AtOrder.room a F levels e₀ he₀ v₂).D
      (AtOrder.room a F levels e₀ he₀ v₂).E (alg₁ := W.σ₁.toAlgebra) (alg₂ := W.σ₂.toAlgebra))
      (RingHom.congr_fun (TipRead.frameRead_algebraMap
        (AtOrder.room a F levels e₀ he₀ v₁) hc) x)).trans
      (DeskPairs.inl_algebraMap (alg₁ := W.σ₁.toAlgebra) (alg₂ := W.σ₂.toAlgebra) _)

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- A change of frame at the first vertex acts on the frame torsor read in the desk as
`act g⁻¹`. -/
theorem PairDesk.deck_tipRead (g₁ : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1)))
    (g₂ : GL (F v₂.1).I (ZMod (2 ^ levels v₂.1))) (y : (F v₁.1).level (levels v₁.1)) :
    W.deck g₁ g₂ (W.tipRead hc y) = W.tipRead hc (((F v₁.1).level (levels v₁.1)).act g₁⁻¹ y) := by
  obtain ⟨η, hη, ht⟩ := roomDeck_spec (a := a) (F := F) (levels := levels) (e₀ := e₀)
    (he₀ := he₀) v₁ g₁
  exact (DeskPairs.pairDeck_inl (R₀ := W.R₀) (alg₁ := W.σ₁.toAlgebra)
    (alg₂ := W.σ₂.toAlgebra) (a.roomDeck F levels e₀ he₀ v₁ g₁) (a.roomDeck F levels e₀ he₀ v₂ g₂)
    (TipRead.frameRead (AtOrder.room a F levels e₀ he₀ v₁) hc y)).trans
    (congrArg (DeskPairs.inl W.R₀ (AtOrder.room a F levels e₀ he₀ v₂).D
      (AtOrder.room a F levels e₀ he₀ v₂).E (alg₁ := W.σ₁.toAlgebra) (alg₂ := W.σ₂.toAlgebra))
      (TipRead.frameRead_deck (AtOrder.room a F levels e₀ he₀ v₁) hc hη ht y))

local instance : Digit := ⟨2, Nat.prime_two⟩

/-- The monodromy of a loop of the desk at `u`, for the first vertex: `trZ` of its route in the
cage, at the mark `s₀` below `u`. -/
def PairDesk.tipMonodromy {u : W.R₀ →+* ℂ} {s₀ : (a.line v₁.1).cage.W.Mark}
    (hs₀ : u.comp (W.tipBase hc) = ((a.line v₁.1).cage.W.loc s₀).toRingHom)
    (γ : EtPath (EtalePathAction.seat u) (EtalePathAction.seat u)) :
    GL (F v₁.1).I (ZMod (2 ^ levels v₁.1)) :=
  ArithmeticSystem.toDigitRing (levels v₁.1) ((F v₁.1).integral.trZ s₀ s₀
    (SeedEstimates.RootedSweep.deskRoute (W.tipBase hc) hs₀ hs₀ γ))

/-- **The frame comparison of the first vertex of a desk**, ordinary there, at a complex point
`u` of the desk base over the mark `s₀`: changes of frame of the first room, and the monodromy
`tipMonodromy`. A change at the second vertex does not move it (`tipComparison_deck`). -/
def PairDesk.tipComparison {u : W.R₀ →+* ℂ} {s₀ : (a.line v₁.1).cage.W.Mark}
    (hs₀ : u.comp (W.tipBase hc) = ((a.line v₁.1).cage.W.loc s₀).toRingHom) :
    SeedEstimates.RootedSweep.FrameComparison u (fun g => W.deck g 1) (W.tipMonodromy hc hs₀) :=
  SeedEstimates.RootedSweep.FrameComparison.ofFrame (HallFrames.chosen (F v₁.1).frames)
    (levels v₁.1) (W.tipBase hc) (W.tipRead hc) (W.tipRead_algebraMap hc) hs₀
    (fun g => W.deck g 1) (fun g y => W.deck_tipRead hc g 1 y)

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- The deck law of the first comparison for both changes: only the first one acts. -/
theorem PairDesk.tipComparison_deck {u : W.R₀ →+* ℂ} {s₀ : (a.line v₁.1).cage.W.Mark}
    (hs₀ : u.comp (W.tipBase hc) = ((a.line v₁.1).cage.W.loc s₀).toRingHom)
    (g₁ : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1))) (g₂ : GL (F v₂.1).I (ZMod (2 ^ levels v₂.1)))
    (x : Sol (EtalePathAction.seat u).rv W.Alg) :
    (W.tipComparison hc hs₀).cmp (x.comp (W.deck g₁ g₂)) =
      (W.tipComparison hc hs₀).cmp x * g₁⁻¹ :=
  SeedEstimates.RootedSweep.deskCmp_comp (HallFrames.chosen (F v₁.1).frames) (levels v₁.1)
    (W.tipBase hc) (W.tipRead hc) (W.tipRead_algebraMap hc) hs₀ (W.deck_tipRead hc g₁ g₂)
    (EtalePathAction.read u x)

/-! #### The second vertex -/

section Second

variable (hc₂ : (a.line v₂.1).M.centre v₂.2 ∉ (a.line v₂.1).M.line.holes)

/-- The cage algebra of the second vertex on the desk base, through the line of its room. -/
def PairDesk.tipBase₂ : (a.line v₂.1).cage.W.A →+* W.R₀ :=
  W.σ₂.comp (TipRead.line (AtOrder.room a F levels e₀ he₀ v₂) hc₂)

/-- The frame torsor of the second vertex in the desk algebra, through its room. -/
def PairDesk.tipRead₂ : (F v₂.1).level (levels v₂.1) →+* W.Alg :=
  letI := W.σ₁.toAlgebra
  letI := W.σ₂.toAlgebra
  (DeskPairs.inr W.R₀ (AtOrder.room a F levels e₀ he₀ v₁).D
    (AtOrder.room a F levels e₀ he₀ v₁).E).comp
    (TipRead.frameRead (AtOrder.room a F levels e₀ he₀ v₂) hc₂)

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- The two maps of the second vertex are compatible. -/
theorem PairDesk.tipRead₂_algebraMap :
    (W.tipRead₂ hc₂).comp (algebraMap (a.line v₂.1).cage.W.A ((F v₂.1).level (levels v₂.1))) =
      (algebraMap W.R₀ W.Alg).comp (W.tipBase₂ hc₂) :=
  RingHom.ext fun x =>
    (congrArg (DeskPairs.inr W.R₀ (AtOrder.room a F levels e₀ he₀ v₁).D
      (AtOrder.room a F levels e₀ he₀ v₁).E (alg₁ := W.σ₁.toAlgebra) (alg₂ := W.σ₂.toAlgebra))
      (RingHom.congr_fun (TipRead.frameRead_algebraMap
        (AtOrder.room a F levels e₀ he₀ v₂) hc₂) x)).trans
      (DeskPairs.inr_algebraMap (alg₁ := W.σ₁.toAlgebra) (alg₂ := W.σ₂.toAlgebra) _)

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- A change of frame at the second vertex acts on its frame torsor read in the desk as
`act g⁻¹`. -/
theorem PairDesk.deck_tipRead₂ (g₁ : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1)))
    (g₂ : GL (F v₂.1).I (ZMod (2 ^ levels v₂.1))) (y : (F v₂.1).level (levels v₂.1)) :
    W.deck g₁ g₂ (W.tipRead₂ hc₂ y) =
      W.tipRead₂ hc₂ (((F v₂.1).level (levels v₂.1)).act g₂⁻¹ y) := by
  obtain ⟨η, hη, ht⟩ := roomDeck_spec (a := a) (F := F) (levels := levels) (e₀ := e₀)
    (he₀ := he₀) v₂ g₂
  exact (DeskPairs.pairDeck_inr (R₀ := W.R₀) (alg₁ := W.σ₁.toAlgebra)
    (alg₂ := W.σ₂.toAlgebra) (a.roomDeck F levels e₀ he₀ v₁ g₁) (a.roomDeck F levels e₀ he₀ v₂ g₂)
    (TipRead.frameRead (AtOrder.room a F levels e₀ he₀ v₂) hc₂ y)).trans
    (congrArg (DeskPairs.inr W.R₀ (AtOrder.room a F levels e₀ he₀ v₁).D
      (AtOrder.room a F levels e₀ he₀ v₁).E (alg₁ := W.σ₁.toAlgebra) (alg₂ := W.σ₂.toAlgebra))
      (TipRead.frameRead_deck (AtOrder.room a F levels e₀ he₀ v₂) hc₂ hη ht y))

/-- The monodromy of a loop of the desk at `u`, for the second vertex. -/
def PairDesk.tipMonodromy₂ {u : W.R₀ →+* ℂ} {s₀ : (a.line v₂.1).cage.W.Mark}
    (hs₀ : u.comp (W.tipBase₂ hc₂) = ((a.line v₂.1).cage.W.loc s₀).toRingHom)
    (γ : EtPath (EtalePathAction.seat u) (EtalePathAction.seat u)) :
    GL (F v₂.1).I (ZMod (2 ^ levels v₂.1)) :=
  ArithmeticSystem.toDigitRing (levels v₂.1) ((F v₂.1).integral.trZ s₀ s₀
    (SeedEstimates.RootedSweep.deskRoute (W.tipBase₂ hc₂) hs₀ hs₀ γ))

/-- **The frame comparison of the second vertex of a desk**, ordinary there. A change at the
first vertex does not move it (`tipComparison₂_deck`). -/
def PairDesk.tipComparison₂ {u : W.R₀ →+* ℂ} {s₀ : (a.line v₂.1).cage.W.Mark}
    (hs₀ : u.comp (W.tipBase₂ hc₂) = ((a.line v₂.1).cage.W.loc s₀).toRingHom) :
    SeedEstimates.RootedSweep.FrameComparison u (fun g => W.deck 1 g)
      (W.tipMonodromy₂ hc₂ hs₀) :=
  SeedEstimates.RootedSweep.FrameComparison.ofFrame (HallFrames.chosen (F v₂.1).frames)
    (levels v₂.1) (W.tipBase₂ hc₂) (W.tipRead₂ hc₂) (W.tipRead₂_algebraMap hc₂) hs₀
    (fun g => W.deck 1 g) (fun g y => W.deck_tipRead₂ hc₂ 1 g y)

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- The deck law of the second comparison for both changes: only the second one acts. -/
theorem PairDesk.tipComparison₂_deck {u : W.R₀ →+* ℂ} {s₀ : (a.line v₂.1).cage.W.Mark}
    (hs₀ : u.comp (W.tipBase₂ hc₂) = ((a.line v₂.1).cage.W.loc s₀).toRingHom)
    (g₁ : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1))) (g₂ : GL (F v₂.1).I (ZMod (2 ^ levels v₂.1)))
    (x : Sol (EtalePathAction.seat u).rv W.Alg) :
    (W.tipComparison₂ hc₂ hs₀).cmp (x.comp (W.deck g₁ g₂)) =
      (W.tipComparison₂ hc₂ hs₀).cmp x * g₂⁻¹ :=
  SeedEstimates.RootedSweep.deskCmp_comp (HallFrames.chosen (F v₂.1).frames) (levels v₂.1)
    (W.tipBase₂ hc₂) (W.tipRead₂ hc₂) (W.tipRead₂_algebraMap hc₂) hs₀
    (W.deck_tipRead₂ hc₂ g₁ g₂) (EtalePathAction.read u x)

end Second

/-! #### Frame comparisons against a fixed room point, also at a cusp -/

section Cusp

omit [Fintype S] [∀ i, Fintype (J i)] [DecidableEq S] [∀ i, DecidableEq (J i)] in
/-- The base of a seed room is connected: it is a domain. -/
theorem room_connectedSpace (v : Σ t, J t) :
    ConnectedSpace (PrimeSpectrum (AtOrder.room a F levels e₀ he₀ v).D) := by
  have := (a.line v.1).M.D.isDomain
  have : IsDomain (AtOrder.room a F levels e₀ he₀ v).D := SheetAlgebras.isDomain _
  have : IrreducibleSpace (PrimeSpectrum (AtOrder.room a F levels e₀ he₀ v).D) :=
    PrimeSpectrum.irreducibleSpace
  exact IrreducibleSpace.connectedSpace _

attribute [local instance] room_connectedSpace

/-- The image of a complex point under `Sp.map f`. -/
theorem map_pt_comp {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (u : T →+* ℂ) :
    (Sp.map f).pt (Sp.pt u) = Sp.pt (u.comp f) := by
  ext
  exact (Sp.map_comp u f).symm

variable (v : Σ t, J t) {b : (AtOrder.room a F levels e₀ he₀ v).D →+* ℂ}

/-- **The frame index at a vertex**, also at a cusp: of a point `s` of its room against a fixed
point `e` over the same base point, the change `c` with `s.comp (roomDeck v c) = e`. -/
def cuspIndex (e s : Sol b (AtOrder.room a F levels e₀ he₀ v).E) :
    GL (F v.1).I (ZMod (2 ^ levels v.1)) :=
  CuspRead.deckIndex (r := AtOrder.room a F levels e₀ he₀ v)
    ((a.line v.1).seedRoom_full (he₀ v.1) v.2) (a.roomDeck F levels e₀ he₀ v)
    (roomDeck_spec (a := a) (F := F) (levels := levels) (e₀ := e₀) (he₀ := he₀) v) e s

omit [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] in
theorem cuspIndex_spec (e s : Sol b (AtOrder.room a F levels e₀ he₀ v).E) :
    s.comp (a.roomDeck F levels e₀ he₀ v (cuspIndex v e s)) = e :=
  CuspRead.deckIndex_spec (r := AtOrder.room a F levels e₀ he₀ v)
    ((a.line v.1).seedRoom_full (he₀ v.1) v.2) (a.roomDeck F levels e₀ he₀ v)
    (roomDeck_spec (a := a) (F := F) (levels := levels) (e₀ := e₀) (he₀ := he₀) v) e s

omit [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] in
theorem cuspIndex_unique {e s : Sol b (AtOrder.room a F levels e₀ he₀ v).E}
    {c' : GL (F v.1).I (ZMod (2 ^ levels v.1))}
    (h : s.comp (a.roomDeck F levels e₀ he₀ v c') = e) : c' = cuspIndex v e s :=
  CuspRead.deckIndex_unique (r := AtOrder.room a F levels e₀ he₀ v)
    ((a.line v.1).seedRoom_full (he₀ v.1) v.2) (a.roomDeck F levels e₀ he₀ v)
    (roomDeck_spec (a := a) (F := F) (levels := levels) (e₀ := e₀) (he₀ := he₀) v) h

omit [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] in
theorem cuspIndex_comp (e s : Sol b (AtOrder.room a F levels e₀ he₀ v).E)
    (g : GL (F v.1).I (ZMod (2 ^ levels v.1))) :
    cuspIndex v e (s.comp (a.roomDeck F levels e₀ he₀ v g)) = cuspIndex v e s * g⁻¹ :=
  CuspRead.deckIndex_comp (r := AtOrder.room a F levels e₀ he₀ v)
    ((a.line v.1).seedRoom_full (he₀ v.1) v.2) (a.roomDeck F levels e₀ he₀ v)
    (roomDeck_spec (a := a) (F := F) (levels := levels) (e₀ := e₀) (he₀ := he₀) v) e s g

omit [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] in
theorem cuspIndex_sol (p : EtalePathAction.Line b b)
    (e s : Sol b (AtOrder.room a F levels e₀ he₀ v).E) :
    cuspIndex v e (EtalePathAction.sol p s) =
      cuspIndex v e (EtalePathAction.sol p e) * cuspIndex v e s :=
  CuspRead.deckIndex_sol (r := AtOrder.room a F levels e₀ he₀ v)
    ((a.line v.1).seedRoom_full (he₀ v.1) v.2) (a.roomDeck F levels e₀ he₀ v)
    (roomDeck_spec (a := a) (F := F) (levels := levels) (e₀ := e₀) (he₀ := he₀) v) p e s

/-- The second room in the desk algebra. -/
def PairDesk.inr₂ : (AtOrder.room a F levels e₀ he₀ v₂).E →+* W.Alg :=
  DeskPairs.inr W.R₀ (AtOrder.room a F levels e₀ he₀ v₁).D (AtOrder.room a F levels e₀ he₀ v₁).E
    (alg₁ := W.σ₁.toAlgebra) (alg₂ := W.σ₂.toAlgebra)

/-- The first room in the desk algebra. -/
def PairDesk.inl₁ : (AtOrder.room a F levels e₀ he₀ v₁).E →+* W.Alg :=
  DeskPairs.inl W.R₀ (AtOrder.room a F levels e₀ he₀ v₂).D (AtOrder.room a F levels e₀ he₀ v₂).E
    (alg₁ := W.σ₁.toAlgebra) (alg₂ := W.σ₂.toAlgebra)

omit [Fintype S] [∀ i, Fintype (J i)] in
theorem PairDesk.inr₂_algebraMap :
    W.inr₂.comp (algebraMap (AtOrder.room a F levels e₀ he₀ v₂).D
      (AtOrder.room a F levels e₀ he₀ v₂).E) = (algebraMap W.R₀ W.Alg).comp W.σ₂ :=
  RingHom.ext fun d =>
    DeskPairs.inr_algebraMap (alg₁ := W.σ₁.toAlgebra) (alg₂ := W.σ₂.toAlgebra) d

omit [Fintype S] [∀ i, Fintype (J i)] in
theorem PairDesk.inl₁_algebraMap :
    W.inl₁.comp (algebraMap (AtOrder.room a F levels e₀ he₀ v₁).D
      (AtOrder.room a F levels e₀ he₀ v₁).E) = (algebraMap W.R₀ W.Alg).comp W.σ₁ :=
  RingHom.ext fun d =>
    DeskPairs.inl_algebraMap (alg₁ := W.σ₁.toAlgebra) (alg₂ := W.σ₂.toAlgebra) d

omit [Fintype S] [∀ i, Fintype (J i)] in
theorem PairDesk.deck_inr₂ (g₁ : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1)))
    (g₂ : GL (F v₂.1).I (ZMod (2 ^ levels v₂.1))) (y : (AtOrder.room a F levels e₀ he₀ v₂).E) :
    W.deck g₁ g₂ (W.inr₂ y) = W.inr₂ (a.roomDeck F levels e₀ he₀ v₂ g₂ y) :=
  DeskPairs.pairDeck_inr (R₀ := W.R₀) (alg₁ := W.σ₁.toAlgebra) (alg₂ := W.σ₂.toAlgebra)
    (a.roomDeck F levels e₀ he₀ v₁ g₁) (a.roomDeck F levels e₀ he₀ v₂ g₂) y

omit [Fintype S] [∀ i, Fintype (J i)] in
theorem PairDesk.deck_inl₁ (g₁ : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1)))
    (g₂ : GL (F v₂.1).I (ZMod (2 ^ levels v₂.1))) (y : (AtOrder.room a F levels e₀ he₀ v₁).E) :
    W.deck g₁ g₂ (W.inl₁ y) = W.inl₁ (a.roomDeck F levels e₀ he₀ v₁ g₁ y) :=
  DeskPairs.pairDeck_inl (R₀ := W.R₀) (alg₁ := W.σ₁.toAlgebra) (alg₂ := W.σ₂.toAlgebra)
    (a.roomDeck F levels e₀ he₀ v₁ g₁) (a.roomDeck F levels e₀ he₀ v₂ g₂) y

/-- The point of the second room below a complex desk point. -/
def PairDesk.cuspPoint₂ {u : W.R₀ →+* ℂ} (x : Sol u W.Alg) :
    Sol (u.comp W.σ₂) (AtOrder.room a F levels e₀ he₀ v₂).E :=
  ⟨x.toRingHom.comp W.inr₂, fun d =>
    (congrArg x (RingHom.congr_fun W.inr₂_algebraMap d)).trans (x.commutes _)⟩

/-- The point of the first room below a complex desk point. -/
def PairDesk.cuspPoint {u : W.R₀ →+* ℂ} (x : Sol u W.Alg) :
    Sol (u.comp W.σ₁) (AtOrder.room a F levels e₀ he₀ v₁).E :=
  ⟨x.toRingHom.comp W.inl₁, fun d =>
    (congrArg x (RingHom.congr_fun W.inl₁_algebraMap d)).trans (x.commutes _)⟩

omit [Fintype S] [∀ i, Fintype (J i)] in
theorem PairDesk.cuspPoint₂_comp {u : W.R₀ →+* ℂ} (g₁ : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1)))
    (g₂ : GL (F v₂.1).I (ZMod (2 ^ levels v₂.1))) (x : Sol u W.Alg) :
    W.cuspPoint₂ (x.comp (W.deck g₁ g₂)) =
      (W.cuspPoint₂ x).comp (a.roomDeck F levels e₀ he₀ v₂ g₂) :=
  Sol.ext fun y => congrArg x (W.deck_inr₂ g₁ g₂ y)

omit [Fintype S] [∀ i, Fintype (J i)] in
theorem PairDesk.cuspPoint_comp {u : W.R₀ →+* ℂ} (g₁ : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1)))
    (g₂ : GL (F v₂.1).I (ZMod (2 ^ levels v₂.1))) (x : Sol u W.Alg) :
    W.cuspPoint (x.comp (W.deck g₁ g₂)) =
      (W.cuspPoint x).comp (a.roomDeck F levels e₀ he₀ v₁ g₁) :=
  Sol.ext fun y => congrArg x (W.deck_inl₁ g₁ g₂ y)

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- **The étale path ↔ room path step at the second vertex.** -/
theorem PairDesk.cuspPoint₂_sol {u u' : W.R₀ →+* ℂ} (γ : EtalePathAction.Line u u')
    (x : Sol u W.Alg) :
    W.cuspPoint₂ (EtalePathAction.sol γ x) =
      EtalePathAction.sol (OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath
        (Sp.map W.σ₂) (map_pt_comp W.σ₂ u) (map_pt_comp W.σ₂ u') γ) (W.cuspPoint₂ x) :=
  Sol.ext fun y => (RingHom.congr_fun (EtalePathAction.natural W.σ₂ (map_pt_comp W.σ₂ u)
    (map_pt_comp W.σ₂ u') W.inr₂ W.inr₂_algebraMap γ (W.cuspPoint₂ x) x rfl) y).symm

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- **The étale path ↔ room path step at the first vertex.** -/
theorem PairDesk.cuspPoint_sol {u u' : W.R₀ →+* ℂ} (γ : EtalePathAction.Line u u')
    (x : Sol u W.Alg) :
    W.cuspPoint (EtalePathAction.sol γ x) =
      EtalePathAction.sol (OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath
        (Sp.map W.σ₁) (map_pt_comp W.σ₁ u) (map_pt_comp W.σ₁ u') γ) (W.cuspPoint x) :=
  Sol.ext fun y => (RingHom.congr_fun (EtalePathAction.natural W.σ₁ (map_pt_comp W.σ₁ u)
    (map_pt_comp W.σ₁ u') W.inl₁ W.inl₁_algebraMap γ (W.cuspPoint x) x rfl) y).symm

/-- The monodromy at the second vertex against a fixed point `e` of its room: the index of the
transport of `e` along the image of the desk loop in the room base (`ρ₂` of
section-manager-codex's square: `(sol (send σ₂ γ) e).comp (roomDeck ρ₂) = e`). -/
def PairDesk.cuspMonodromy₂ {u : W.R₀ →+* ℂ}
    (e : Sol (u.comp W.σ₂) (AtOrder.room a F levels e₀ he₀ v₂).E)
    (γ : EtPath (EtalePathAction.seat u) (EtalePathAction.seat u)) :
    GL (F v₂.1).I (ZMod (2 ^ levels v₂.1)) :=
  cuspIndex v₂ e (EtalePathAction.sol (OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath
    (Sp.map W.σ₂) (map_pt_comp W.σ₂ u) (map_pt_comp W.σ₂ u) γ) e)

/-- The monodromy at the first vertex against a fixed point `e` of its room. -/
def PairDesk.cuspMonodromy {u : W.R₀ →+* ℂ}
    (e : Sol (u.comp W.σ₁) (AtOrder.room a F levels e₀ he₀ v₁).E)
    (γ : EtPath (EtalePathAction.seat u) (EtalePathAction.seat u)) :
    GL (F v₁.1).I (ZMod (2 ^ levels v₁.1)) :=
  cuspIndex v₁ e (EtalePathAction.sol (OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath
    (Sp.map W.σ₁) (map_pt_comp W.σ₁ u) (map_pt_comp W.σ₁ u) γ) e)

/-- **The frame comparison of the second vertex against a fixed room point**, at any vertex, a
cusp included (where the frame torsor does not read into the room): `cmp x` is the index of the
room point of `x` against `e`. A change at the first vertex does not move it
(`cuspComparison₂_deck`). -/
def PairDesk.cuspComparison₂ {u : W.R₀ →+* ℂ}
    (e : Sol (u.comp W.σ₂) (AtOrder.room a F levels e₀ he₀ v₂).E) :
    SeedEstimates.RootedSweep.FrameComparison u (fun g => W.deck 1 g) (W.cuspMonodromy₂ e) where
  cmp x := cuspIndex v₂ e (W.cuspPoint₂ (EtalePathAction.read u x))
  equivariant g x := by
    change cuspIndex v₂ e (W.cuspPoint₂ ((EtalePathAction.read u x).comp (W.deck 1 g))) = _
    rw [W.cuspPoint₂_comp]
    exact cuspIndex_comp v₂ e _ g
  transport γ x := by
    change cuspIndex v₂ e (W.cuspPoint₂ (EtalePathAction.sol γ (EtalePathAction.read u x))) = _
    rw [W.cuspPoint₂_sol]
    exact cuspIndex_sol v₂ _ e _

/-- **The frame comparison of the first vertex against a fixed room point**, a cusp included. -/
def PairDesk.cuspComparison {u : W.R₀ →+* ℂ}
    (e : Sol (u.comp W.σ₁) (AtOrder.room a F levels e₀ he₀ v₁).E) :
    SeedEstimates.RootedSweep.FrameComparison u (fun g => W.deck g 1) (W.cuspMonodromy e) where
  cmp x := cuspIndex v₁ e (W.cuspPoint (EtalePathAction.read u x))
  equivariant g x := by
    change cuspIndex v₁ e (W.cuspPoint ((EtalePathAction.read u x).comp (W.deck g 1))) = _
    rw [W.cuspPoint_comp]
    exact cuspIndex_comp v₁ e _ g
  transport γ x := by
    change cuspIndex v₁ e (W.cuspPoint (EtalePathAction.sol γ (EtalePathAction.read u x))) = _
    rw [W.cuspPoint_sol]
    exact cuspIndex_sol v₁ _ e _

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- The deck law of the second cusp comparison for both changes: only the second one acts. -/
theorem PairDesk.cuspComparison₂_deck {u : W.R₀ →+* ℂ}
    (e : Sol (u.comp W.σ₂) (AtOrder.room a F levels e₀ he₀ v₂).E)
    (g₁ : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1))) (g₂ : GL (F v₂.1).I (ZMod (2 ^ levels v₂.1)))
    (x : Sol (EtalePathAction.seat u).rv W.Alg) :
    (W.cuspComparison₂ e).cmp (x.comp (W.deck g₁ g₂)) = (W.cuspComparison₂ e).cmp x * g₂⁻¹ := by
  change cuspIndex v₂ e (W.cuspPoint₂ ((EtalePathAction.read u x).comp (W.deck g₁ g₂))) = _
  rw [W.cuspPoint₂_comp]
  exact cuspIndex_comp v₂ e _ g₂

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- The deck law of the first cusp comparison for both changes: only the first one acts. -/
theorem PairDesk.cuspComparison_deck {u : W.R₀ →+* ℂ}
    (e : Sol (u.comp W.σ₁) (AtOrder.room a F levels e₀ he₀ v₁).E)
    (g₁ : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1))) (g₂ : GL (F v₂.1).I (ZMod (2 ^ levels v₂.1)))
    (x : Sol (EtalePathAction.seat u).rv W.Alg) :
    (W.cuspComparison e).cmp (x.comp (W.deck g₁ g₂)) = (W.cuspComparison e).cmp x * g₁⁻¹ := by
  change cuspIndex v₁ e (W.cuspPoint ((EtalePathAction.read u x).comp (W.deck g₁ g₂))) = _
  rw [W.cuspPoint_comp]
  exact cuspIndex_comp v₁ e _ g₁

end Cusp

namespace SpreadIncidence

variable [Nontrivial (C.P.Cover B.ring)]

variable (a F levels e₀ he₀) in
/-- **The auxiliary vector at an ordinary vertex**, read on the actual desk of the vertex with
itself: the column `cmp⁻¹ *ᵥ w` of a vector `w` that the monodromy of every desk loop fixes
(for the shifted invariant vectors of `SystemNotes`, this is `deskColumn_sol`). A change of frame
`g` at the vertex acts by `g *ᵥ`. -/
def ofTipColumn (v : Σ t, J t) (hc : (a.line v.1).M.centre v.2 ∉ (a.line v.1).M.line.holes)
    {u : (a.actualDesk F levels e₀ he₀ v v).R₀ →+* ℂ} {s₀ : (a.line v.1).cage.W.Mark}
    (hs₀ : u.comp ((a.actualDesk F levels e₀ he₀ v v).tipBase hc) =
      ((a.line v.1).cage.W.loc s₀).toRingHom)
    (w : (F v.1).I → ZMod (2 ^ levels v.1))
    (hw : ∀ γ, ((a.actualDesk F levels e₀ he₀ v v).tipMonodromy hc hs₀ γ).val *ᵥ w = w) :
    SpreadIncidence (AtSpread.jointSpread a F levels e₀ he₀) :=
  ofActualPair v v .auxiliaryVector (EtalePathAction.seat u)
    (fun x => (((a.actualDesk F levels e₀ he₀ v v).tipComparison hc hs₀).cmp x)⁻¹.val *ᵥ w)
    (SeedEstimates.RootedSweep.FrameComparison.column_invariant _ hw)
    (fun γ₁ _ c => γ₁.val *ᵥ c)

/-- **The auxiliary vector is equivariant**: a change of frame `g` at the vertex moves the
column by `g`. -/
theorem ofTipColumn_equivariant (v : Σ t, J t)
    (hc : (a.line v.1).M.centre v.2 ∉ (a.line v.1).M.line.holes)
    {u : (a.actualDesk F levels e₀ he₀ v v).R₀ →+* ℂ} {s₀ : (a.line v.1).cage.W.Mark}
    (hs₀ : u.comp ((a.actualDesk F levels e₀ he₀ v v).tipBase hc) =
      ((a.line v.1).cage.W.loc s₀).toRingHom)
    (w : (F v.1).I → ZMod (2 ^ levels v.1))
    (hw : ∀ γ, ((a.actualDesk F levels e₀ he₀ v v).tipMonodromy hc hs₀ γ).val *ᵥ w = w) :
    (ofTipColumn a F levels e₀ he₀ v hc hs₀ w hw).Equivariant
      (AtSpread.decks a F levels e₀ he₀) :=
  ofActualPair_equivariant v v .auxiliaryVector _ _ _ _ fun γ₁ γ₂ x => by
    change (((a.actualDesk F levels e₀ he₀ v v).tipComparison hc hs₀).cmp
        (x.comp ((a.actualDesk F levels e₀ he₀ v v).deck γ₁ γ₂)))⁻¹.val *ᵥ w =
      γ₁.val *ᵥ ((((a.actualDesk F levels e₀ he₀ v v).tipComparison hc hs₀).cmp x)⁻¹.val *ᵥ w)
    rw [PairDesk.tipComparison_deck, _root_.mul_inv_rev, inv_inv, Units.val_mul,
      Matrix.mulVec_mulVec]

variable (a F levels e₀ he₀) in
/-- **The tangential identification at the rooted cusp** (kind `cuspRoot`, trmark 196–216), at a
vertex `v` whose centre is a hole. There the frame torsor reads only into the punctured room `M`.
The ticket gives its point of the root room `E` over the centre instead: the cusp determination,
on the one coherent root of order `e₀` at all levels. Its coordinate is the loop orbit of that
point on the actual desk of `v` with itself. A change of frame moves it by `PairDesk.deck`. -/
def ofCuspRoot (v : Σ t, J t) (base : (EtSite (Sp (a.actualDesk F levels e₀ he₀ v v).R₀)).pt) :
    SpreadIncidence (AtSpread.jointSpread a F levels e₀ he₀) :=
  ofActualPairOrbit a F levels e₀ he₀ v v .cuspRoot base

/-- **The cusp determination is equivariant.** -/
theorem ofCuspRoot_equivariant (v : Σ t, J t)
    (base : (EtSite (Sp (a.actualDesk F levels e₀ he₀ v v).R₀)).pt) :
    (ofCuspRoot a F levels e₀ he₀ v base).Equivariant (AtSpread.decks a F levels e₀ he₀) :=
  ofActualPairOrbit_equivariant v v .cuspRoot base

end SpreadIncidence

end SeedLines

end SectionConjecture.LogBound.TraceCharts
