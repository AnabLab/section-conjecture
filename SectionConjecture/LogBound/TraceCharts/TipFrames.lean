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
