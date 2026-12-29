import SectionConjecture.LogBound.TraceCharts.SpreadJoint
import SectionConjecture.LogBound.TraceCharts.ActualDesks

/-!
# Incidences on two vertex frames, read through the spread

Item (c) of the H instruction (#2120), for the incidences between two vertex frames read over a
desk (`SeedLines.ReadIncidence.ofPair`, #4989). If the desk maps into the base `W` of the frames
over the spread, compatibly with the central maps of both rooms and with its coefficients on the
joint algebra, then the product of the two frame torsors over the desk maps into `T`, and the
incidence is read through the spread (`SeedLines.SpreadIncidence.ofPairDesk`).

The actual desk of two vertices (`SeedLines.actualDesk`) is a localization of a subring of the
spread at the shades of the two vertices at their centres. These divide the vertex conditions,
so it maps into the base of the continuation (`SeedLines.AtSpread.deskToW`). Hence every
incidence on two vertex frames over the actual desk is read through the actual spread by
construction (`SeedLines.SpreadIncidence.ofActualPair`).
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry Polynomial
open scoped TensorProduct

/-! ### Composing the product of two pullbacks with a ring map -/

namespace DeskPairs

variable {R₀ T T' : Type} [CommRing R₀] [CommRing T] [CommRing T']
variable (κ : R₀ →+* T) (f : T →+* T')

/-- A ring map after one pullback is the pullback of the composites. -/
theorem comp_pullMap {D E : Type} [CommRing D] [CommRing E] [Algebra D E] [Algebra D R₀]
    (ρ : E →+* T) (h : κ.comp (algebraMap D R₀) = ρ.comp (algebraMap D E)) :
    f.comp (pullMap κ ρ h) = pullMap (f.comp κ) (f.comp ρ)
      (by rw [RingHom.comp_assoc, h, ← RingHom.comp_assoc]) := by
  refine RingHom.ext fun p => ?_
  induction p with
  | tmul r x => simp [pullMap_tmul]
  | add x y hx hy => simp only [RingHom.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]

variable {D₁ E₁ D₂ E₂ : Type} [CommRing D₁] [CommRing E₁] [CommRing D₂] [CommRing E₂]
  [Algebra D₁ E₁] [Algebra D₂ E₂] [alg₁ : Algebra D₁ R₀] [alg₂ : Algebra D₂ R₀]

/-- A ring map after the product of two pullbacks is the product of the composites. -/
theorem comp_pairMap (ρ₁ : E₁ →+* T) (ρ₂ : E₂ →+* T)
    (h₁ : κ.comp (algebraMap D₁ R₀) = ρ₁.comp (algebraMap D₁ E₁))
    (h₂ : κ.comp (algebraMap D₂ R₀) = ρ₂.comp (algebraMap D₂ E₂)) :
    f.comp (pairMap κ ρ₁ ρ₂ h₁ h₂) = pairMap (f.comp κ) (f.comp ρ₁) (f.comp ρ₂)
      (by rw [RingHom.comp_assoc, h₁, ← RingHom.comp_assoc])
      (by rw [RingHom.comp_assoc, h₂, ← RingHom.comp_assoc]) := by
  refine RingHom.ext fun p => ?_
  induction p using TensorProduct.inductionOn with
  | tmul x y =>
    rw [RingHom.comp_apply, pairMap_tmul, pairMap_tmul, map_mul, ← RingHom.comp_apply f,
      comp_pullMap, ← RingHom.comp_apply f (pullMap κ ρ₂ h₂), comp_pullMap]
  | add x y hx hy => simp only [RingHom.comp_apply, map_add] at hx hy ⊢; rw [hx, hy]

/-- The product of two pullbacks depends only on the maps. -/
theorem pairMap_congr {κ' : R₀ →+* T} {ρ₁ ρ₁' : E₁ →+* T} {ρ₂ ρ₂' : E₂ →+* T} (hκ : κ = κ')
    (e₁ : ρ₁ = ρ₁') (e₂ : ρ₂ = ρ₂')
    (h₁ : κ.comp (algebraMap D₁ R₀) = ρ₁.comp (algebraMap D₁ E₁))
    (h₂ : κ.comp (algebraMap D₂ R₀) = ρ₂.comp (algebraMap D₂ E₂)) :
    pairMap κ ρ₁ ρ₂ h₁ h₂ =
      pairMap κ' ρ₁' ρ₂' (by subst hκ e₁; exact h₁) (by subst hκ e₂; exact h₂) := by
  subst hκ e₁ e₂
  rfl

/-- The product of two pullbacks is `κ` on the desk. -/
theorem pairMap_algebraMap (ρ₁ : E₁ →+* T) (ρ₂ : E₂ →+* T)
    (h₁ : κ.comp (algebraMap D₁ R₀) = ρ₁.comp (algebraMap D₁ E₁))
    (h₂ : κ.comp (algebraMap D₂ R₀) = ρ₂.comp (algebraMap D₂ E₂)) (r : R₀) :
    pairMap κ ρ₁ ρ₂ h₁ h₂ (algebraMap R₀ (Pair R₀ D₁ E₁ D₂ E₂) r) = κ r := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, pairMap_tmul, map_one, mul_one, pullMap_tmul,
    map_one, mul_one]

end DeskPairs

namespace PiBase

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W N : Type} [CommRing W] [CommRing N]
  (ω : W →+* N) {X Y : ι → Type} [∀ i, CommRing (X i)] [∀ i, CommRing (Y i)]
  [∀ i, Algebra W (X i)] [∀ i, Algebra N (Y i)]
  (g : ∀ i, X i →+* Y i) (hg : ∀ i w, g i (algebraMap W (X i) w) = algebraMap N (Y i) (ω w))

/-- On the base, the map is the change of base. -/
theorem map_algebraMap (w : W) :
    map ω g hg (algebraMap W (⨂[W] i, X i) w) = algebraMap N (⨂[N] i, Y i) (ω w) := by
  simp only [map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  rfl

end PiBase

/-! ### Incidences on two vertex frames through the spread -/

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

namespace SpreadIncidence

variable (Js : a.JointSpread F levels e₀ he₀) {v₁ v₂ : Σ t, J t}
  (Wd : a.PairDesk F levels e₀ he₀ v₁ v₂) (τ : Wd.R₀ →+* Js.W)

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- The desk section of a room, followed into `T`, is the room on its base. -/
theorem frame_section {v : Σ t, J t} (σv : (AtOrder.room a F levels e₀ he₀ v).D →+* Wd.R₀)
    (hσ : τ.comp σv = Js.centre v) :
    ((algebraMap Js.W Js.T).comp τ).comp σv =
      (Js.frame v).comp (algebraMap _ (AtOrder.room a F levels e₀ he₀ v).E) := by
  refine RingHom.ext fun d => ?_
  simp only [RingHom.comp_apply]
  rw [Js.frame_base, ← hσ, RingHom.comp_apply]

/-- **An incidence on two vertex frames over a desk, read through the spread.** The desk maps
into the base `W`, compatibly with both central sections and with its coefficients. -/
def ofPairDesk (hκ : Wd.κ = Js.φ.comp ((algebraMap Js.W Js.T).comp τ))
    (hσ₁ : τ.comp Wd.σ₁ = Js.centre v₁) (hσ₂ : τ.comp Wd.σ₂ = Js.centre v₂)
    (kind : DiagramKind) {Value : Type} [Finite Value] (base : (EtSite (Sp Wd.R₀)).pt)
    (coord : Sol base.rv Wd.Alg → Value)
    (invariant : ∀ (g : EtPath base base) p, coord (g.trSol p) = coord p)
    (act : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1)) → GL (F v₂.1).I (ZMod (2 ^ levels v₂.1)) →
      Value → Value) : SpreadIncidence Js where
  inc := ReadIncidence.ofPair Wd kind base coord invariant act
  τ := τ
  θ := DeskPairs.pairMap (R₀ := Wd.R₀) (D₁ := (AtOrder.room a F levels e₀ he₀ v₁).D)
    (E₁ := (AtOrder.room a F levels e₀ he₀ v₁).E) (D₂ := (AtOrder.room a F levels e₀ he₀ v₂).D)
    (E₂ := (AtOrder.room a F levels e₀ he₀ v₂).E) (T := Js.T)
    (alg₁ := Wd.σ₁.toAlgebra) (alg₂ := Wd.σ₂.toAlgebra) ((algebraMap Js.W Js.T).comp τ)
    (Js.frame v₁) (Js.frame v₂) (frame_section Js Wd τ Wd.σ₁ hσ₁)
    (frame_section Js Wd τ Wd.σ₂ hσ₂)
  θ_base r := DeskPairs.pairMap_algebraMap (alg₁ := Wd.σ₁.toAlgebra) (alg₂ := Wd.σ₂.toAlgebra)
    _ _ _ _ _ r
  ψ_eq := by
    -- stated with the instances of the desk; the rewrite does not see through `inc.P`
    have h := DeskPairs.comp_pairMap (R₀ := Wd.R₀) (D₁ := (AtOrder.room a F levels e₀ he₀ v₁).D)
      (E₁ := (AtOrder.room a F levels e₀ he₀ v₁).E) (D₂ := (AtOrder.room a F levels e₀ he₀ v₂).D)
      (E₂ := (AtOrder.room a F levels e₀ he₀ v₂).E) (alg₁ := Wd.σ₁.toAlgebra)
      (alg₂ := Wd.σ₂.toAlgebra) (T := Js.T) (T' := AtOrder.joint a F levels e₀ he₀)
      ((algebraMap Js.W Js.T).comp τ) Js.φ (Js.frame v₁)
      (Js.frame v₂) (frame_section Js Wd τ Wd.σ₁ hσ₁) (frame_section Js Wd τ Wd.σ₂ hσ₂)
    have h' := DeskPairs.pairMap_congr (R₀ := Wd.R₀)
      (D₁ := (AtOrder.room a F levels e₀ he₀ v₁).D) (E₁ := (AtOrder.room a F levels e₀ he₀ v₁).E)
      (D₂ := (AtOrder.room a F levels e₀ he₀ v₂).D) (E₂ := (AtOrder.room a F levels e₀ he₀ v₂).E)
      (alg₁ := Wd.σ₁.toAlgebra) (alg₂ := Wd.σ₂.toAlgebra) (T := AtOrder.joint a F levels e₀ he₀)
      Wd.κ hκ (Js.frame_joint v₁).symm
      (Js.frame_joint v₂).symm Wd.section₁ Wd.section₂
    exact h'.trans h.symm

end SpreadIncidence

/-! ### The actual desk in the spread -/

namespace AtSpread

variable (a F levels e₀ he₀)

omit [IsAlgClosed k] [DecidableEq S] [∀ i, DecidableEq (J i)] in
/-- The shades of two vertices at their centres are units on the base of the continuation. -/
theorem isUnit_deskShade_W (v₁ v₂ : Σ t, J t) :
    IsUnit (((algebraMap B.ring (W a)).comp (a.deskBase v₁.1 v₂.1).subtype)
      (a.deskShade v₁ v₂)) := by
  have hl₁ : ((algebraMap B.ring (W a)).comp (a.deskBase v₁.1 v₂.1).subtype).comp
      (a.deskInl v₁.1 v₂.1) = lineBase a v₁.1 := rfl
  have hl₂ : ((algebraMap B.ring (W a)).comp (a.deskBase v₁.1 v₂.1).subtype).comp
      (a.deskInr v₁.1 v₂.1) = lineBase a v₂.1 := rfl
  rw [deskShade, deskShade₁, deskShade₂, map_mul, SheetAlgebras.eval₂RingHom_zero_comp,
    SheetAlgebras.eval₂RingHom_zero_comp, hl₁, hl₂]
  exact ((SheetAlgebras.isUnit_shade_iff 1).mpr (clearW a v₁)).mul
    ((SheetAlgebras.isUnit_shade_iff 1).mpr (clearW a v₂))

/-- **The actual desk of two vertices maps into the base of the continuation.** -/
def deskToW (v₁ v₂ : Σ t, J t) : a.Desk v₁ v₂ →+* W a :=
  IsLocalization.Away.lift (a.deskShade v₁ v₂) (isUnit_deskShade_W a v₁ v₂)

omit [IsAlgClosed k] [DecidableEq S] [∀ i, DecidableEq (J i)] in
theorem deskToW_algebraMap (v₁ v₂ : Σ t, J t) (x : a.deskBase v₁.1 v₂.1) :
    deskToW a v₁ v₂ (algebraMap _ _ x) = algebraMap B.ring (W a) x :=
  IsLocalization.Away.lift_eq _ _ x

omit [DecidableEq S] [∀ i, DecidableEq (J i)] in
/-- The desk and the base of the continuation have the same coefficients on the cover. -/
theorem toCover_deskToW (v₁ v₂ : Σ t, J t) :
    (toCover a F levels).comp (deskToW a v₁ v₂) = a.deskMap F levels v₁ v₂ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (a.deskShade v₁ v₂))
    (RingHom.ext fun x => ?_)
  simp only [RingHom.comp_apply]
  rw [deskToW_algebraMap, deskMap_algebraMap, toCover, IsLocalization.Away.lift_eq]
  rfl

/-- The map of the frames into the joint algebra is the map of the bases on `W`. -/
theorem toJoint_algebraMap (w : W a) :
    toJoint a F levels e₀ he₀ (algebraMap (W a) (T a F levels e₀ he₀) w) =
      algebraMap (C.P.Cover B.ring) (AtOrder.joint a F levels e₀ he₀) (toCover a F levels w) :=
  PiBase.map_algebraMap _ _ _ w

variable [Nontrivial (C.P.Cover B.ring)]

/-- The central sections of the actual desk, followed into the base of the continuation, are
the central maps there. -/
theorem deskToW_σ₁ (v₁ v₂ : Σ t, J t) :
    (deskToW a v₁ v₂).comp (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₁ =
      (jointSpread a F levels e₀ he₀).centre v₁ :=
  SheetAlgebras.comp_central (AtOrder.room a F levels e₀ he₀ v₁) (a.desk_clear₁ v₁ v₂)
    (clearW a v₁) (deskToW a v₁ v₂) (RingHom.ext fun _ => deskToW_algebraMap a v₁ v₂ _)

theorem deskToW_σ₂ (v₁ v₂ : Σ t, J t) :
    (deskToW a v₁ v₂).comp (a.actualDesk F levels e₀ he₀ v₁ v₂).σ₂ =
      (jointSpread a F levels e₀ he₀).centre v₂ :=
  SheetAlgebras.comp_central (AtOrder.room a F levels e₀ he₀ v₂) (a.desk_clear₂ v₁ v₂)
    (clearW a v₂) (deskToW a v₁ v₂) (RingHom.ext fun _ => deskToW_algebraMap a v₁ v₂ _)

/-- The coefficients of the actual desk on the joint algebra go through the spread. -/
theorem actualDesk_κ (v₁ v₂ : Σ t, J t) :
    (a.actualDesk F levels e₀ he₀ v₁ v₂).κ =
      (jointSpread a F levels e₀ he₀).φ.comp
        ((algebraMap (W a) (T a F levels e₀ he₀)).comp (deskToW a v₁ v₂)) := by
  refine RingHom.ext fun x => ?_
  change algebraMap (C.P.Cover B.ring) (AtOrder.joint a F levels e₀ he₀)
    (a.deskMap F levels v₁ v₂ x) = toJoint a F levels e₀ he₀ (algebraMap _ _ (deskToW a v₁ v₂ x))
  rw [toJoint_algebraMap, ← toCover_deskToW a F levels v₁ v₂]
  rfl

end AtSpread

namespace SpreadIncidence

variable [Nontrivial (C.P.Cover B.ring)]

/-- **An incidence on two vertex frames over the actual desk**, read through the actual spread
by construction. The arguments are those of `ReadIncidence.ofPair` for `actualDesk`. -/
def ofActualPair (v₁ v₂ : Σ t, J t) (kind : DiagramKind) {Value : Type} [Finite Value]
    (base : (EtSite (Sp (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀)).pt)
    (coord : Sol base.rv (a.actualDesk F levels e₀ he₀ v₁ v₂).Alg → Value)
    (invariant : ∀ (g : EtPath base base) p, coord (g.trSol p) = coord p)
    (act : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1)) → GL (F v₂.1).I (ZMod (2 ^ levels v₂.1)) →
      Value → Value) : SpreadIncidence (AtSpread.jointSpread a F levels e₀ he₀) :=
  ofPairDesk (AtSpread.jointSpread a F levels e₀ he₀) (a.actualDesk F levels e₀ he₀ v₁ v₂)
    (AtSpread.deskToW a v₁ v₂) (AtSpread.actualDesk_κ a F levels e₀ he₀ v₁ v₂)
    (AtSpread.deskToW_σ₁ a F levels e₀ he₀ v₁ v₂) (AtSpread.deskToW_σ₂ a F levels e₀ he₀ v₁ v₂)
    kind base coord invariant act

end SpreadIncidence

end SeedLines

end SectionConjecture.LogBound.TraceCharts
