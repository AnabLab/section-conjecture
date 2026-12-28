import SectionConjecture.LogBound.TraceCharts.RoomIncidences

/-!
# Two vertex frames over a common desk

#3672 comments 8157434443 and oai-miner's chit note of 28 Dec ("U′ is the original spread").
An incidence between two vertex frames, such as a central identification, a copy or a feed,
is read on the product of the two frame torsors over a common connected desk. Each room is
pulled back to the desk along its section `σ`. The product of the two pullbacks is finite
étale over the desk. Its map into the joint algebra sends desk coefficients through `κ` and
room functions through the rooms. It is readable when `κ` is (`DeskPairs.pairMap_mem`). This
gives an incidence of the finite diagram on the two vertices with its readability
(`SeedLines.ReadIncidence.ofPair`).

The producer obligation that stays is the descent: a desk with readable coefficients through
which the sections of both rooms factor.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry
open scoped TensorProduct

/-! ### The product of two pullbacks to a desk -/

namespace DeskPairs

variable {R₀ T : Type} [CommRing R₀] [CommRing T]

variable (κ : R₀ →+* T)

/-- The map of one pullback into `T`: desk coefficients by `κ`, room functions by `ρ`. -/
def pullMap {D E : Type} [CommRing D] [CommRing E] [Algebra D E] [Algebra D R₀]
    (ρ : E →+* T) (h : κ.comp (algebraMap D R₀) = ρ.comp (algebraMap D E)) :
    R₀ ⊗[D] E →+* T :=
  let _ : Algebra R₀ T := κ.toAlgebra
  let _ : Algebra D T := (κ.comp (algebraMap D R₀)).toAlgebra
  let _ : IsScalarTower D R₀ T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g : E →ₐ[D] T :=
    { ρ with commutes' := fun d => (RingHom.congr_fun h d).symm }
  (Algebra.TensorProduct.lift (Algebra.ofId R₀ T) g fun _ _ => Commute.all _ _).toRingHom

theorem pullMap_tmul {D E : Type} [CommRing D] [CommRing E] [Algebra D E] [Algebra D R₀]
    (ρ : E →+* T) (h : κ.comp (algebraMap D R₀) = ρ.comp (algebraMap D E)) (r : R₀) (x : E) :
    pullMap κ ρ h (r ⊗ₜ x) = κ r * ρ x :=
  let _ : Algebra R₀ T := κ.toAlgebra
  let _ : Algebra D T := (κ.comp (algebraMap D R₀)).toAlgebra
  let _ : IsScalarTower D R₀ T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  Algebra.TensorProduct.lift_tmul _ _ _ r x

/-- One pullback lands in a subring containing the coefficients and the room functions. -/
theorem pullMap_mem {D E : Type} [CommRing D] [CommRing E] [Algebra D E] [Algebra D R₀]
    {ρ : E →+* T} (h : κ.comp (algebraMap D R₀) = ρ.comp (algebraMap D E)) (Q : Subring T)
    (hκ : ∀ r, κ r ∈ Q) (hρ : ∀ x, ρ x ∈ Q) (p : R₀ ⊗[D] E) : pullMap κ ρ h p ∈ Q := by
  induction p with
  | tmul r x => rw [pullMap_tmul]; exact Q.mul_mem (hκ r) (hρ x)
  | add x y hx hy => rw [map_add]; exact Q.add_mem hx hy

variable {D₁ E₁ D₂ E₂ : Type} [CommRing D₁] [CommRing E₁] [CommRing D₂] [CommRing E₂]
  [Algebra D₁ E₁] [Algebra D₂ E₂] [alg₁ : Algebra D₁ R₀] [alg₂ : Algebra D₂ R₀]

variable (R₀ D₁ E₁ D₂ E₂) in
/-- The product over the desk of the pullbacks of two rooms along their sections. -/
abbrev Pair : Type := (R₀ ⊗[D₁] E₁) ⊗[R₀] (R₀ ⊗[D₂] E₂)

variable (R₀ D₁ E₁ D₂ E₂) in
/-- The ring structure of the product. -/
abbrev pairCommRing : CommRing (Pair R₀ D₁ E₁ D₂ E₂) := inferInstance

variable (R₀ D₁ E₁ D₂ E₂) in
/-- The algebra structure of the product over the desk. -/
abbrev pairAlgebra : Algebra R₀ (Pair R₀ D₁ E₁ D₂ E₂) := inferInstance

variable (R₀ D₁ E₁ D₂ E₂) in
/-- The product is étale over the desk. -/
theorem pair_etale [Algebra.Etale D₁ E₁] [Algebra.Etale D₂ E₂] :
    Algebra.Etale R₀ (Pair R₀ D₁ E₁ D₂ E₂) :=
  Algebra.Etale.comp R₀ (R₀ ⊗[D₁] E₁) _

variable (R₀ D₁ E₁ D₂ E₂) in
/-- The product is finite over the desk. -/
theorem pair_finite [Module.Finite D₁ E₁] [Module.Finite D₂ E₂] :
    Module.Finite R₀ (Pair R₀ D₁ E₁ D₂ E₂) :=
  Module.Finite.trans (R₀ ⊗[D₁] E₁) (Pair R₀ D₁ E₁ D₂ E₂)

variable (ρ₁ : E₁ →+* T) (ρ₂ : E₂ →+* T)

/-- The map of the product into `T`. -/
def pairMap (h₁ : κ.comp (algebraMap D₁ R₀) = ρ₁.comp (algebraMap D₁ E₁))
    (h₂ : κ.comp (algebraMap D₂ R₀) = ρ₂.comp (algebraMap D₂ E₂)) :
    Pair R₀ D₁ E₁ D₂ E₂ →+* T :=
  let _ : Algebra R₀ T := κ.toAlgebra
  let f₁ : R₀ ⊗[D₁] E₁ →ₐ[R₀] T :=
    { pullMap κ ρ₁ h₁ with
      commutes' := fun r => by
        change pullMap κ ρ₁ h₁ (r ⊗ₜ 1) = κ r
        rw [pullMap_tmul, map_one, mul_one] }
  let f₂ : R₀ ⊗[D₂] E₂ →ₐ[R₀] T :=
    { pullMap κ ρ₂ h₂ with
      commutes' := fun r => by
        change pullMap κ ρ₂ h₂ (r ⊗ₜ 1) = κ r
        rw [pullMap_tmul, map_one, mul_one] }
  (Algebra.TensorProduct.productMap f₁ f₂).toRingHom

theorem pairMap_tmul (h₁ : κ.comp (algebraMap D₁ R₀) = ρ₁.comp (algebraMap D₁ E₁))
    (h₂ : κ.comp (algebraMap D₂ R₀) = ρ₂.comp (algebraMap D₂ E₂))
    (x : R₀ ⊗[D₁] E₁) (y : R₀ ⊗[D₂] E₂) :
    pairMap κ ρ₁ ρ₂ h₁ h₂ (x ⊗ₜ y) = pullMap κ ρ₁ h₁ x * pullMap κ ρ₂ h₂ y :=
  let _ : Algebra R₀ T := κ.toAlgebra
  Algebra.TensorProduct.productMap_apply_tmul _ _ x y

variable {ρ₁ ρ₂}

/-- **The product lands in the subring** when the desk coefficients and both rooms do. -/
theorem pairMap_mem (h₁ : κ.comp (algebraMap D₁ R₀) = ρ₁.comp (algebraMap D₁ E₁))
    (h₂ : κ.comp (algebraMap D₂ R₀) = ρ₂.comp (algebraMap D₂ E₂)) (Q : Subring T)
    (hκ : ∀ r, κ r ∈ Q) (hρ₁ : ∀ x, ρ₁ x ∈ Q) (hρ₂ : ∀ x, ρ₂ x ∈ Q)
    (p : Pair R₀ D₁ E₁ D₂ E₂) : pairMap κ ρ₁ ρ₂ h₁ h₂ p ∈ Q := by
  induction p using TensorProduct.inductionOn with
  | tmul x y =>
    rw [pairMap_tmul]
    exact Q.mul_mem (pullMap_mem κ h₁ Q hκ hρ₁ x) (pullMap_mem κ h₂ Q hκ hρ₂ y)
  | add x y hx hy => rw [map_add]; exact Q.add_mem hx hy

/-- A change of frame of one room, pulled back to the desk. -/
def pullDeck {D E : Type} [CommRing D] [CommRing E] [Algebra D E] [Algebra D R₀]
    (τ : E →ₐ[D] E) : R₀ ⊗[D] E →ₐ[R₀] R₀ ⊗[D] E :=
  Algebra.TensorProduct.map (AlgHom.id R₀ R₀) τ

theorem pullDeck_tmul {D E : Type} [CommRing D] [CommRing E] [Algebra D E] [Algebra D R₀]
    (τ : E →ₐ[D] E) (r : R₀) (x : E) : pullDeck τ (r ⊗ₜ x) = r ⊗ₜ τ x := rfl

/-- **Changes of frame of both rooms**, on the product over the desk. -/
def pairDeck (τ₁ : E₁ →ₐ[D₁] E₁) (τ₂ : E₂ →ₐ[D₂] E₂) :
    Pair R₀ D₁ E₁ D₂ E₂ →ₐ[R₀] Pair R₀ D₁ E₁ D₂ E₂ :=
  Algebra.TensorProduct.map (pullDeck τ₁) (pullDeck τ₂)

theorem pairDeck_tmul (τ₁ : E₁ →ₐ[D₁] E₁) (τ₂ : E₂ →ₐ[D₂] E₂)
    (x : R₀ ⊗[D₁] E₁) (y : R₀ ⊗[D₂] E₂) :
    pairDeck (R₀ := R₀) τ₁ τ₂ (x ⊗ₜ y) = pullDeck τ₁ x ⊗ₜ pullDeck τ₂ y := rfl

end DeskPairs

/-! ### Incidences on two vertex frames -/

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)
variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

/-- **A desk for two vertices.** A connected base with readable coefficients in the joint
algebra, through which the sections of the rooms of both vertices factor. -/
structure PairDesk (v₁ v₂ : Σ t, J t) where
  R₀ : Type
  [ring : CommRing R₀]
  [conn : ConnectedSpace (PrimeSpectrum R₀)]
  /-- The coefficients of the desk on the joint algebra. -/
  κ : R₀ →+* AtOrder.joint a F levels e₀ he₀
  readable : ∀ r, κ r ∈ a.readable F levels e₀ he₀
  /-- The sections of the two rooms, through the desk. -/
  σ₁ : (AtOrder.room a F levels e₀ he₀ v₁).D →+* R₀
  σ₂ : (AtOrder.room a F levels e₀ he₀ v₂).D →+* R₀
  section₁ : κ.comp σ₁ =
    (a.roomMap F levels e₀ he₀ v₁).comp (algebraMap _ (AtOrder.room a F levels e₀ he₀ v₁).E)
  section₂ : κ.comp σ₂ =
    (a.roomMap F levels e₀ he₀ v₂).comp (algebraMap _ (AtOrder.room a F levels e₀ he₀ v₂).E)

attribute [instance] PairDesk.ring PairDesk.conn

variable {a F levels e₀ he₀}

/-- The product of the two frame torsors over the desk. -/
def PairDesk.Alg {v₁ v₂ : Σ t, J t} (W : a.PairDesk F levels e₀ he₀ v₁ v₂) : Type :=
  DeskPairs.Pair W.R₀ (AtOrder.room a F levels e₀ he₀ v₁).D (AtOrder.room a F levels e₀ he₀ v₁).E
    (AtOrder.room a F levels e₀ he₀ v₂).D (AtOrder.room a F levels e₀ he₀ v₂).E
    (alg₁ := W.σ₁.toAlgebra) (alg₂ := W.σ₂.toAlgebra)

instance PairDesk.instCommRing {v₁ v₂ : Σ t, J t} (W : a.PairDesk F levels e₀ he₀ v₁ v₂) :
    CommRing W.Alg :=
  DeskPairs.pairCommRing W.R₀ _ _ _ _ (alg₁ := W.σ₁.toAlgebra) (alg₂ := W.σ₂.toAlgebra)

instance PairDesk.instAlgebra {v₁ v₂ : Σ t, J t} (W : a.PairDesk F levels e₀ he₀ v₁ v₂) :
    Algebra W.R₀ W.Alg :=
  DeskPairs.pairAlgebra W.R₀ _ _ _ _ (alg₁ := W.σ₁.toAlgebra) (alg₂ := W.σ₂.toAlgebra)

instance PairDesk.instEtale {v₁ v₂ : Σ t, J t} (W : a.PairDesk F levels e₀ he₀ v₁ v₂) :
    Algebra.Etale W.R₀ W.Alg :=
  DeskPairs.pair_etale W.R₀ _ _ _ _ (alg₁ := W.σ₁.toAlgebra) (alg₂ := W.σ₂.toAlgebra)

instance PairDesk.instFinite {v₁ v₂ : Σ t, J t} (W : a.PairDesk F levels e₀ he₀ v₁ v₂) :
    Module.Finite W.R₀ W.Alg :=
  DeskPairs.pair_finite W.R₀ _ _ _ _ (alg₁ := W.σ₁.toAlgebra) (alg₂ := W.σ₂.toAlgebra)

variable (a F levels e₀ he₀) in
/-- **The change of frame `g` at a vertex**, as an automorphism of its room over its base
(`FullRoom.deck`). -/
def roomDeck (v : Σ t, J t) (g : GL (F v.1).I (ZMod (2 ^ levels v.1))) :
    (AtOrder.room a F levels e₀ he₀ v).E →ₐ[(AtOrder.room a F levels e₀ he₀ v).D]
      (AtOrder.room a F levels e₀ he₀ v).E :=
  (((a.line v.1).seedRoom_full (he₀ v.1) v.2).deck g).choose

omit [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] in
/-- The change of frame extends to the punctured room and changes the frame by `g⁻¹` there. -/
theorem roomDeck_spec (v : Σ t, J t) (g : GL (F v.1).I (ZMod (2 ^ levels v.1))) :
    ∃ η : (AtOrder.room a F levels e₀ he₀ v).M →+* (AtOrder.room a F levels e₀ he₀ v).M,
      (∀ x, η (algebraMap _ _ x) = algebraMap _ _ (a.roomDeck F levels e₀ he₀ v g x)) ∧
      ∀ y, η ((AtOrder.room a F levels e₀ he₀ v).take y) =
        (AtOrder.room a F levels e₀ he₀ v).take (((F v.1).level (levels v.1)).act g⁻¹ y) :=
  (((a.line v.1).seedRoom_full (he₀ v.1) v.2).deck g).choose_spec

/-- **Changes of frame at both endpoints**, on the product of their torsors over the desk. -/
def PairDesk.deck {v₁ v₂ : Σ t, J t} (W : a.PairDesk F levels e₀ he₀ v₁ v₂)
    (g₁ : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1))) (g₂ : GL (F v₂.1).I (ZMod (2 ^ levels v₂.1))) :
    W.Alg →ₐ[W.R₀] W.Alg :=
  DeskPairs.pairDeck (R₀ := W.R₀) (D₁ := (AtOrder.room a F levels e₀ he₀ v₁).D)
    (E₁ := (AtOrder.room a F levels e₀ he₀ v₁).E) (D₂ := (AtOrder.room a F levels e₀ he₀ v₂).D)
    (E₂ := (AtOrder.room a F levels e₀ he₀ v₂).E)
    (alg₁ := W.σ₁.toAlgebra) (alg₂ := W.σ₂.toAlgebra)
    (a.roomDeck F levels e₀ he₀ v₁ g₁) (a.roomDeck F levels e₀ he₀ v₂ g₂)

/-- The map of the product of the two torsors into the joint algebra. -/
def PairDesk.map {v₁ v₂ : Σ t, J t} (W : a.PairDesk F levels e₀ he₀ v₁ v₂) :
    W.Alg →+* AtOrder.joint a F levels e₀ he₀ :=
  DeskPairs.pairMap (R₀ := W.R₀) (D₁ := (AtOrder.room a F levels e₀ he₀ v₁).D)
    (E₁ := (AtOrder.room a F levels e₀ he₀ v₁).E) (D₂ := (AtOrder.room a F levels e₀ he₀ v₂).D)
    (E₂ := (AtOrder.room a F levels e₀ he₀ v₂).E) (T := AtOrder.joint a F levels e₀ he₀)
    (alg₁ := W.σ₁.toAlgebra) (alg₂ := W.σ₂.toAlgebra) W.κ
    (a.roomMap F levels e₀ he₀ v₁) (a.roomMap F levels e₀ he₀ v₂) W.section₁ W.section₂

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- The product of the two torsors is read in the joint algebra. -/
theorem PairDesk.map_mem {v₁ v₂ : Σ t, J t} (W : a.PairDesk F levels e₀ he₀ v₁ v₂) (p : W.Alg) :
    W.map p ∈ a.readable F levels e₀ he₀ := by
  -- elaborated without the expected type: unifying first runs into a `whnf` timeout
  have h := DeskPairs.pairMap_mem (R₀ := W.R₀) (D₁ := (AtOrder.room a F levels e₀ he₀ v₁).D)
    (E₁ := (AtOrder.room a F levels e₀ he₀ v₁).E) (D₂ := (AtOrder.room a F levels e₀ he₀ v₂).D)
    (E₂ := (AtOrder.room a F levels e₀ he₀ v₂).E) (T := AtOrder.joint a F levels e₀ he₀)
    (alg₁ := W.σ₁.toAlgebra) (alg₂ := W.σ₂.toAlgebra) W.κ
    W.section₁ W.section₂ (a.readable F levels e₀ he₀) W.readable (a.roomMap_readable v₁)
    (a.roomMap_readable v₂)
  exact h p

/-- **An incidence on two vertex frames**, read on the product of their torsors over a desk. -/
def ReadIncidence.ofPair {v₁ v₂ : Σ t, J t} (W : a.PairDesk F levels e₀ he₀ v₁ v₂)
    (kind : DiagramKind) {Value : Type} [Finite Value] (base : (EtSite (Sp W.R₀)).pt)
    (coord : Sol base.rv W.Alg → Value)
    (invariant : ∀ (g : EtPath base base) s, coord (g.trSol s) = coord s)
    (act : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1)) → GL (F v₂.1).I (ZMod (2 ^ levels v₂.1)) →
      Value → Value) :
    a.ReadIncidence F levels e₀ he₀ where
  kind := kind
  vertices := {v₁, v₂}
  R₀ := W.R₀
  P := W.Alg
  ψ := W.map
  readable := W.map_mem
  Value := Value
  base := base
  coord := coord
  invariant := invariant
  act g := act (g v₁.1 v₁.2) (g v₂.1 v₂.2)
  act_local g g' h := by
    show act (g v₁.1 v₁.2) (g v₂.1 v₂.2) = act (g' v₁.1 v₁.2) (g' v₂.1 v₂.2)
    rw [h v₁ (Set.mem_insert _ _), h v₂ (Set.mem_insert_of_mem _ (Set.mem_singleton _))]

end SeedLines
end SectionConjecture.LogBound.TraceCharts
