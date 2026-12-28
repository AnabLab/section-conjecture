import SectionConjecture.LogBound.TraceCharts.ActualDesks

/-!
# Central arrows of the H diagram

oai-miner #518356 and #3672 (comment 8157434443), [M] 4964–4985: the only maps between
systems in the H diagram are central identifications. Each one is read on the product of the
frame torsors of its two endpoints over their common desk, each endpoint in its own factor.
The consumers read them only as the cleared plan matrix modulo `2 ^ K` in the two endpoint
frames (worker-1 #521166: `PlanGraph.graph`, `copZ K` on both copies, `copZ_eq` after `dropZ K`).

* `CentralArrow v₁ v₂`: the input. A matrix of the arrow in the frames at `v₁` and `v₂`, read
  on the actual desk (`SeedLines.actualDesk`), constant along its étale loops (the arrow is
  horizontal over the desk), and changed by the changes of frame at the two endpoints
  (`PairDesk.deck`) as `act` prescribes. The last property is what `FibreOrbit` needs.
* `ReadIncidence.ofCentralArrow`: the incidence of kind `systemMap`. A change of frames `g`
  acts by `A ↦ g v₂ * A * (g v₁)⁻¹`, reduced to `2 ^ K` (`frameChange`). By
  `JointDiagram.ofIncidences_readable` it is readable.

**The order of the law.** Points move by `x ↦ x.comp (deck g₁ g₂)`. This is a left action:
moving by `g` and then by `h` is moving by `h * g` (`SeedLines.PairDesk.deck_comp`, from
`SeedLines.roomDeck_comp`). So the law of an arrow must be a left action too
(`SeedLines.PairDesk.act_mul_of_equivariant`). `frameChange` is one (`frameChange_mul`), and the
relative position `g₂ * g₁⁻¹` of two frames of one system is a solution with value `1` at equal
frames (`frameChange_relative`). The right action `A ↦ g₂⁻¹ * A * g₁` of an earlier version
forced the matrix to vanish as soon as a frame has two vectors (Deicyde, #4989 and #5102).

The residue lattice enters only through these arrows (saturation before reduction is a
property of the matrix, not a separate reading). The intermediate quotients of the output
lie on the fixed wires and need no incidence.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry

/-- **The change of frames** `g₁` at the source and `g₂` at the target on a matrix at
precision `K`: `M ↦ g₂ * M * g₁⁻¹`, both reduced to `2 ^ K`. -/
def frameChange {I₁ I₂ : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    {K n₁ n₂ : ℕ} (le₁ : K ≤ n₁) (le₂ : K ≤ n₂) (g₁ : GL I₁ (ZMod (2 ^ n₁)))
    (g₂ : GL I₂ (ZMod (2 ^ n₂))) (M : Matrix I₂ I₁ (ZMod (2 ^ K))) : Matrix I₂ I₁ (ZMod (2 ^ K)) :=
  (reduce le₂ g₂).val * M * (reduce le₁ g₁⁻¹).val

section FrameChange

variable {I₁ I₂ : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
  {K n₁ n₂ : ℕ} (le₁ : K ≤ n₁) (le₂ : K ≤ n₂)

/-- **The change of frames is a left action**: `g` and then `h` is `h * g`, in the same order
as the changes of frame on the points (`SeedLines.PairDesk.deck_comp`). -/
theorem frameChange_mul (g₁ h₁ : GL I₁ (ZMod (2 ^ n₁))) (g₂ h₂ : GL I₂ (ZMod (2 ^ n₂)))
    (M : Matrix I₂ I₁ (ZMod (2 ^ K))) :
    frameChange le₁ le₂ (h₁ * g₁) (h₂ * g₂) M =
      frameChange le₁ le₂ h₁ h₂ (frameChange le₁ le₂ g₁ g₂ M) := by
  simp only [frameChange, _root_.mul_inv_rev, map_mul, Units.val_mul, Matrix.mul_assoc]

theorem frameChange_one (M : Matrix I₂ I₁ (ZMod (2 ^ K))) :
    frameChange le₁ le₂ (1 : GL I₁ (ZMod (2 ^ n₁))) (1 : GL I₂ (ZMod (2 ^ n₂))) M = M := by
  simp [frameChange]

/-- **A non-zero solution of the law.** For two frames `g₁`, `g₂` of the same system, their
relative position `g₂ * g₁⁻¹` changes by `frameChange`. At equal frames it is the identity,
which is not zero as soon as `K ≥ 1` and the frame has a vector. This is the identity arrow of a
system with itself on the model torsor. -/
theorem frameChange_relative (le : K ≤ n₁) (g₁ g₂ h₁ h₂ : GL I₁ (ZMod (2 ^ n₁))) :
    frameChange le le h₁ h₂ ((reduce le (g₂ * g₁⁻¹)).val) =
      (reduce le ((h₂ * g₂) * (h₁ * g₁)⁻¹)).val := by
  simp only [frameChange, _root_.mul_inv_rev, map_mul, Units.val_mul, Matrix.mul_assoc]

theorem relative_self_ne_zero [Nonempty I₁] (le : K ≤ n₁) (hK : 1 ≤ K)
    (g : GL I₁ (ZMod (2 ^ n₁))) : (reduce le (g * g⁻¹)).val ≠ 0 := by
  rw [mul_inv_cancel, map_one, Units.val_one]
  have : Fact (1 < 2 ^ K) := ⟨Nat.one_lt_two_pow (by omega)⟩
  exact one_ne_zero

end FrameChange

namespace DeskPairs

/-- Changes of frame of both rooms compose factor by factor. -/
theorem pairDeck_comp {R₀ D₁ E₁ D₂ E₂ : Type} [CommRing R₀] [CommRing D₁] [CommRing E₁]
    [CommRing D₂] [CommRing E₂] [Algebra D₁ E₁] [Algebra D₂ E₂] [alg₁ : Algebra D₁ R₀]
    [alg₂ : Algebra D₂ R₀] (σ₁ τ₁ : E₁ →ₐ[D₁] E₁) (σ₂ τ₂ : E₂ →ₐ[D₂] E₂) :
    (pairDeck (R₀ := R₀) σ₁ σ₂).comp (pairDeck τ₁ τ₂) = pairDeck (σ₁.comp τ₁) (σ₂.comp τ₂) := by
  unfold pairDeck pullDeck
  rw [Algebra.TensorProduct.map_id_comp, Algebra.TensorProduct.map_id_comp,
    Algebra.TensorProduct.map_comp]

/-- `pairDeck_comp` with the composites given. -/
theorem pairDeck_comp_of {R₀ D₁ E₁ D₂ E₂ : Type} [CommRing R₀] [CommRing D₁] [CommRing E₁]
    [CommRing D₂] [CommRing E₂] [Algebra D₁ E₁] [Algebra D₂ E₂] [alg₁ : Algebra D₁ R₀]
    [alg₂ : Algebra D₂ R₀] (σ₁ τ₁ : E₁ →ₐ[D₁] E₁) (σ₂ τ₂ : E₂ →ₐ[D₂] E₂)
    (ρ₁ : E₁ →ₐ[D₁] E₁) (ρ₂ : E₂ →ₐ[D₂] E₂) (h₁ : σ₁.comp τ₁ = ρ₁) (h₂ : σ₂.comp τ₂ = ρ₂) :
    (pairDeck (R₀ := R₀) σ₁ σ₂).comp (pairDeck τ₁ τ₂) = pairDeck ρ₁ ρ₂ := by
  subst h₁ h₂
  exact pairDeck_comp σ₁ τ₁ σ₂ τ₂

end DeskPairs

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
  [Nontrivial (C.P.Cover B.ring)]

/-- **A central arrow of the H diagram** from the system at `v₁` to the system at `v₂`. Its
matrix modulo `2 ^ K` in the two frames, read on the actual desk of the two vertices. It is
constant along the étale loops of the desk: the arrow is horizontal. -/
structure CentralArrow (v₁ v₂ : Σ t, J t) where
  /-- The precision at which the consumers read the arrow. -/
  K : ℕ
  le₁ : K ≤ levels v₁.1
  le₂ : K ≤ levels v₂.1
  /-- The base point of the desk where the matrix is given. -/
  base : (EtSite (Sp (a.actualDesk F levels e₀ he₀ v₁ v₂).R₀)).pt
  /-- The matrix of the arrow in the frames of its two endpoints. -/
  matrix : Sol base.rv (a.actualDesk F levels e₀ he₀ v₁ v₂).Alg →
    Matrix (F v₂.1).I (F v₁.1).I (ZMod (2 ^ K))
  /-- The arrow is horizontal over the desk. -/
  horizontal : ∀ (g : EtPath base base) x, matrix (g.trSol x) = matrix x
  /-- Changing the frames at the two endpoints changes the matrix by `M ↦ g₂ * M * g₁⁻¹`
  (`frameChange`), a left action like the change of frames on the points. This gives
  `FibreOrbit` (section-worker-3, #5031) for the incidence. -/
  equivariant : ∀ (g₁ : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1)))
    (g₂ : GL (F v₂.1).I (ZMod (2 ^ levels v₂.1))) x,
    matrix (x.comp ((a.actualDesk F levels e₀ he₀ v₁ v₂).deck g₁ g₂)) =
      frameChange le₁ le₂ g₁ g₂ (matrix x)

variable {a F levels e₀ he₀}

omit [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [Nontrivial (C.P.Cover B.ring)] in
/-- **The changes of frame of a room compose as a left action**: `g` after `h`, as maps of
functions, is `h * g`. It needs the room to embed in the punctured room, where the changes of
frame are pinned down by the frame readings (`FullRoom.ext`). -/
theorem roomDeck_comp (v : Σ t, J t)
    (inj : Function.Injective (algebraMap (AtOrder.room a F levels e₀ he₀ v).E
      (AtOrder.room a F levels e₀ he₀ v).M))
    (g h : GL (F v.1).I (ZMod (2 ^ levels v.1))) :
    (a.roomDeck F levels e₀ he₀ v g).comp (a.roomDeck F levels e₀ he₀ v h) =
      a.roomDeck F levels e₀ he₀ v (h * g) := by
  obtain ⟨ηg, hgE, hgT⟩ := roomDeck_spec (e₀ := e₀) (he₀ := he₀) v g
  obtain ⟨ηh, hhE, hhT⟩ := roomDeck_spec (e₀ := e₀) (he₀ := he₀) v h
  obtain ⟨ηhg, hhgE, hhgT⟩ := roomDeck_spec (e₀ := e₀) (he₀ := he₀) v (h * g)
  have full : FullRoom (AtOrder.room a F levels e₀ he₀ v) :=
    (a.line v.1).seedRoom_full (he₀ v.1) v.2
  have key : ηg.comp ηh = ηhg := by
    refine full.ext _ _ (fun p => ?_) (fun y => ?_)
    · simp only [RingHom.comp_apply, hhE, hgE, hhgE, Room.rail, AlgHom.commutes]
    · simp only [RingHom.comp_apply, hhT, hgT, hhgT, _root_.mul_inv_rev, map_mul,
        AlgEquiv.mul_apply]
  ext x
  apply inj
  rw [AlgHom.comp_apply, ← hgE, ← hhE, ← hhgE]
  exact RingHom.congr_fun key _

omit [Fintype S] [∀ i, Fintype (J i)] [Nontrivial (C.P.Cover B.ring)] in
/-- **Changes of frame on the product compose as a left action**: `(g₁, g₂)` after `(h₁, h₂)`
is `(h₁ * g₁, h₂ * g₂)`. -/
theorem PairDesk.deck_comp {v₁ v₂ : Σ t, J t} (W : a.PairDesk F levels e₀ he₀ v₁ v₂)
    (inj₁ : Function.Injective (algebraMap (AtOrder.room a F levels e₀ he₀ v₁).E
      (AtOrder.room a F levels e₀ he₀ v₁).M))
    (inj₂ : Function.Injective (algebraMap (AtOrder.room a F levels e₀ he₀ v₂).E
      (AtOrder.room a F levels e₀ he₀ v₂).M))
    (g₁ h₁ : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1)))
    (g₂ h₂ : GL (F v₂.1).I (ZMod (2 ^ levels v₂.1))) :
    (W.deck g₁ g₂).comp (W.deck h₁ h₂) = W.deck (h₁ * g₁) (h₂ * g₂) := by
  -- stated in the generic product first: unifying through the rooms runs into a timeout
  have h := DeskPairs.pairDeck_comp_of (R₀ := W.R₀) (D₁ := (AtOrder.room a F levels e₀ he₀ v₁).D)
    (E₁ := (AtOrder.room a F levels e₀ he₀ v₁).E) (D₂ := (AtOrder.room a F levels e₀ he₀ v₂).D)
    (E₂ := (AtOrder.room a F levels e₀ he₀ v₂).E) (alg₁ := W.σ₁.toAlgebra)
    (alg₂ := W.σ₂.toAlgebra) (a.roomDeck F levels e₀ he₀ v₁ g₁)
    (a.roomDeck F levels e₀ he₀ v₁ h₁) (a.roomDeck F levels e₀ he₀ v₂ g₂)
    (a.roomDeck F levels e₀ he₀ v₂ h₂) _ _ (roomDeck_comp v₁ inj₁ g₁ h₁)
    (roomDeck_comp v₂ inj₂ g₂ h₂)
  exact h

omit [Fintype S] [∀ i, Fintype (J i)] [Nontrivial (C.P.Cover B.ring)] in
/-- **The law of an incidence on a pair is a left action.** Any reading `c` of the points that
changes by `act` under the changes of frame satisfies `act (h * g) = act h ∘ act g` on its
values. This is the check that a law like `M ↦ g₂⁻¹ * M * g₁` (a right action) cannot pass. -/
theorem PairDesk.act_mul_of_equivariant {v₁ v₂ : Σ t, J t} (W : a.PairDesk F levels e₀ he₀ v₁ v₂)
    (inj₁ : Function.Injective (algebraMap (AtOrder.room a F levels e₀ he₀ v₁).E
      (AtOrder.room a F levels e₀ he₀ v₁).M))
    (inj₂ : Function.Injective (algebraMap (AtOrder.room a F levels e₀ he₀ v₂).E
      (AtOrder.room a F levels e₀ he₀ v₂).M))
    {base : (EtSite (Sp W.R₀)).pt} {Value : Type} (c : Sol base.rv W.Alg → Value)
    (act : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1)) → GL (F v₂.1).I (ZMod (2 ^ levels v₂.1)) →
      Value → Value)
    (hc : ∀ g₁ g₂ x, c (x.comp (W.deck g₁ g₂)) = act g₁ g₂ (c x))
    (g₁ h₁ : GL (F v₁.1).I (ZMod (2 ^ levels v₁.1)))
    (g₂ h₂ : GL (F v₂.1).I (ZMod (2 ^ levels v₂.1))) (x : Sol base.rv W.Alg) :
    act (h₁ * g₁) (h₂ * g₂) (c x) = act h₁ h₂ (act g₁ g₂ (c x)) := by
  calc act (h₁ * g₁) (h₂ * g₂) (c x) = c (x.comp (W.deck (h₁ * g₁) (h₂ * g₂))) := (hc _ _ x).symm
    _ = c ((x.comp (W.deck g₁ g₂)).comp (W.deck h₁ h₂)) := by
      rw [← W.deck_comp inj₁ inj₂]
      exact congrArg c (Sol.ext fun _ => rfl)
    _ = act h₁ h₂ (act g₁ g₂ (c x)) := by rw [hc, hc]

variable (a F levels e₀ he₀) in
/-- **The incidence of a central arrow.** A change of the frames at the two endpoints acts on
the matrix by `A ↦ g v₂ * A * (g v₁)⁻¹` at the precision of the arrow (`frameChange`). -/
def ReadIncidence.ofCentralArrow {v₁ v₂ : Σ t, J t}
    (A : a.CentralArrow F levels e₀ he₀ v₁ v₂) : a.ReadIncidence F levels e₀ he₀ :=
  ReadIncidence.ofPair (a.actualDesk F levels e₀ he₀ v₁ v₂) .systemMap A.base
    A.matrix A.horizontal fun g₁ g₂ M => frameChange A.le₁ A.le₂ g₁ g₂ M

end SeedLines
end SectionConjecture.LogBound.TraceCharts
