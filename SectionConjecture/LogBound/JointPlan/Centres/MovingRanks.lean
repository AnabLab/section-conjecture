import SectionConjecture.LogBound.JointPlan.Centres.MovingBounds
import SectionConjecture.LogBound.JointPlan.Centres.Matching
import SectionConjecture.LogBound.JointPlan.Centres.ParamLevels

/-!
# Rank tests for the four moving subspaces

First project to P, then to D on the kernel of P. Both coordinates
come from the same integral retraction. The remaining space is the
forgotten kernel. Taylor surjectivity computes the first image on
the active side, even when the simultaneous frame is not yet known.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open Equations.Jet FlagInterpolation MarkedWires Matrix Module

variable {W : FI} {h d R : ℕ} {band : CentralBand}

namespace WireSide

variable (a : WireSide W h d R band)

private def readP : (W.α → ℂ) →ₗ[ℂ] (Request h d → ℂ) :=
  (LinearMap.funLeft ℂ ℂ (fun i => Sum.inr (Sum.inl i))).comp
    (a.basis.project.map (Int.cast : ℤ → ℂ)).mulVecLin

private def readD : (W.α → ℂ) →ₗ[ℂ] (Coeff h d R → ℂ) :=
  (LinearMap.funLeft ℂ ℂ (fun i => Sum.inr (Sum.inr i))).comp
    (a.basis.project.map (Int.cast : ℤ → ℂ)).mulVecLin

private theorem readP_vector (z : a.source.forgotten.α → ℂ)
    (P : Request h d → ℂ) (D : Coeff h d R → ℂ) :
    a.readP (a.basis.movingVector z P D) = P := by
  rw [readP, LinearMap.comp_apply, Matrix.mulVecLin_apply, a.basis.project_movingVector] <;> rfl

private theorem readD_vector (z : a.source.forgotten.α → ℂ)
    (P : Request h d → ℂ) (D : Coeff h d R → ℂ) :
    a.readD (a.basis.movingVector z P D) = D := by
  rw [readD, LinearMap.comp_apply, Matrix.mulVecLin_apply, a.basis.project_movingVector] <;> rfl

/-- The last nontrivial stage measures precisely the forgotten tape. -/
theorem movingIntersection_four (F : BlockFrame W.α) (r : ℤ) :
    a.movingIntersection F r 4 = finrank ℂ (a.forgottenTape F r) := by
  let ι : (a.source.forgotten.α → ℂ) →ₗ[ℂ] (Source a.source.forgotten h d R → ℂ) :=
    { toFun := fun z => Sum.elim z (Sum.elim 0 0)
      map_add' := by intro x y; ext (j | j | j) <;> simp
      map_smul' := by intro t x; ext (j | j | j) <;> simp }
  let L := (a.basis.moving.map (Int.cast : ℤ → ℂ)).mulVecLin.comp ι
  have inj : Function.Injective L := by
    intro v w hvw
    change a.basis.movingVector v 0 0 = a.basis.movingVector w 0 0 at hvw
    have he : a.basis.project.map (Int.cast : ℤ → ℂ) *ᵥ a.basis.movingVector v 0 0 =
        a.basis.project.map (Int.cast : ℤ → ℂ) *ᵥ a.basis.movingVector w 0 0 :=
      congrArg (fun x => a.basis.project.map (Int.cast : ℤ → ℂ) *ᵥ x) hvw
    rw [a.basis.project_movingVector, a.basis.project_movingVector] at he
    exact funext fun i => congrFun he (.inl i)
  have eq : (a.forgottenTape F r).map L = F.tape r ⊓ a.movingChain 4 := by
    ext x
    rw [Submodule.mem_inf]
    change _ ↔ x ∈ F.tape r ∧ x ∈ (a.movingChain 4 : Set (W.α → ℂ))
    rw [a.movingChain_four]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv, v, rfl⟩
    · rintro ⟨hx, v, rfl⟩
      exact ⟨v, hx, rfl⟩
  rw [movingIntersection, ← eq]
  exact (Submodule.equivMapOfInjective L inj _).finrank_eq.symm

private theorem mem_chain {q : ℤ} {m : Preliminary}
    (hq : (a.movingChain q : Set (W.α → ℂ)) = a.movingSlice m) (x : W.α → ℂ) :
    x ∈ a.movingChain q ↔
      ∃ z P D, x = a.basis.movingVector z P D ∧ P ∈ m.polySpace h d := by
  change x ∈ (a.movingChain q : Set (W.α → ℂ)) ↔ _
  rw [hq] <;> rfl

set_option maxHeartbeats 400000 in
/-- Rank-nullity twice, first at the P coordinate and then at the D coordinate. -/
theorem movingIntersection_split (F : BlockFrame W.α) (r q : ℤ) (m : Preliminary)
    (hq : (a.movingChain q : Set (W.α → ℂ)) = a.movingSlice m)
    (U : Submodule ℂ (Request h d → ℂ)) (V : Submodule ℂ (Coeff h d R → ℂ))
    (hp : ∀ P, (∃ D z, a.basis.movingVector z P D ∈ F.tape r) ↔ P ∈ U)
    (hd : ∀ D, (∃ z, a.basis.movingVector z 0 D ∈ F.tape r) ↔ D ∈ V) :
    a.movingIntersection F r q = finrank ℂ (a.forgottenTape F r) +
      finrank ℂ V + finrank ℂ (U ⊓ m.polySpace h d : Submodule ℂ (Request h d → ℂ)) := by
  let L := F.tape r ⊓ a.movingChain q
  let N := L ⊓ LinearMap.ker a.readP
  have p : L.map a.readP = U ⊓ m.polySpace h d := by
    ext P
    rw [Submodule.mem_inf, ← hp]
    constructor
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      obtain ⟨z, P, D, rfl, hP⟩ := (a.mem_chain hq x).mp hx'
      rw [a.readP_vector]
      exact ⟨⟨D, z, hx⟩, hP⟩
    · rintro ⟨⟨D, z, hz⟩, hP⟩
      exact ⟨_, ⟨hz, (a.mem_chain hq _).mpr ⟨z, P, D, rfl, hP⟩⟩, a.readP_vector z P D⟩
  have n (x : W.α → ℂ) : x ∈ N ↔
      x ∈ F.tape r ∧ ∃ z D, x = a.basis.movingVector z 0 D := by
    constructor
    · rintro ⟨⟨hx, hx'⟩, h0⟩
      obtain ⟨z, P, D, rfl, _⟩ := (a.mem_chain hq x).mp hx'
      change a.readP (a.basis.movingVector z P D) = 0 at h0
      rw [a.readP_vector] at h0
      subst P
      exact ⟨hx, z, D, rfl⟩
    · rintro ⟨hx, z, D, rfl⟩
      exact ⟨⟨hx, (a.mem_chain hq _).mpr ⟨z, 0, D, rfl, Submodule.zero_mem _⟩⟩,
        LinearMap.mem_ker.mpr (a.readP_vector z 0 D)⟩
  have s : N.map a.readD = V := by
    ext D
    rw [← hd]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hx, z, D, rfl⟩ := (n x).mp hx
      rw [a.readD_vector]
      exact ⟨z, hx⟩
    · rintro ⟨z, hz⟩
      exact ⟨_, (n _).mpr ⟨hz, z, D, rfl⟩, a.readD_vector z 0 D⟩
  have k : N ⊓ LinearMap.ker a.readD = F.tape r ⊓ a.movingChain 4 := by
    ext x
    rw [Submodule.mem_inf, n, LinearMap.mem_ker, Submodule.mem_inf]
    change _ ↔ x ∈ F.tape r ∧ x ∈ (a.movingChain 4 : Set (W.α → ℂ))
    rw [a.movingChain_four]
    constructor
    · rintro ⟨⟨hx, z, D, rfl⟩, h0⟩
      rw [a.readD_vector] at h0
      subst D
      exact ⟨hx, z, rfl⟩
    · rintro ⟨hx, z, rfl⟩
      exact ⟨⟨hx, z, 0, rfl⟩, a.readD_vector z 0 0⟩
  have h₁ := RankTests.rank_loss L a.readP
  have h₂ := RankTests.rank_loss N a.readD
  rw [p] at h₁
  rw [s, k] at h₂
  change (finrank ℂ L : ℤ) - finrank ℂ N = _ at h₁
  rw [← a.movingIntersection_four F r]
  change finrank ℂ L = finrank ℂ (F.tape r ⊓ a.movingChain 4 : Submodule ℂ _) + _ + _
  omega

end WireSide

variable {S : MarkedWires.Shape} {H : Ranks.Hodge h d R}
    {A : HodgeData S H} {arc : Bool} {b : Location A arc} (E : Extension b)

namespace Extension

/-- Every P can be matched by a coefficient list through order R. -/
theorem movingActive_existsD (r : ℤ) (P : Request h d → ℂ) :
    (∃ D, E.movingActive r P D) ↔ P ∈ gateSub _ (r ≤ R) := by
  rw [mem_gateSub]
  constructor
  · rintro ⟨D, hD⟩ h
    exact (hD.2 (lt_of_not_ge h)).1
  intro hp
  by_cases hj : ∃ j : Fin R, r = (j.val : ℤ) + 1
  · obtain ⟨j, rfl⟩ := hj
    choose T hT using fun μ : Request h d => exists_row_taylor j E.endpoint
      ((E.inputChange j).symm
        (((b.relative j).rows (polynomial P)).coeff (Finsupp.equivFunOnFinite.symm μ.exp)))
    refine ⟨fun p => T p.1 p.2, ?_, fun h => absurd h (by omega)⟩
    intro i hi μ
    have e : i = j := Fin.ext (by omega)
    subst i
    change E.inputChange j (Ambient.taylor (j.val + 1) E.endpoint (polynomial (T μ))) = _
    rw [hT, AlgEquiv.apply_symm_apply]
  · exact ⟨0, fun i hi => (hj ⟨i, hi⟩).elim, fun h => ⟨hp (not_le.mpr h), rfl⟩⟩

/-- At P = 0 the active matching equations remove exactly the low Taylor coefficients. -/
theorem movingActive_zero_iff (r : ℤ) (D : Coeff h d R → ℂ) :
    E.movingActive r 0 D ↔ D ∈ Dact E.endpoint r := by
  by_cases high : (R : ℤ) < r
  · rw [mem_Dact_high E.endpoint high]
    exact ⟨fun h => (h.2 high).2,
      fun h => ⟨fun i hi => absurd hi (by omega), fun _ => ⟨rfl, h⟩⟩⟩
  by_cases low : r ≤ 0
  · rw [mem_Dact_iff]
    exact ⟨fun _ _ _ h => absurd h (by omega),
      fun _ => ⟨fun i hi => absurd hi (by omega), fun h => (high h).elim⟩⟩
  let j : Fin R := ⟨(r - 1).toNat, by omega⟩
  have ej : r = (j.val : ℤ) + 1 := by dsimp [j]; omega
  rw [ej, ← rows_taylor_eq_zero_iff]
  have hz (μ : Request h d) :
      ((b.relative j).rows (polynomial (0 : Request h d → ℂ))).coeff
        (Finsupp.equivFunOnFinite.symm μ.exp) = 0 := by
    have hzero := E.matchesRows_zero j μ
    have he : row (0 : Coeff h d R → ℂ) μ = 0 := by simp [row, polynomial]
    rw [he, map_zero, map_zero] at hzero
    exact hzero.symm
  constructor
  · intro h μ
    apply (E.inputChange j).injective
    rw [map_zero, h.1 j rfl μ, hz]
  · intro h
    refine ⟨?_, fun hr => absurd hr (by omega)⟩
    intro i hi μ
    have e : i = j := Fin.ext (by omega)
    subst i
    rw [h μ, map_zero, hz]

end Extension

namespace WireSide

variable (a : WireSide W h d R band)

theorem movingIntersection_active (F : BlockFrame W.α)
    (read : ∀ r P D, (∃ z, a.basis.movingVector z P D ∈ F.tape r) ↔ E.movingActive r P D)
    (r q : ℤ) (m : Preliminary) (hq : (a.movingChain q : Set (W.α → ℂ)) = a.movingSlice m) :
    a.movingIntersection F r q = finrank ℂ (a.forgottenTape F r) +
      (Finset.univ.filter fun c : Coeff h d R => r ≤ (c.2.degree : ℤ)).card +
      finrank ℂ (gateSub _ (r ≤ R) ⊓ m.polySpace h d : Submodule ℂ (Request h d → ℂ)) := by
  rw [← finrank_Dact (d := d) (R := R) E.endpoint r]
  apply a.movingIntersection_split F r q m hq
  · intro P
    simp_rw [read]
    exact E.movingActive_existsD r P
  · intro D
    exact (read r 0 D).trans (E.movingActive_zero_iff r D)

theorem movingIntersection_dormant (F : BlockFrame W.α)
    (read : ∀ r P D, (∃ z, a.basis.movingVector z P D ∈ F.tape r) ↔ E.movingDormant r P D)
    (r q : ℤ) (m : Preliminary) (hq : (a.movingChain q : Set (W.α → ℂ)) = a.movingSlice m) :
    a.movingIntersection F r q = finrank ℂ (a.forgottenTape F r) +
      Fintype.card (Request h d) *
        (Finset.univ.filter fun ν : Request h (R - 1) => r ≤ (R : ℤ) + ν.degree).card +
      finrank ℂ ((A.coefficient arc).F (r - R) ⊓ m.polySpace h d :
        Submodule ℂ (Request h d → ℂ)) := by
  rw [← finrank_dormantD (d := d) (R := R) E.endpoint r]
  apply a.movingIntersection_split F r q m hq
  · intro P
    simp_rw [read]
    exact ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨0, h, E.copyStep_zero r⟩⟩
  · intro D
    rw [read, mem_dormantD_iff]
    exact ⟨fun h => h.2, fun h => ⟨Submodule.zero_mem _, h⟩⟩

variable {S' : MarkedWires.Shape} {A' : HodgeData S' H} {arc' : Bool} {b' : Location A' arc'}
    {E} {E' : Extension b'} {F G : BlockFrame W.α}

/-- Four comparisons from the active equations and the single forgotten rank. -/
theorem movingIntersection_active_eq
    (read : ∀ r P D, (∃ z, a.basis.movingVector z P D ∈ F.tape r) ↔ E.movingActive r P D)
    (read' : ∀ r P D, (∃ z, a.basis.movingVector z P D ∈ G.tape r) ↔ E'.movingActive r P D)
    (hk : ∀ r, finrank ℂ (a.forgottenTape F r) = finrank ℂ (a.forgottenTape G r))
    (r q : ℤ) (lo : 1 ≤ q) (hi : q ≤ 4) :
    a.movingIntersection F r q = a.movingIntersection G r q := by
  have aux (m : Preliminary) (e : (a.movingChain q : Set (W.α → ℂ)) = a.movingSlice m) :
      a.movingIntersection F r q = a.movingIntersection G r q := by
    rw [a.movingIntersection_active E F read r q m e,
      a.movingIntersection_active E' G read' r q m e, hk]
  interval_cases q
  · exact aux .full a.movingChain_one
  · exact aux .constant a.movingChain_two
  · exact aux .zero a.movingChain_three
  · rw [a.movingIntersection_four, a.movingIntersection_four, hk]

/-- The dormant images depend on the Hodge type, not on the logarithms or the chosen lift. -/
theorem movingIntersection_dormant_eq
    (read : ∀ r P D, (∃ z, a.basis.movingVector z P D ∈ F.tape r) ↔ E.movingDormant r P D)
    (read' : ∀ r P D, (∃ z, a.basis.movingVector z P D ∈ G.tape r) ↔ E'.movingDormant r P D)
    (hk : ∀ r, finrank ℂ (a.forgottenTape F r) = finrank ℂ (a.forgottenTape G r))
    (r q : ℤ) (lo : 1 ≤ q) (hi : q ≤ 4) :
    a.movingIntersection F r q = a.movingIntersection G r q := by
  interval_cases q
  · rw [a.movingIntersection_dormant E F read r 1 .full a.movingChain_one,
      a.movingIntersection_dormant E' G read' r 1 .full a.movingChain_one, hk,
      show Preliminary.polySpace h d .full = ⊤ from rfl, inf_top_eq, inf_top_eq,
      finrank_coefficient_F, finrank_coefficient_F]
  · rw [a.movingIntersection_dormant E F read r 2 .constant a.movingChain_two,
      a.movingIntersection_dormant E' G read' r 2 .constant a.movingChain_two, hk,
      show Preliminary.polySpace h d .constant = constantLine h d from rfl,
      finrank_inf_constantLine, finrank_inf_constantLine]
  · rw [a.movingIntersection_dormant E F read r 3 .zero a.movingChain_three,
      a.movingIntersection_dormant E' G read' r 3 .zero a.movingChain_three, hk,
      show Preliminary.polySpace h d .zero = ⊥ from rfl, inf_bot_eq, inf_bot_eq]
  · rw [a.movingIntersection_four, a.movingIntersection_four, hk]

end WireSide
end SectionConjecture.LogBound.JointPlan.Centres
