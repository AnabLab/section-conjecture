import SectionConjecture.LogBound.JointPlan.Centres.AdaptedDisplays
import SectionConjecture.LogBound.JointPlan.Centres.AdaptedCuts
import SectionConjecture.LogBound.JointPlan.Centres.DormantParams
import SectionConjecture.LogBound.JointPlan.Centres.StepRetraction
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.DoubleSplitting

/-!
# A moving basis for the nested preliminary restrictions

TrRank 325–340. In the moving block the kernel, the fibre over zero,
the fibre over the constant line, and the full allowed space form a
chain. A second filtration therefore suffices for exact adaptation.
The estimate on such a simultaneous basis is a separate input.

Projection to the allowed columns commutes with taking the levels of
the moving tape in the sense that it preserves each level. Reading the
coefficient rows of the integral retraction after that projection gives
a filtered linear map to the independent copy of the coefficients.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open FlagInterpolation MarkedWires Restriction MeasuredFlags Matrix
open scoped Alphabet

variable {W : FI} {h d R : ℕ} {band : CentralBand} (a : WireSide W h d R band)

/-- The moving part of a non-scalar preliminary row. The coefficient
vector and the forgotten vector are both free. -/
def movingSlice (mode : Preliminary) : Set (W.α → ℂ) :=
  {v | ∃ z P D, v = a.basis.movingVector z P D ∧ P ∈ mode.polySpace h d}

/-- The moving basis exhibits the nested restrictions, before duplicating D. -/
structure MovingAdapted (M : BlockFrame W.α) : Prop where
  kernel : Adapted M.mat (Set.range fun z => a.basis.movingVector z 0 0)
  rows : ∀ mode : Preliminary, mode ≠ .scalar → Adapted M.mat (a.movingSlice mode)

/-- A bounded simultaneous basis on the moving side alone. -/
def MovingSimultaneous (F : BlockFrame W.α) (B : ℝ) : Prop :=
  ∃ M : BlockFrame W.α, M.tape = F.tape ∧ a.MovingAdapted M ∧ M.Bounded B

private def movingStage (U : Submodule ℂ (Request h d → ℂ))
    (V : Submodule ℂ (Coeff h d R → ℂ)) : Submodule ℂ (W.α → ℂ) where
  carrier := {v | ∃ z P D, v = a.basis.movingVector z P D ∧ P ∈ U ∧ D ∈ V}
  zero_mem' := by
    refine ⟨0, 0, 0, ?_, U.zero_mem, V.zero_mem⟩
    have e : Sum.elim (0 : a.source.forgotten.α → ℂ)
        (Sum.elim (0 : Request h d → ℂ) (0 : Coeff h d R → ℂ)) = 0 := by
      funext i
      rcases i with i | i | i <;> rfl
    rw [Basis.movingVector, e, Matrix.mulVec_zero]
  add_mem' := by
    rintro _ _ ⟨z, P, D, rfl, hp, hd⟩ ⟨w, Q, G, rfl, hq, hg⟩
    refine ⟨z + w, P + Q, D + G, ?_, U.add_mem hp hq, V.add_mem hd hg⟩
    simp only [Basis.movingVector, ← Matrix.mulVec_add]
    congr 1
    funext i
    rcases i with i | i | i <;> rfl
  smul_mem' := by
    rintro t _ ⟨z, P, D, rfl, hp, hd⟩
    refine ⟨t • z, t • P, t • D, ?_, U.smul_mem t hp, V.smul_mem t hd⟩
    simp only [Basis.movingVector, ← Matrix.mulVec_smul]
    congr 1
    funext i
    rcases i with i | i | i <;> rfl

private theorem movingStage_mono {U U' : Submodule ℂ (Request h d → ℂ)}
    {V V' : Submodule ℂ (Coeff h d R → ℂ)} (hu : U ≤ U') (hv : V ≤ V') :
    a.movingStage U V ≤ a.movingStage U' V' := by
  rintro _ ⟨z, P, D, rfl, hp, hd⟩
  exact ⟨z, P, D, rfl, hu hp, hv hd⟩

private theorem movingStage_slice (mode : Preliminary) :
    (a.movingStage (mode.polySpace h d) ⊤ : Set (W.α → ℂ)) = a.movingSlice mode := by
  ext v
  constructor
  · rintro ⟨z, P, D, rfl, hp, _⟩
    exact ⟨z, P, D, rfl, hp⟩
  · rintro ⟨z, P, D, rfl, hp⟩
    exact ⟨z, P, D, rfl, hp, Submodule.mem_top⟩

private theorem movingStage_kernel :
    (a.movingStage ⊥ ⊥ : Set (W.α → ℂ)) =
      Set.range fun z => a.basis.movingVector z 0 0 := by
  ext v
  constructor
  · rintro ⟨z, P, D, rfl, hp, hd⟩
    rw [Submodule.mem_bot] at hp hd
    exact ⟨z, by rw [hp, hd]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, 0, 0, rfl, Submodule.zero_mem _, Submodule.zero_mem _⟩

/-- The full graph, the constant fibre, the zero fibre and the forgotten kernel. -/
def movingChain : Tape ℂ W.α := fun k =>
  if k ≤ 0 then ⊤ else if 4 < k then ⊥ else
    a.movingStage (if k ≤ 1 then ⊤ else if k ≤ 2 then Preliminary.polySpace h d .constant else ⊥)
      (if k ≤ 3 then ⊤ else ⊥)

theorem movingChain_finite : OAI.NumberTheory.PadicHodge.FiniteFiltration a.movingChain where
  anti := by
    intro i j hij
    unfold movingChain
    by_cases hi : i ≤ 0
    · rw [if_pos hi]; exact le_top
    rw [if_neg (show ¬ j ≤ 0 by omega), if_neg hi]
    by_cases hj : 4 < j
    · rw [if_pos hj]; exact bot_le
    rw [if_neg hj, if_neg (show ¬ 4 < i by omega)]
    apply movingStage_mono
    · split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | omega
    · split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | omega
  high := ⟨5, rfl⟩
  low := ⟨0, rfl⟩

theorem movingChain_one : (a.movingChain 1 : Set (W.α → ℂ)) = a.movingSlice .full :=
  a.movingStage_slice .full

theorem movingChain_two : (a.movingChain 2 : Set (W.α → ℂ)) = a.movingSlice .constant :=
  a.movingStage_slice .constant

theorem movingChain_three : (a.movingChain 3 : Set (W.α → ℂ)) = a.movingSlice .zero :=
  a.movingStage_slice .zero

theorem movingChain_four : (a.movingChain 4 : Set (W.α → ℂ)) =
    Set.range fun z => a.basis.movingVector z 0 0 :=
  a.movingStage_kernel

/-- Reading the four nontrivial levels gives exactly the required adapted subsets. -/
theorem movingAdapted_of_shows {M : BlockFrame W.α} {e : W.α → ℤ}
    (hG : Shows a.movingChain e M.mat) : a.MovingAdapted M := by
  constructor
  · rw [← a.movingChain_four]
    exact Shows.adapted hG 4
  · intro mode hm
    cases mode with
    | full => rw [← a.movingChain_one]; exact Shows.adapted hG 1
    | constant => rw [← a.movingChain_two]; exact Shows.adapted hG 2
    | zero => rw [← a.movingChain_three]; exact Shows.adapted hG 3
    | scalar => exact (hm rfl).elim

/-- Exact simultaneous adaptation at one lift. This existence assertion
does not supply a uniform estimate as the lift varies. -/
theorem exists_movingAdapted (F : BlockFrame W.α) :
    ∃ M : BlockFrame W.α, M.tape = F.tape ∧ a.MovingAdapted M := by
  obtain ⟨d₀, e, B, hF, hG⟩ := FlagTests.shows_two F.shows.finite a.movingChain_finite
  refine ⟨⟨d₀, B, hF.unit⟩, hF.eq, ?_⟩
  exact a.movingAdapted_of_shows hG

namespace MovingAdapted

variable {a} {M : BlockFrame W.α} (ha : a.MovingAdapted M)

/-- The projection to the allowed moving space along the other basis columns. -/
def allowedProj : Matrix W.α W.α ℂ :=
  coordProj M.mat (ha.rows .full (by intro e; cases e)).choose

theorem allowedProj_mem (v : W.α → ℂ) :
    ha.allowedProj *ᵥ v ∈ a.movingSlice .full :=
  coordProj_range (ha.rows .full (by intro e; cases e)).choose_spec v

theorem allowedProj_fix (z : a.source.forgotten.α → ℂ) (P : Request h d → ℂ)
    (D : Coeff h d R → ℂ) :
    ha.allowedProj *ᵥ a.basis.movingVector z P D = a.basis.movingVector z P D :=
  coordProj_fix M.unit (ha.rows .full (by intro e; cases e)).choose_spec
    ⟨z, P, D, rfl, Submodule.mem_top⟩

theorem allowedProj_step {k : ℤ} {v : W.α → ℂ} (hv : v ∈ M.tape k) :
    ha.allowedProj *ᵥ v ∈ M.tape k := by
  obtain ⟨J, hJ⟩ := Shows.adapted M.shows k
  exact coordProj_mem M.unit hJ (ha.rows .full (by intro e; cases e)).choose hv

/-- Read D only after projecting to the adapted columns in the moving graph. -/
def copyMatrix : Matrix (Coeff h d R) W.α ℂ :=
  (a.basis.project.map (Int.cast : ℤ → ℂ) * ha.allowedProj).submatrix
    (fun i => .inr (.inr i)) id

private theorem copyMatrix_apply (v : W.α → ℂ) (i : Coeff h d R) :
    (ha.copyMatrix *ᵥ v) i =
      (a.basis.project.map (Int.cast : ℤ → ℂ) *ᵥ (ha.allowedProj *ᵥ v)) (.inr (.inr i)) := by
  rw [Matrix.mulVec_mulVec]
  rfl

theorem copyMatrix_vector (z : a.source.forgotten.α → ℂ) (P : Request h d → ℂ)
    (D : Coeff h d R → ℂ) :
    ha.copyMatrix *ᵥ a.basis.movingVector z P D = D := by
  funext i
  rw [copyMatrix_apply, allowedProj_fix, a.basis.project_movingVector, Sum.elim_inr, Sum.elim_inr]

theorem copyMatrix_read (v : W.α → ℂ) :
    ∃ z P, ha.allowedProj *ᵥ v = a.basis.movingVector z P (ha.copyMatrix *ᵥ v) := by
  obtain ⟨z, P, D, hv, _⟩ := ha.allowedProj_mem v
  have e : ha.copyMatrix *ᵥ v = D := by
    funext i
    rw [copyMatrix_apply, hv, a.basis.project_movingVector, Sum.elim_inr, Sum.elim_inr]
  exact ⟨z, P, by rw [e, hv]⟩

variable {I X O : FI} {H : Ranks.Hodge h d R}
    {A : HodgeData (systems W h d R I X O).shape H} {arc : Bool}
    {p : Location A arc} {E : Extension p} {Q : BlockBases (systems W h d R I X O)}

theorem copyMatrix_active (q : Q.Readings a E) (hM : M.tape = Q.moving.tape)
    (k : ℤ) (v : W.α → ℂ) (hv : v ∈ M.tape k) : E.copyStep k (ha.copyMatrix *ᵥ v) := by
  obtain ⟨z, P, hz⟩ := ha.copyMatrix_read v
  exact E.movingActive_copyStep ((q.active k P (ha.copyMatrix *ᵥ v)).mp
    ⟨z, by rw [← hM, ← hz]; exact ha.allowedProj_step hv⟩)

theorem copyMatrix_dormant (q : Q.Readings a E) (hM : M.tape = Q.dormantMoving.tape)
    (k : ℤ) (v : W.α → ℂ) (hv : v ∈ M.tape k) : E.copyStep k (ha.copyMatrix *ᵥ v) := by
  obtain ⟨z, P, hz⟩ := ha.copyMatrix_read v
  exact ((q.dormant k P (ha.copyMatrix *ᵥ v)).mp
    ⟨z, by rw [← hM, ← hz]; exact ha.allowedProj_step hv⟩).2

/-- A bound for the D extractor in terms of the fixed integral retraction
and the simultaneous moving frame and its inverse. -/
theorem copyMatrix_entry_le {B : ℝ} (hB : 0 ≤ B) (hb : M.Bounded B)
    (i : Coeff h d R) (j : W.α) :
    ‖ha.copyMatrix i j‖ ≤ entrySum (a.basis.project.map (Int.cast : ℤ → ℂ)) *
      ((Fintype.card W.α * (Fintype.card W.α * B)) * Fintype.card W.α *
        (Fintype.card W.α * (Fintype.card W.α * B))) := by
  let P := a.basis.project.map (Int.cast : ℤ → ℂ)
  have h₁ := entrySum_le (A := M.mat) (fun i j => (hb i j).1)
  have h₂ := entrySum_le (A := M.mat⁻¹) (fun i j => (hb i j).2)
  have hπ : entrySum ha.allowedProj ≤ entrySum M.mat * Fintype.card W.α * entrySum M.mat⁻¹ :=
    entrySum_coordProj_le _
  refine (norm_le_entrySum (P * ha.allowedProj) (.inr (.inr i)) j).trans ?_
  refine (entrySum_mul _ _).trans (mul_le_mul_of_nonneg_left (hπ.trans ?_) (entrySum_nonneg P))
  exact mul_le_mul (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _)) h₂
    (entrySum_nonneg _) (by positivity)

end MovingAdapted
end SectionConjecture.LogBound.JointPlan.Centres.WireSide
