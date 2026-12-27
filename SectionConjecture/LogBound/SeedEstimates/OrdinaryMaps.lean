import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.FlagSystems
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CommonSpread

/-!
# Ordinary objects and their structural maps

Step 4 of #2721, trperiod 1129–1155. The arrows keep the same rational
matrix over all marks of a common refinement. We use ordinary panels,
including arbitrary plain quotients, and assume directedness for this
chosen family of desks only.

The common-refinement argument adapts the approach of openai/math,
lean/OAI/NumberTheory/Transcendence/PeriodBounds/MarkedSystems/CommonSpread.lean
at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). Here the objects
carry no geometric presentations. Sum and tensor use the chosen desk,
and comparisons with a fixed desk work in both directions.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Matrix MatrixApprox Filter
open scoped Kronecker

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {I J : Type} [DecidableEq I] [Fintype I]
  [DecidableEq J] [Fintype J]

/-- The same data as a slot without an extra geometric presentation of
every cokernel. All three realizations are retained in the panel. -/
structure Object (P : Desk K → Prop) (I : Type) [DecidableEq I] [Fintype I] where
  D : Subtype P
  P : Panel 2 D.1 I

def Object.atDesk (X : Object P I) {E : Subtype P} (h : X.D ≤ E) : Panel 2 E.1 I :=
  X.P.pull (Desk.arrow (show X.D.1 ≤ E.1 from h))

/-- Both matrices of the same map, including the agreement at every mark,
come from one panel morphism. Only its generic de Rham matrix indexes Map. -/
def Object.Map (X : Object P I) (Y : Object P J) (M : Matrix J I K) : Prop :=
  ∃ (D : Subtype P) (a : X.D ≤ D) (b : Y.D ≤ D) (f : (X.atDesk a).Map (Y.atDesk b)),
    f.dR.map D.1.val = M

/-- Choose the spread once for the two ordered summands. -/
def Object.plus [IsDirectedOrder (Subtype P)] (X : Object P I) (Y : Object P J) :
    Object P (I ⊕ J) :=
  let h := exists_ge_ge X.D Y.D
  ⟨h.choose, (X.atDesk h.choose_spec.1).sum (Y.atDesk h.choose_spec.2)⟩

namespace Object

variable {L T : Type} [DecidableEq L] [Fintype L] [DecidableEq T] [Fintype T]
    {X : Object P I} {Y : Object P J} {Z : Object P L} {W : Object P T}
    {D E : Subtype P} {M : Matrix J I K}

@[simp] theorem atDesk_refl (X : Object P I) : X.atDesk (le_refl X.D) = X.P := by
  simp [atDesk]

theorem atDesk_trans (X : Object P I) (h : X.D ≤ D) (k : D ≤ E) :
    X.atDesk (h.trans k) = (X.atDesk h).pull (Desk.arrow (show D.1 ≤ E.1 from k)) := by
  rw [atDesk, Desk.arrow_trans (show X.D.1 ≤ D.1 from h) (show D.1 ≤ E.1 from k), Panel.pull_comp]
  rfl

/-- An actual panel morphism on the specified desk. -/
def MapOn (X : Object P I) (Y : Object P J) (M : Matrix J I K) (D : Subtype P) : Prop :=
  ∃ (a : X.D ≤ D) (b : Y.D ≤ D) (u : (X.atDesk a).Map (Y.atDesk b)), u.dR.map D.1.val = M

theorem MapOn.mono (h : X.MapOn Y M D) (k : D ≤ E) : X.MapOn Y M E := by
  obtain ⟨a, b, u, e⟩ := h
  refine ⟨a.trans k, b.trans k, ?_⟩
  rw [X.atDesk_trans a k, Y.atDesk_trans b k]
  have j : D.1 ≤ E.1 := k
  exact ⟨u.pull (Desk.arrow j), (Desk.val_matrix j u.dR).trans e⟩

theorem Map.eventually (h : X.Map Y M) : ∀ᶠ D in atTop, X.MapOn Y M D := by
  obtain ⟨D, u⟩ := h
  exact (eventually_ge_atTop D).mono fun _ k => MapOn.mono u k

theorem map_of_panel {A : Panel 2 D.1 I} {Q : Panel 2 D.1 J} (u : A.Map Q) :
    (⟨D, A⟩ : Object P I).Map ⟨D, Q⟩ (u.dR.map D.1.val) := by
  refine ⟨D, le_rfl, le_rfl, ?_⟩
  rw [atDesk_refl, atDesk_refl]
  exact ⟨u, rfl⟩

theorem map_id (X : Object P I) : X.Map X 1 :=
  ⟨X.D, le_rfl, le_rfl, .id _, by simp⟩

/-- Equality of the two panels after pullback compares both ways with
the identity matrix in the original coordinates. -/
theorem map_of_eq {Y : Object P I} (a : X.D ≤ D) (b : Y.D ≤ D)
    (e : X.atDesk a = Y.atDesk b) : X.Map Y 1 ∧ Y.Map X 1 := by
  refine ⟨⟨D, a, b, ?_⟩, ⟨D, b, a, ?_⟩⟩ <;> rw [e] <;> exact ⟨.id _, by simp⟩

theorem map_atDesk (X : Object P I) (a : X.D ≤ D) :
    X.Map ⟨D, X.atDesk a⟩ 1 ∧ (⟨D, X.atDesk a⟩ : Object P I).Map X 1 :=
  map_of_eq a le_rfl (atDesk_refl (⟨D, X.atDesk a⟩ : Object P I)).symm

/-- The initial desk selects a representative for the tensor unit. -/
def unit (D : Subtype P) : Object P Unit := ⟨D, Panel.tate 2 D.1 0⟩

def dual (X : Object P I) : Object P I := ⟨X.D, X.P.dual⟩

theorem atDesk_unit (a : D ≤ E) :
    (unit D).atDesk a = Panel.tate 2 E.1 0 :=
  Panel.pull_powers _

theorem atDesk_dual (X : Object P I) (a : X.D ≤ D) :
    X.dual.atDesk a = (X.atDesk a).dual :=
  Panel.pull_dual _ _

theorem map_dual (h : X.Map Y M) : Y.dual.Map X.dual Mᵀ := by
  obtain ⟨D, a, b, p, e⟩ := h
  refine ⟨D, b, a, ?_⟩
  rw [atDesk_dual, atDesk_dual, ← e]
  exact ⟨p.dual, rfl⟩

theorem dual_on (D : Subtype P) (A : Panel 2 D.1 I) :
    (⟨D, A⟩ : Object P I).dual.Map ⟨D, A.dual⟩ 1 ∧
      (⟨D, A.dual⟩ : Object P I).Map (⟨D, A⟩ : Object P I).dual 1 :=
  ⟨map_id _, map_id _⟩

variable [IsDirectedOrder (Subtype P)]

theorem map_of_eventually (h : ∀ᶠ D in atTop, X.MapOn Y M D) : X.Map Y M := by
  have : Nonempty (Subtype P) := ⟨X.D⟩
  exact h.exists

theorem map_comp {N : Matrix L J K} (g : Y.Map Z N) (f : X.Map Y M) :
    X.Map Z (N * M) := by
  apply map_of_eventually
  filter_upwards [f.eventually, g.eventually] with D u v
  obtain ⟨a, b, p, hp⟩ := u
  obtain ⟨_, c, q, hq⟩ := v
  refine ⟨a, c, q.comp p, ?_⟩
  rw [Panel.Map.comp_dR, Matrix.map_mul, hp, hq]

theorem map_sub {N : Matrix J I K} (f : X.Map Y M) (g : X.Map Y N) :
    X.Map Y (M - N) := by
  apply map_of_eventually
  filter_upwards [f.eventually, g.eventually] with D u v
  obtain ⟨a, b, p, hp⟩ := u
  obtain ⟨_, _, q, hq⟩ := v
  refine ⟨a, b, p + -q, ?_⟩
  rw [Panel.Map.add_dR, Panel.Map.neg_dR, map_plus, map_minus, hp, hq, sub_eq_add_neg]

variable (X Y)

/-- Both ordered binary operations use the same choice of common desk. -/
theorem plus_left : X.D ≤ (X.plus Y).D := (exists_ge_ge X.D Y.D).choose_spec.1

theorem plus_right : Y.D ≤ (X.plus Y).D := (exists_ge_ge X.D Y.D).choose_spec.2

def tensor : Object P (I × J) :=
  ⟨(X.plus Y).D, (X.atDesk (X.plus_left Y)).tensor (Y.atDesk (X.plus_right Y))⟩

theorem tensor_left : X.D ≤ (X.tensor Y).D := X.plus_left Y

theorem tensor_right : Y.D ≤ (X.tensor Y).D := X.plus_right Y

theorem atDesk_plus (a : X.D ≤ D) (b : Y.D ≤ D) (c : (X.plus Y).D ≤ D) :
    (X.plus Y).atDesk c = (X.atDesk a).sum (Y.atDesk b) := by
  rw [X.atDesk_trans (X.plus_left Y) c, Y.atDesk_trans (X.plus_right Y) c]
  exact Panel.pull_sum _ _ _

theorem atDesk_tensor (a : X.D ≤ D) (b : Y.D ≤ D) (c : (X.tensor Y).D ≤ D) :
    (X.tensor Y).atDesk c = (X.atDesk a).tensor (Y.atDesk b) := by
  rw [X.atDesk_trans (X.tensor_left Y) c, Y.atDesk_trans (X.tensor_right Y) c]
  exact Panel.pull_tensor _ _ _

theorem map_fst : (X.plus Y).Map X (matFst I J K) := by
  refine ⟨(X.plus Y).D, le_rfl, X.plus_left Y, ?_⟩
  rw [atDesk_refl]
  exact ⟨.fst _ _, map_matFst _⟩

theorem map_snd : (X.plus Y).Map Y (matSnd I J K) := by
  refine ⟨(X.plus Y).D, le_rfl, X.plus_right Y, ?_⟩
  rw [atDesk_refl]
  exact ⟨.snd _ _, map_matSnd _⟩

theorem map_inl : X.Map (X.plus Y) (matInl I J K) := by
  refine ⟨(X.plus Y).D, X.plus_left Y, le_rfl, ?_⟩
  rw [atDesk_refl]
  exact ⟨.inl _ _, map_matInl _⟩

theorem map_inr : Y.Map (X.plus Y) (matInr I J K) := by
  refine ⟨(X.plus Y).D, X.plus_right Y, le_rfl, ?_⟩
  rw [atDesk_refl]
  exact ⟨.inr _ _, map_matInr _⟩

variable {X Y}

theorem map_tensor {N : Matrix T L K} (f : X.Map Y M) (g : Z.Map W N) :
    (X.tensor Z).Map (Y.tensor W) (M ⊗ₖ N) := by
  apply map_of_eventually
  filter_upwards [f.eventually, g.eventually, eventually_ge_atTop (X.tensor Z).D,
      eventually_ge_atTop (Y.tensor W).D] with D u v i j
  obtain ⟨a, b, p, hp⟩ := u
  obtain ⟨c, d, q, hq⟩ := v
  refine ⟨i, j, ?_⟩
  rw [atDesk_tensor X Z a c, atDesk_tensor Y W b d, ← hp, ← hq]
  exact ⟨p.tensor q, map_kron D.1.val _ _⟩

theorem map_tens (Z : Object P L) (f : X.Map Y M) :
    (X.tensor Z).Map (Y.tensor Z) (M ⊗ₖ 1) :=
  map_tensor f (map_id Z)

/-- Chosen representatives and their fixed-desk counterparts are
compared by the identity matrix in both directions. -/
theorem unit_on (D₀ D : Subtype P) :
    (unit D₀).Map ⟨D, Panel.tate 2 D.1 0⟩ 1 ∧
      (⟨D, Panel.tate 2 D.1 0⟩ : Object P Unit).Map (unit D₀) 1 := by
  obtain ⟨E, a, b⟩ := exists_ge_ge D₀ D
  change (unit D₀).Map (unit D) 1 ∧ (unit D).Map (unit D₀) 1
  exact map_of_eq a b ((atDesk_unit a).trans (atDesk_unit b).symm)

theorem plus_on (D : Subtype P) (A : Panel 2 D.1 I) (B : Panel 2 D.1 J) :
    let X : Object P I := ⟨D, A⟩
    let Y : Object P J := ⟨D, B⟩
    let Z : Object P (I ⊕ J) := ⟨D, A.sum B⟩
    (X.plus Y).Map Z 1 ∧ Z.Map (X.plus Y) 1 := by
  intro X Y Z
  apply map_of_eq le_rfl (X.plus_left Y)
  exact X.atDesk_plus Y (X.plus_left Y) (X.plus_right Y) le_rfl

theorem tensor_on (D : Subtype P) (A : Panel 2 D.1 I) (B : Panel 2 D.1 J) :
    let X : Object P I := ⟨D, A⟩
    let Y : Object P J := ⟨D, B⟩
    let Z : Object P (I × J) := ⟨D, A.tensor B⟩
    (X.tensor Y).Map Z 1 ∧ Z.Map (X.tensor Y) 1 := by
  intro X Y Z
  apply map_of_eq le_rfl (X.tensor_left Y)
  exact X.atDesk_tensor Y (X.tensor_left Y) (X.tensor_right Y) le_rfl

theorem map_unitor (D : Subtype P) (X : Object P I) :
    ((unit D).tensor X).Map X (basisMap K (Equiv.punitProd I)) := by
  have a : D ≤ ((unit D).tensor X).D := (unit D).tensor_left X
  let b := (unit D).tensor_right X
  refine ⟨((unit D).tensor X).D, le_rfl, b, ?_⟩
  rw [(unit D).atDesk_tensor X a b, atDesk_unit a]
  exact ⟨(Panel.ReindexedSystem.unit _).map, by rw [Panel.ReindexedSystem.map_dR, basisMap_map]⟩

/-- Evaluation in all three realizations uses the contraction matrix. -/
private def evaluation {H : Hall} (A : Panel 2 H I) :
    (A.tensor A.dual).Map (Panel.tate 2 H 0) where
  β := matEv I ℚ
  dR := matEv I H.A
  ar _ _ _ := by
    symm
    simp only [Panel.tensor_toRail, Panel.dual_toRail, Panel.tate, Panel.powers_toRail,
      HodgeSystem.tensor_toArithmeticSystem, HodgeSystem.dual_toArithmeticSystem,
      HodgeSystem.powers_toRod, ArithmeticSystem.tensor_tr, ArithmeticSystem.dual_tr,
      ArithmeticSystem.powers_tr, zpow_zero, map_one, Units.val_one, Matrix.one_mul,
      map_matEv, matEv_mul_iff]
  morph _ := isHom_of_intertwine _ (fun t => by
    simp only [Panel.tensor_toRail, Panel.dual_toRail, Panel.tate, Panel.powers_toRail,
      HodgeSystem.tensor_fiber, HodgeSystem.dual_fiber, HodgeSystem.powers_fiber,
      MHS.tens_action, MHS.dual_action, neg_zero, map_matEv]
    rw [show MHS.step Unit 0 = MHS.unit from rfl, MHS.unit_action, Units.val_one,
      Matrix.one_mul, matEv_mul_iff])
  comm _ := by
    symm
    simp only [Panel.tensor_P, Panel.dual_P, Panel.tate, Panel.powers_P, neg_zero,
      zpow_zero, map_one, Units.val_one, Matrix.one_mul, map_matEv, matEv_mul_iff]

theorem map_ev (D : Subtype P) (X : Object P I) :
    (X.tensor X.dual).Map (unit D) (matEv I K) := by
  obtain ⟨E, a, b⟩ := exists_ge_ge (X.tensor X.dual).D D
  have i := (X.tensor_left X.dual).trans a
  refine ⟨E, a, b, ?_⟩
  rw [X.atDesk_tensor X.dual i i, atDesk_dual, atDesk_unit]
  exact ⟨evaluation (X.atDesk i), map_matEv _⟩

end Object

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
