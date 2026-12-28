import SectionConjecture.LogBound.SeedEstimates.CentralRead

/-!
# The central relation follows both arithmetic markings

For #2721 and trmark 7–31. On every route of the common desk the
ordered input and the final target preserve the same rational relation
over the dyadic field. In particular no equivariance away from the
restricted inputs is required of a chosen left inverse.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Function

namespace RationalRead

variable {W Z I J : Type} [Fintype W] [Fintype Z] [Fintype I] [Fintype J]
    [DecidableEq W] [DecidableEq Z] [DecidableEq I] [DecidableEq J]
    {L : Type} [Field L] [CharZero L]

/-- Preservation of the relation only on the restricted space. -/
def Along (a : RationalRead W I) (A : GL W L) (B : GL I L) : Prop :=
  ∀ x y, a.Reads x y → a.Reads (A.val *ᵥ x) (B.val *ᵥ y)

variable {a : RationalRead W I} {A : GL W L} {B : GL I L}

theorem Along.join {b : RationalRead Z J} {C : GL Z L} {D : GL J L}
    (l : a.Along A B) (r : b.Along C D) :
    (a.join b).Along (glSum (A, C)) (glSum (B, D)) := by
  intro x y e
  rw [reads_join] at e
  rw [reads_join, glSum_val, glSum_val, fromBlocks_mulVec, fromBlocks_mulVec]
  simp only [zero_mulVec, add_zero, zero_add]
  exact ⟨l _ _ e.1, r _ _ e.2⟩

theorem Along.after {C : GL J L} (f : Matrix J I ℚ)
    (sq : C.val * f.map (algebraMap ℚ L) = f.map (algebraMap ℚ L) * B.val)
    (l : a.Along A B) : (a.after f).Along A C := by
  intro x y e
  obtain ⟨z, ez, rfl⟩ := (a.reads_after _ _ _).mp e
  apply (a.reads_after _ _ _).mpr
  refine ⟨_, l _ _ ez, ?_⟩
  rw [mulVec_mulVec, mulVec_mulVec, sq]

theorem Along.before {C : GL J L} (f : Matrix I J ℚ) (g : Matrix J I ℚ)
    (hg : g * f = 1)
    (sq : B.val * f.map (algebraMap ℚ L) = f.map (algebraMap ℚ L) * C.val)
    (l : a.Along A B) : (a.before f g).Along A C := by
  intro x y e
  rw [reads_before _ _ _ hg] at e ⊢
  rw [mulVec_mulVec, ← sq, ← mulVec_mulVec]
  exact l _ _ e

omit [DecidableEq W] [DecidableEq I] [Fintype I] in
theorem cast_reads (a : RationalRead W I) (x : W → ℚ) (y : I → ℚ) :
    a.Reads ((algebraMap ℚ L) ∘ x) ((algebraMap ℚ L) ∘ y) ↔ a.Reads x y := by
  let σ := algebraMap ℚ L
  have e {U : Type} (M : Matrix U W ℚ) :
      M.map σ *ᵥ (σ ∘ x) = σ ∘ (M *ᵥ x) := funext fun i => (σ.map_mulVec M x i).symm
  change (a.test.map σ *ᵥ (σ ∘ x) = 0 ∧ a.out.map σ *ᵥ (σ ∘ x) = σ ∘ y) ↔ _
  have zero : (0 : a.rows → L) = σ ∘ (0 : a.rows → ℚ) := by ext; simp
  rw [e, e, zero, σ.injective.comp_left.eq_iff, σ.injective.comp_left.eq_iff,
    RationalRead.rational]
  exact ⟨fun ⟨l, r⟩ => ⟨l, r⟩, fun ⟨l, r⟩ => ⟨l, r⟩⟩

end RationalRead

attribute [local instance] Clarity.holds

namespace CentralPlan

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {I : Type} [DecidableEq I] [Fintype I]
    {X : Panel 2 D.1 I} {F : ModuleFlag K I} {s : LivePlan ok D}

/-- Choose the ordered panel by recursion, to retain the action on all
routes in addition to its comparison at each embedding and return. -/
def source (h : CentralPlan ok D X F s) : Panel 2 D.1 s.root.n := by
  induction h with
  | sp X => exact X
  | plus _ _ l r => exact l.sum r
  | map _ _ _ ih | comap _ _ _ ih => exact ih

theorem shot (h : CentralPlan ok D X F s) (p : EmbeddingReturn D.1) :
    s.root.shot p = p.shot h.source := by
  induction h with
  | sp => rfl
  | plus l r hl hr =>
    exact (congrArg₂ PointComparison.sum hl hr).trans (p.shot_sum l.source r.source).symm
  | map _ _ _ ih | comap _ _ _ ih => exact ih

theorem along (h : CentralPlan ok D X F s) (v w : D.1.Mark)
    (r : D.1.Route (D.1.loc v) (D.1.loc w)) :
    h.read.Along (h.source.tr v w r) (X.tr v w r) := by
  induction h with
  | sp =>
    intro x y e
    obtain rfl := (RationalRead.reads_start _ _).mp e
    exact (RationalRead.reads_start _ _).mpr rfl
  | plus _ _ l u => exact l.join u
  | map f _ _ ih => exact ih.after f.β (f.ar v w r)
  | comap f mono _ ih =>
    have inj : Injective f.β.mulVec := (f.dR_inj D.1.val).mpr mono
    exact ih.before f.β _ (minj_iff_leftInverse.mp inj).choose_spec (f.ar v w r)

/-- The arithmetic comparison is an equivalence on the graph of the readout,
including when the restriction is proper or the output has a kernel. -/
theorem route (h : CentralPlan ok D X F s) (v w : D.1.Mark)
    (r : D.1.Route (D.1.loc v) (D.1.loc w)) (x : s.root.n.α → ℚ_[2]) (y : I → ℚ_[2]) :
    h.read.Reads ((h.source.tr v w r).val *ᵥ x) ((X.tr v w r).val *ᵥ y) ↔
      h.read.Reads x y := by
  refine ⟨fun e => ?_, h.along v w r x y⟩
  have back := h.along w v r.symm _ _ e
  rwa [ArithmeticSystem.tr_symm, ArithmeticSystem.tr_symm,
    gl_inv_mulVec_cancel, gl_inv_mulVec_cancel] at back

/-- Both components here are the actual point-comparison transports.
The rational equations and their order are independent of p. -/
theorem at_return (h : CentralPlan ok D X F s) (p : EmbeddingReturn D.1)
    (x : s.root.n.α → ℚ_[2]) (y : I → ℚ_[2]) :
    h.read.Reads ((s.root.shot p).tr.val *ᵥ x) ((p.shot X).tr.val *ᵥ y) ↔
      h.read.Reads x y := by
  rw [h.shot p]
  exact h.route p.x p.y p.route x y
/-- On an overlap, specialize the arithmetic comparison to the actual
change of rational Betti markings given by the original systems. -/
theorem change (h : CentralPlan ok D X F s) (v w : D.1.Mark) (e : D.1.loc v = D.1.loc w)
    (x : s.root.n.α → ℚ) (y : I → ℚ) :
    h.read.Reads ((h.source.shift v w e).val *ᵥ x) ((X.shift v w e).val *ᵥ y) ↔
      h.read.Reads x y := by
  let σ := algebraMap ℚ ℚ_[2]
  have step {J : Type} [Fintype J] [DecidableEq J] (g : GL J ℚ) (z : J → ℚ) :
      (GeneralLinearGroup.map σ g).val *ᵥ (σ ∘ z) = σ ∘ (g.val *ᵥ z) :=
    funext fun j => (σ.map_mulVec g.val z j).symm
  have hr := h.route v w (D.1.dock e) (σ ∘ x) (σ ∘ y)
  rw [ArithmeticSystem.tr_dock, ArithmeticSystem.tr_dock, step, step,
    h.read.cast_reads (L := ℚ_[2]), h.read.cast_reads (L := ℚ_[2])] at hr
  exact hr

end CentralPlan
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
