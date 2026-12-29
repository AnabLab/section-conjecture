import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.UniformBounds
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.Closure
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.Criterion

/-!
# The flag category of the generation step (`lem:gen` (b), #2721)

The generation step of `lem:gen` (trperiod 1129–1156) asks for the jet flag (14.4) on `V ⊕ D`
as the output of a fixed finite diagram of seeds, specializations, sums and subquotients. We take
OAI's flag category at a scale, `(gaugeExponent S c).arena`, whose predicates `LR` and `CR` are
the inductive realizations `LReal` and `CReal` of `mill S`: every derivation is a finite tree.

* `seedCategory`, `seedCategory_lr_iff`, `seedCategory_cr_iff`: the category and its finite
  witnesses.
* `creal_of_pinned`: for a pinned object, every good Griffiths-transverse flag (such as (14.4))
  is a specialization (OAI's `FlagCategory.generates`).
* `Central`, `exists_central_of_creal`: the normal form of a `CReal` tree. It is one Laurent
  realization `Y` on a still family `Z`, specialized, followed by a chain of restrictions and
  quotients by good maps. The realization fields of the moving disk come from `(Z, Y)`; the
  chain cannot be removed in general, since specialization does not commute with restriction.
* `rich_of_kummer`: scalar graphs from a Kummer realization with nilpotent residue.
-/

namespace SectionConjecture.LogBound.SeedCategory

open OAI.AlgebraicGeometry.ZilberPink
open FlagGeneration FlagRealization Availability Transport Nonstandard
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags Matrix
open scoped LaurentSeries

section Flags

variable {K : Type} [Field K]
variable {m n m' n' : Type}

/-- The image of a sum of flags under a block-diagonal matrix. -/
lemma plus_map_fromBlocks [Fintype m] [Fintype n] (F : ModuleFlag K m) (G : ModuleFlag K n)
    (f : Matrix m' m K) (g : Matrix n' n K) :
    (F.plus G).map (fromBlocks f 0 0 g) = (F.map f).plus (G.map g) := by
  funext i
  ext v
  simp only [ModuleFlag.map, ModuleFlag.mem_plus, Submodule.mem_map, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨w, ⟨hl, hr⟩, rfl⟩
    refine ⟨⟨_, hl, ?_⟩, ⟨_, hr, ?_⟩⟩ <;> funext x <;> simp [fromBlocks_mulVec]
  · rintro ⟨⟨a, ha, ea⟩, ⟨b, hb, eb⟩⟩
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, ?_⟩
    funext x
    cases x with
    | inl x => simpa [fromBlocks_mulVec] using congrFun ea x
    | inr x => simpa [fromBlocks_mulVec] using congrFun eb x

/-- The preimage of a sum of flags under a block-diagonal matrix. -/
lemma plus_comap_fromBlocks [Fintype m] [Fintype n] (F : ModuleFlag K m') (G : ModuleFlag K n')
    (f : Matrix m' m K) (g : Matrix n' n K) :
    (F.plus G).comap (fromBlocks f 0 0 g) = (F.comap f).plus (G.comap g) := by
  funext i
  ext v
  simp only [ModuleFlag.comap, ModuleFlag.mem_plus, Submodule.mem_comap, Matrix.mulVecLin_apply]
  have hl : (fromBlocks f 0 0 g *ᵥ v) ∘ Sum.inl = f *ᵥ (v ∘ Sum.inl) := by
    funext x; simp [fromBlocks_mulVec]
  have hr : (fromBlocks f 0 0 g *ᵥ v) ∘ Sum.inr = g *ᵥ (v ∘ Sum.inr) := by
    funext x; simp [fromBlocks_mulVec]
  rw [hl, hr]

/-- A block-diagonal matrix of surjections is surjective. -/
lemma surjective_fromBlocks [Fintype m] [Fintype n] {f : Matrix m' m K} {g : Matrix n' n K}
    (hf : Function.Surjective f.mulVec) (hg : Function.Surjective g.mulVec) :
    Function.Surjective (fromBlocks f 0 0 g).mulVec := by
  intro v
  obtain ⟨a, ha⟩ := hf (v ∘ Sum.inl)
  obtain ⟨b, hb⟩ := hg (v ∘ Sum.inr)
  refine ⟨Sum.elim a b, ?_⟩
  funext x
  cases x with
  | inl x => simpa [fromBlocks_mulVec] using congrFun ha x
  | inr x => simpa [fromBlocks_mulVec] using congrFun hb x

/-- A block-diagonal matrix of injections is injective. -/
lemma injective_fromBlocks [Fintype m] [Fintype n] {f : Matrix m' m K} {g : Matrix n' n K}
    (hf : Function.Injective f.mulVec) (hg : Function.Injective g.mulVec) :
    Function.Injective (fromBlocks f 0 0 g).mulVec := by
  intro v w e
  have el : f *ᵥ (v ∘ Sum.inl) = f *ᵥ (w ∘ Sum.inl) := by
    funext x; simpa [fromBlocks_mulVec] using congrFun e (Sum.inl x)
  have er : g *ᵥ (v ∘ Sum.inr) = g *ᵥ (w ∘ Sum.inr) := by
    funext x; simpa [fromBlocks_mulVec] using congrFun e (Sum.inr x)
  funext x
  cases x with
  | inl x => exact congrFun (hf el) x
  | inr x => exact congrFun (hg er) x

/-- Specialization commutes with sums. -/
lemma sp_plus (F : ModuleFlag K⸨X⸩ m) (G : ModuleFlag K⸨X⸩ n) :
    (F.plus G).sp = F.sp.plus G.sp := by
  funext i
  ext v
  simp only [ModuleFlag.sp, ModuleFlag.integral, ModuleFlag.mem_plus, Submodule.mem_map,
    Submodule.restrictScalars_mem, Submodule.mem_comap]
  constructor
  · rintro ⟨w, ⟨hl, hr⟩, rfl⟩
    exact ⟨⟨w ∘ Sum.inl, hl, rfl⟩, ⟨w ∘ Sum.inr, hr, rfl⟩⟩
  · rintro ⟨⟨a, ha, ea⟩, ⟨b, hb, eb⟩⟩
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, ?_⟩
    funext x
    cases x with
    | inl x => exact congrFun ea x
    | inr x => exact congrFun eb x

end Flags

variable {R : Diagram}

/-- The central chain after specialization: restrictions and quotients by good maps,
starting from the flag `F₀` on `Z`. -/
inductive Central {I₀ : Type} [DecidableEq I₀] [Fintype I₀] (Z : ComparisonFamily R I₀)
    (F₀ : ModuleFlag R.K I₀) :
    {J : Type} → [DecidableEq J] → [Fintype J] →
      ComparisonFamily R J → ModuleFlag R.K J → Prop
  | refl : Central Z F₀ Z F₀
  | map {J J' : Type} [DecidableEq J] [Fintype J] [DecidableEq J'] [Fintype J']
      {X : ComparisonFamily R J} {Y : ComparisonFamily R J'}
      {F : ModuleFlag R.K J} {f : Matrix J' J R.K} :
      Central Z F₀ X F → X.GoodMap Y f → Function.Surjective f.mulVec →
        Central Z F₀ Y (F.map f)
  | comap {J J' : Type} [DecidableEq J] [Fintype J] [DecidableEq J'] [Fintype J']
      {X : ComparisonFamily R J} {Y : ComparisonFamily R J'}
      {G : ModuleFlag R.K J'} {f : Matrix J' J R.K} :
      Central Z F₀ Y G → X.GoodMap Y f → Function.Injective f.mulVec →
        Central Z F₀ X (G.comap f)

namespace Central

variable {I₀ I₁ J J₂ : Type} [DecidableEq I₀] [Fintype I₀] [DecidableEq I₁] [Fintype I₁]
  [DecidableEq J] [Fintype J] [DecidableEq J₂] [Fintype J₂]
  {Z : ComparisonFamily R I₀} {F₀ : ModuleFlag R.K I₀}

/-- Central chains compose. -/
theorem trans {X : ComparisonFamily R I₁} {F : ModuleFlag R.K I₁}
    {Y : ComparisonFamily R J} {G : ModuleFlag R.K J}
    (h : Central Z F₀ X F) (g : Central X F Y G) : Central Z F₀ Y G := by
  induction g with
  | refl => exact h
  | map _ hf hs ih => exact ih.map hf hs
  | comap _ hf hi ih => exact ih.comap hf hi

/-- A central chain, summed with a fixed family on the right. -/
theorem sum_right {X : ComparisonFamily R J} {F : ModuleFlag R.K J}
    (h : Central Z F₀ X F) (W : ComparisonFamily R J₂) (G : ModuleFlag R.K J₂) :
    Central (Z.sum W) (F₀.plus G) (X.sum W) (F.plus G) := by
  induction h with
  | refl => exact .refl
  | map _ hf hs ih =>
    have e := ih.map (hf.sum (ComparisonFamily.goodMap_id W))
      (surjective_fromBlocks hs (fun v => ⟨v, Matrix.one_mulVec v⟩))
    rwa [plus_map_fromBlocks, ModuleFlag.map_one_mat] at e
  | comap _ hf hi ih =>
    have e := ih.comap (hf.sum (ComparisonFamily.goodMap_id W))
      (injective_fromBlocks hi (fun v w h => by simpa using h))
    rwa [plus_comap_fromBlocks, ModuleFlag.comap_one] at e

/-- A central chain, summed with a fixed family on the left. -/
theorem sum_left {X : ComparisonFamily R J} {F : ModuleFlag R.K J}
    (h : Central Z F₀ X F) (W : ComparisonFamily R J₂) (G : ModuleFlag R.K J₂) :
    Central (W.sum Z) (G.plus F₀) (W.sum X) (G.plus F) := by
  induction h with
  | refl => exact .refl
  | map _ hf hs ih =>
    have e := ih.map ((ComparisonFamily.goodMap_id W).sum hf)
      (surjective_fromBlocks (fun v => ⟨v, Matrix.one_mulVec v⟩) hs)
    rwa [plus_map_fromBlocks, ModuleFlag.map_one_mat] at e
  | comap _ hf hi ih =>
    have e := ih.comap ((ComparisonFamily.goodMap_id W).sum hf)
      (injective_fromBlocks (fun v w h => by simpa using h) hi)
    rwa [plus_comap_fromBlocks, ModuleFlag.comap_one] at e

end Central

variable {V : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V] {p : V → Prop}

/-- (G4) Normal form of a `CReal` derivation: one Laurent realization `Y` on a still family
`Z` (the sum of all branches entering `sp`), specialized, then a central chain. -/
theorem exists_central_of_creal (C : InductionSystem R p) {I : Type} [DecidableEq I] [Fintype I]
    {X : ComparisonFamily R I} {F : ModuleFlag R.K I} {D : R.Pick → GL I V}
    (h : C.CReal X F D) :
    ∃ (I₀ : Type) (_ : DecidableEq I₀) (_ : Fintype I₀) (Z : ComparisonFamily R I₀)
      (Y : ModuleFlag R.K⸨X⸩ I₀) (D₀ : R.Pick → GL I₀ V),
      Z.Still ∧ C.LReal Z Y D₀ ∧ Central Z Y.sp X F := by
  induction h with
  | sp h hs => exact ⟨_, _, _, _, _, _, hs, h, .refl⟩
  | @plus i _ _ j _ _ X Y F G D E _ _ ih ih' =>
    obtain ⟨I₀, _, _, Z, Y₀, D₀, hZ, hY, hc⟩ := ih
    obtain ⟨I₁, _, _, Z', Y₁, D₁, hZ', hY', hc'⟩ := ih'
    refine ⟨I₀ ⊕ I₁, inferInstance, inferInstance, Z.sum Z', Y₀.plus Y₁,
      fun t => glSum (D₀ t, D₁ t), hZ.sum hZ', .plus hY hY', ?_⟩
    rw [sp_plus]
    exact (hc.sum_right Z' Y₁.sp).trans (hc'.sum_left X F)
  | map _ hf hs _ ih =>
    obtain ⟨I₀, _, _, Z, Y₀, D₀, hZ, hY, hc⟩ := ih
    exact ⟨I₀, _, _, Z, Y₀, D₀, hZ, hY, hc.map hf hs⟩
  | comap _ hf hi _ ih =>
    obtain ⟨I₀, _, _, Z, Y₀, D₀, hZ, hY, hc⟩ := ih
    exact ⟨I₀, _, _, Z, Y₀, D₀, hZ, hY, hc.comap hf hi⟩


noncomputable section Scale

variable [Tangent.Current] [M : World] [Arith M] [AutWorld M] [TwoAdic M]
variable (S : Scale) [Giant S.k] (c : DiscChoices S)

/-- The category of the generation step: OAI's arena of the mill at the scale `S`. Objects are
still comparison families over `S.diagram`, maps are good maps (a rational Betti matrix at each
pick and one dyadic matrix), and `LR`, `CR` are the inductive realizations of `mill S`. -/
abbrev seedCategory : FlagCategory S.diagram.K :=
  (gaugeExponent S c).arena

variable {S c} {I : Type} [DecidableEq I] [Fintype I]

/-- `LR` carries a finite witness: an `LReal` tree with seeds of `mill S` at the leaves. -/
theorem seedCategory_lr_iff (X : (seedCategory S c).Obj I) (F : ModuleFlag S.diagram.K⸨X⸩ I) :
    (seedCategory S c).LR X F ↔ ∃ D, (mill S).LReal X.val F D :=
  Iff.rfl

/-- `CR` carries a finite witness: a `CReal` tree of specializations, sums and subquotients. -/
theorem seedCategory_cr_iff (X : (seedCategory S c).Obj I) (F : ModuleFlag S.diagram.K I) :
    (seedCategory S c).CR X F ↔ ∃ D, (mill S).CReal X.val F D :=
  Iff.rfl

/-- For a pinned object, every good Griffiths-transverse flag is a specialization. For the
generation step, `F` is the jet flag (14.4) on `V ⊕ D` and `X.conn` its connection. -/
theorem creal_of_pinned {low : Set S.diagram.Pick} {d : ℕ} {X : FilteredComparison S.diagram I}
    (P : (gaugeExponent S c).PinnedRealization low d X)
    (tr : Algebra.trdeg ℚ S.diagram.K < Cardinal.aleph0)
    {F : ModuleFlag S.diagram.K I} (good : F.Good) (griff : ∀ D, F.Griff (covK X.conn D)) :
    ∃ D, (mill S).CReal X.snap F D :=
  P.cr tr good griff

/-- The residue of the Kummer family in the basis `(1, log)`. -/
def kummerResidue : Matrix (Fin 2) (Fin 2) S.diagram.K := !![0, 0; 1, 0]

/-- Scalar graphs from a Kummer realization at the scale: a filtered comparison on two wires
with residue `kummerResidue`, compatible with its grading at one pick, whose logarithmic flags
are Laurent realizations. -/
theorem rich_of_kummer {Zk : FilteredComparison S.diagram (Fin 2)} {N : Matrix (Fin 2) (Fin 2) ℚ}
    {p : S.diagram.Pick} (m : ResidueCompatibility Zk.snap kummerResidue N)
    (paint : Zk.snap.GradingCompatibility p Zk.F)
    (lr : ∀ t, (gaugeExponent S c).LR (Zk.snap.tensor Zk.snap.dual)
      ((RealizationRules.logFlag Zk kummerResidue t).tensor (dualF Zk.L))) :
    (gaugeExponent S c).Rich := by
  refine RealizationRules.rich m ?_ ⟨2, ?_⟩ paint lr
  · intro h
    have := congrFun (congrFun h 1) 0
    simp [kummerResidue] at this
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [kummerResidue, sq, Matrix.mul_apply, Fin.sum_univ_two]

end Scale

end SectionConjecture.LogBound.SeedCategory
