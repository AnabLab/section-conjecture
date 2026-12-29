import SectionConjecture.LogBound.PlaneAnchor.CentralPaths
import SectionConjecture.LogBound.PlaneAnchor.IncidenceRows

/-!
# Restricting the incidence comparison to the labels of a return

For trperiod, Lemma `lem:gen`, C2.16 of #2721, use the given comparison
on the full incidence cone before passing to individual marked paths.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Cell SFT PeriodBounds MarkedSystems
open SectionConjecture.LogBound.AbelianPanel.TwoMarks

variable {H : Hall} {I : IncidenceSpread H} {s : H.Mark}

local notation "T" => SFT.base (Sp H.A)
local notation "K" => Cell.plus (Cell.plus (single I.O) (single I.A)) (single T)
local notation "seat₀" => H.seat (H.loc s)

/-- Select the attachment and the tree edge in that order. Contracting the
line gives exactly the two-mark difference on the curve. -/
theorem SameClass.on_join
    {a : (Cell.cone I.cone).HB (H.seat (H.loc s)) ℚ 1}
    {w : (single I.Z).HB (H.seat (H.loc s)) ℚ 1} (hw : I.SameClass s a w)
    (x : Option Unit → (T ⟶ I.C)) (y : Option Unit → (T ⟶ I.J))
    (label : single T ⟶ K) (hx : x none = I.P) (hy : y none = I.jP)
    (row : label ≫ Cell.plus.inl K (single T) ≫ I.map =
      Cell.plus.lift (singleMap (x (some ()))) (-singleMap (y (some ())))) :
    pullB seat₀ ℚ 1 (inCone I.cone) a = pullB seat₀ ℚ 1 (singleMap (I.c ≫ I.π)) w ∧
    let r := fun i => Cell.plus.lift (singleMap (x i)) (-singleMap (y i))
    let f := Cell.plus.desc (r (some ())) (r none)
    let b := Cell.plus.desc (𝟙 (single I.C)) (singleMap I.J.toBase ≫ singleMap (x none))
    let π := Cell.plus.desc (singleMap (I.c ≫ I.π)) (singleMap (I.l ≫ I.π))
    ∃ (e : label ≫ I.cone = diff x ≫ 𝟙 (single I.C))
      (sq : Cell.plus.fst (single T) (single T) ≫ diff x = f ≫ b) (zero : f ≫ π = 0),
      pullB seat₀ ℚ 1 (coneMap f (diff x) (Cell.plus.fst _ _) b sq)
        (pullB seat₀ ℚ 1 (coneMap (diff x) I.cone label (𝟙 _) e) a) =
      pullB seat₀ ℚ 1 (coneDesc f π zero) w := by
  obtain ⟨h, k, sq, key⟩ := hw
  have hp : Cell.plus.inr K (single T) ≫ I.map =
      Cell.plus.lift (singleMap (x none)) (-singleMap (y none)) := by
    rw [hx, hy, IncidenceSpread.map, Cell.plus.inr_desc]
  have hc : I.contract =
      Cell.plus.desc (𝟙 (single I.C)) (singleMap I.J.toBase ≫ singleMap (x none)) := by
    rw [IncidenceSpread.contract, hx, Subsingleton.elim I.t I.J.toBase]
  have hπ : Cell.plus.desc (singleMap I.c) (singleMap I.l) ≫ singleMap I.π =
      Cell.plus.desc (singleMap (I.c ≫ I.π)) (singleMap (I.l ≫ I.π)) := by
    apply Cell.plus.hom_ext'
    · rw [Cell.plus.inl_desc_assoc, Cell.plus.inl_desc, singleMap_comp]
    · rw [Cell.plus.inr_desc_assoc, Cell.plus.inr_desc, singleMap_comp]
  revert sq
  revert a
  unfold IncidenceSpread.cone
  rw [hc]
  intro a sq key
  exact incidence_rows x y (I.c ≫ I.π) (I.l ≫ I.π) seat₀ ℚ I.map label
    _ _ _ _ h k hπ row hp sq a w key

/-- On the curve component the comparison is ordinary restriction. -/
theorem SameClass.on_component
    {a : (Cell.cone I.cone).HB (H.seat (H.loc s)) ℚ 1}
    {w : (single I.Z).HB (H.seat (H.loc s)) ℚ 1} (hw : I.SameClass s a w) :
    pullB seat₀ ℚ 1 (inCone I.cone) a = pullB seat₀ ℚ 1 (singleMap (I.c ≫ I.π)) w := by
  let x := fun i : Option Unit => i.elim I.P (fun _ => I.Q)
  let y := fun i : Option Unit => i.elim I.jP (fun _ => I.jQ)
  refine (hw.on_join x y (Cell.plus.inr ((single I.O).plus (single I.A)) (single T))
    rfl rfl ?_).1
  change _ = Cell.plus.lift (singleMap I.Q) (-singleMap I.jQ)
  rw [IncidenceSpread.map, Cell.plus.inl_desc, Cell.plus.inr_desc]

private lemma coneMap_desc {S : Scheme.{0}} {A B C D E : Cell (SFT S)}
    (f : A ⟶ B) (g : C ⟶ D) (a : A ⟶ C) (b : B ⟶ D)
    (h : a ≫ g = f ≫ b) (z : D ⟶ E) (k : g ≫ z = 0)
    (p : B ⟶ E) (hp : b ≫ z = p) (hz : f ≫ p = 0) :
    coneMap f g a b h ≫ coneDesc g z k = coneDesc f p hz := by
  subst p
  ext (i|i) j <;> simp [comp_f, Fintype.sum_sum_type]

/-- For a self-node only the curve summand enters the full incidence row.
The restricted comparison is a descent along the difference of the marks. -/
theorem SameClass.on_closed
    {a : (Cell.cone I.cone).HB (H.seat (H.loc s)) ℚ 1}
    {w : (single I.Z).HB (H.seat (H.loc s)) ℚ 1} (hw : I.SameClass s a w) (x : Option Unit → (T ⟶ I.C))
    (label : single T ⟶ K)
    (row : label ≫ Cell.plus.inl K (single T) ≫ I.map =
      diff x ≫ Cell.plus.inl (single I.C) (single I.J))
    (e : label ≫ I.cone = diff x ≫ 𝟙 (single I.C)) :
    ∃ zero : diff x ≫ singleMap (I.c ≫ I.π) = 0,
      pullB seat₀ ℚ 1 (coneMap (diff x) I.cone label (𝟙 _) e) a =
        pullB seat₀ ℚ 1 (coneDesc (diff x) (singleMap (I.c ≫ I.π)) zero) w := by
  obtain ⟨h, k, sq, key⟩ := hw
  let i := label ≫ Cell.plus.inl K (single T)
  let j := Cell.plus.inl (single I.C) (single I.J)
  have ij : i ≫ I.map = diff x ≫ j := (Category.assoc _ _ _).trans row
  let β := Cell.plus.desc (singleMap I.c) (singleMap I.l)
  have hπ : (j ≫ β) ≫ singleMap I.π = singleMap (I.c ≫ I.π) := by
    rw [show j ≫ β = singleMap I.c from Cell.plus.inl_desc _ _, singleMap_comp]
  have zero : diff x ≫ singleMap (I.c ≫ I.π) = 0 := by
    rw [← hπ, Category.assoc j, ← reassoc_of% ij, ← reassoc_of% h, k,
      Limits.comp_zero, Limits.comp_zero]
  have e₁ : coneMap (diff x) I.map i j ij ≫ coneMap I.map I.cone _ I.contract sq =
      coneMap (diff x) I.cone label (𝟙 _) e := by
    rw [coneMap_comp]
    congr 1
    · rw [show i = label ≫ Cell.plus.inl K (single T) from rfl, Category.assoc,
        Cell.plus.inl_fst, Category.comp_id]
    · exact Cell.plus.inl_desc _ _
  have e₂ : coneMap (diff x) I.map i j ij ≫
      (coneMap I.map _ _ _ h ≫ coneDesc _ (singleMap I.π) k) =
      coneDesc (diff x) (singleMap (I.c ≫ I.π)) zero := by
    rw [← Category.assoc, coneMap_comp]
    exact coneMap_desc _ _ _ _ _ _ _ _ hπ zero
  have eq := congrArg (pullB seat₀ ℚ 1 (coneMap (diff x) I.map i j ij)) key
  rw [ContractAttachment.pullB_comp _ ℚ e₁ 1 a, ContractAttachment.pullB_comp _ ℚ e₂ 1 w] at eq
  exact ⟨zero, eq⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread
