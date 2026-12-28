import SectionConjecture.LogBound.SeedEstimates.HomeFeeds
import SectionConjecture.LogBound.SeedEstimates.LabelledLeaf

/-!
# The bins read by the original leaf page

Trcal 97–112 and trmark 7–64. A leaf has one hot anchor and one
seed at the chosen grade. Joining pages and adjoining either kind
of anchor preserve the choice on every seed feed. The test therefore
depends only on the sources, before application of the pattern.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open Groups PeriodBounds HodgeBounds Transport Schanuel Circuit
open HodgeBounds.DiagramBounds Seating Grid CircleSeed OrdinaryTree LeafSeat ArchSlice
open scoped Grid Alphabet
open HodgeState Matrix

universe u

variable {B : Type} {I : B → FI} {R : B → ℕ → Type} {Λ : Type u}
    {n : Λ → FI} {band : ℕ → Region}

private def selectedFeed {X : Type} [AddCommGroup X] {ι : B → Type}
    (sel : ∀ j, Bin R j) : Feed ι R X → Prop
  | .anchor _ => True
  | .seed j K t _ => (⟨K, t⟩ : Bin R j) = sel j

private theorem leaf_feeds (r : SourceRecipe Λ) (seats : ∀ l, LeafSeat I R band (n l))
    (i : ℕ) (pick : ∀ j, R j (band i).len)
    (chosen : ∀ l, let s := seats l
      s.grade i = pick s.block) :
    ∀ z, selectedFeed (fun j => ⟨band i, pick j⟩)
      ((r.page (band i) (fun l => (seats l).page i)).blocks z).feed := by
  induction r with
  | leaf l =>
    rintro (z | z)
    · exact True.intro
    · let s := seats l
      change (⟨band i, s.grade i⟩ : Bin R s.block) = ⟨band i, pick s.block⟩
      exact congrArg (fun t => (⟨band i, t⟩ : Bin R s.block)) (chosen l)
  | plus p q hp hq =>
    rintro (z | z)
    · exact hp z
    · exact hq z
  | cold p n hp =>
    rintro (z | z)
    · exact hp z
    · exact True.intro
  | hot n q hq =>
    rintro (z | z)
    · exact True.intro
    · exact hq z

/-- Every seed that the measured home reads is at the selected bin for
its block. For the original `SamplePages.moving` the source equality is
reflexive, also when the moving program has since been reframed. -/
theorem reads_leaf_home [Fintype B] {k J ε : ℝ} (v : Moving (cols I) k J ε)
    (home : SampleProduct (cols I) v.R v.Y) (r : SourceRecipe Λ)
    (seats : ∀ l, LeafSeat I v.R band (n l))
    (i : ℕ) (pick : ∀ j, v.R j (band i).len)
    (chosen : ∀ l, let s := seats l
      s.grade i = pick s.block)
    (source : home.src = SamplePages.sources
      (r.page (band i) (fun l => (seats l).page i)).blocks)
    (j : B) (g : Bin v.R j) (used : v.ReadsBin home j g) :
    g = ⟨band i, pick j⟩ := by
  have all : ∀ z, selectedFeed (fun j => ⟨band i, pick j⟩) (home.src.feed z) := by
    rw [source]
    exact leaf_feeds r seats i pick chosen
  obtain ⟨z, e, hz⟩ := used
  have h := all z
  rw [hz] at h
  exact h

/-- The finite code uses one matrix for each selected block, independently
of the number of leaves. Representatives belong to the original family,
so the choices on different blocks still come from one home. -/
theorem leaf_home_choices [Fintype B] {k J ε : ℝ} (v : Moving (cols I) k J ε)
    (home : SampleProduct (cols I) v.R v.Y) (r : SourceRecipe Λ)
    (seats : ∀ l, LeafSeat I v.R band (n l))
    (i : ℕ) (pick : ∀ j, v.R j (band i).len)
    (chosen : ∀ l, let s := seats l
      s.grade i = pick s.block)
    (source : home.src = SamplePages.sources
      (r.page (band i) (fun l => (seats l).page i)).blocks)
    {U : Type}
    (d : U → ∀ j (g : Bin v.R j), Occupied v.p j g → GL (cols I j) ℤ_[2]) :
    ∃ pool : Finset U,
      pool.card ≤ 2 ^ (∑ j, (band i).len * Nat.card (cols I j) * Nat.card (cols I j)) ∧
      ∀ x, ∃ y ∈ pool,
        (∀ j (g : Bin v.R j) (h : Occupied v.p j g), v.ReadsBin home j g →
          reduceP g.r (d y j g h) = reduceP g.r (d x j g h)) ∧
        FrameReset.sample (v.binShift (d y)) home =
          FrameReset.sample (v.binShift (d x)) home := by
  classical
  let code (x : U) : ∀ j, cols I j → cols I j → Word (band i) :=
    fun j a b => (reduceP (band i) (v.binShift (d x) j (band i) (pick j))).val a b
  letI := Fintype.ofFinite (Set.range code)
  refine ⟨Finset.univ.image (Set.rangeSplitting code), ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    refine (Nat.card_le_card_of_injective _ Subtype.val_injective).trans ?_
    rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
    apply le_of_eq
    refine Finset.prod_congr rfl fun j _ => ?_
    have size : Nat.card (Word (band i)) = 2 ^ (band i).len := Nat.card_zmod _
    rw [Nat.card_fun, Nat.card_fun, size, ← pow_mul, ← pow_mul, ← Nat.mul_assoc]
  intro x
  let z : Set.range code := ⟨code x, x, rfl⟩
  let y := Set.rangeSplitting code z
  have same : code y = code x := Set.apply_rangeSplitting code z
  have agree (j) (g : Bin v.R j) (h : Occupied v.p j g) (used : v.ReadsBin home j g) :
      reduceP g.r (d y j g h) = reduceP g.r (d x j g h) := by
    obtain rfl := reads_leaf_home v home r seats i pick chosen source j g used
    have eq : reduceP (band i) (v.binShift (d y) j (band i) (pick j)) =
        reduceP (band i) (v.binShift (d x) j (band i) (pick j)) := by
      apply Units.ext
      exact Matrix.ext fun a b => congrFun (congrFun (congrFun same j) a) b
    simpa only [Moving.binShift, dite_eq_left h] using eq
  exact ⟨y, Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩, agree,
    v.sample_on_feeds home (d y) (d x) agree⟩

end SectionConjecture.LogBound.SeedEstimates.M5
