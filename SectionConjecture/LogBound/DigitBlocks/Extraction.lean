import SectionConjecture.LogBound.DigitBlocks.Division

/-!
# Coefficient and evaluation kernels

Section 16 (`sec:merge`). On a subgroup on which all coefficients
are divisible by 2^l, take the next w digits of each. Evaluating this
block commutes with taking the digits of the original evaluation.
-/

namespace SectionConjecture.LogBound.DigitBlocks

open Ranks

noncomputable section

variable {h d b l w : ℕ}

/-- The product congruence is coordinatewise, with a single cut for
all coefficients. -/
theorem deep_iff (x : Block h d b) :
    x ∈ deep _ l ↔ ∀ i, x i ∈ deep _ l := by
  constructor
  · rintro ⟨y, rfl⟩ i
    exact ⟨y i, rfl⟩
  · intro a
    choose y hy using show ∀ i, ∃ z, (2 ^ l : ℕ) • z = x i from a
    exact ⟨y, funext hy⟩

variable {B : Type} [AddCommGroup B]

/-- Extract a block starting at l on the source group. Only the
divisibility of the source image is needed. -/
structure Extraction (f : B →+ Block h d b) (l w : ℕ) where
  hom : B →+ Block h d w
  read (hw : l + w ≤ b) (z : B) (x : Block h d b) :
    (2 ^ l : ℕ) • x = f z → ∀ i, hom z i = lower (show w ≤ b by omega) (x i)

variable {f : B →+ Block h d b}

theorem extract (hw : l + w ≤ b) (hf : ∀ z, f z ∈ deep _ l) :
    Nonempty (Extraction f l w) := by
  choose x hx using show ∀ z, ∃ a, (2 ^ l : ℕ) • a = f z from hf
  let g := fun z i => lower (show w ≤ b by omega) (x z i)
  have spec (z : B) (y : Block h d b) (hy : (2 ^ l : ℕ) • y = f z) (i) :
      g z i = lower (show w ≤ b by omega) (y i) :=
    cancel hw (congrFun ((hx z).trans hy.symm) i)
  refine ⟨⟨⟨⟨g, ?_⟩, ?_⟩, fun _ => spec⟩⟩
  · funext i
    exact (spec 0 0 (by simp) i).trans (map_zero _)
  · intro a b
    funext i
    exact (spec (a + b) (x a + x b) (by rw [smul_add, hx, hx, map_add]) i).trans
      (map_add _ (x a i) (x b i))

theorem row_lower (hw : w ≤ b) (ν : Request h d) (x : Block h d b) :
    row ν w (fun i => lower hw (x i)) = lower hw (row ν b x) := by
  simp [row, Matrix.mulVec, dotProduct, map_sum]

variable (t : Extraction f l w)

theorem Extraction.ker (hw : l + w ≤ b) (hf : ∀ z, f z ∈ deep _ l) (z : B) :
    z ∈ t.hom.ker ↔ f z ∈ deep _ (l + w) := by
  obtain ⟨x, hx⟩ := hf z
  rw [AddMonoidHom.mem_ker, funext_iff, deep_iff, ← hx]
  exact forall_congr' fun i => by rw [t.read hw z x hx, Pi.zero_apply, shifted_zero hw]; rfl

theorem Extraction.evaluation (hw : l + w ≤ b) (hf : ∀ z, f z ∈ deep _ l)
    (z : B) (ν : Request h d) :
    z ∈ (test ν w).comap t.hom ↔ row ν b (f z) ∈ deep _ (l + w) := by
  obtain ⟨x, hx⟩ := hf z
  change row ν w (t.hom z) = 0 ↔ _
  rw [funext (t.read hw z x hx), row_lower, shifted_zero hw, ← hx, map_nsmul]

end

end SectionConjecture.LogBound.DigitBlocks
