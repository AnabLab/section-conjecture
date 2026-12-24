import SectionConjecture.LogBound.TapCharts.Alphabet
import SectionConjecture.LogBound.TapTemplates.Steps
import SectionConjecture.LogBound.RaySizes.Levels

/-!
# The joint equality tests on the original character register

Sections 15–16, [S, cloud-templates]. The same input at each
replica is used on every site, including the common zero site.
Repeated temperatures and simultaneous ties are allowed.
-/

namespace SectionConjecture.LogBound.TapCharts

noncomputable section
open Flags RaySizes
open scoped Classical

variable {A : Type} [AddCommGroup A] {n cap : ℕ} (c : Chart A n)

open TapTemplates
variable {J : Type} {p : Profile}


/-- The full character at zero and its quotient at each chosen tap. -/
def seen (m u z : ℝ) (v : Sites A cap) : Tests (J → AddChar A ℂ) :=
  fun a x y => (a = 0 → x = y) ∧
    ∀ i, a = (m + i.val * u) * z → ∀ r : J, (v i).r (x r) (y r)

/-- Splitting the hub once produces these very same tests on
the two rows of digits. -/
theorem tests (hp : p.Fits n cap) (m u z a : ℝ) (x y : J → AddChar A ℂ) :
    (∀ j : Fin n,
      digit m u (p.u j) z a (split c J x j).1 (split c J y j).1 ∧
      digit m u (p.v j) z a (split c J x j).2 (split c J y j).2) ↔
    seen m u z (slots c p cap) a x y := by
  constructor
  · intro h
    refine ⟨fun ha => (split c J).injective (funext fun j =>
      Prod.ext ((h j).1.1 ha) ((h j).2.1 ha)), ?_⟩
    intro i hi r
    apply (symbols c p i (x r) (y r)).mpr
    exact fun j =>
      ⟨fun hij => congrFun ((h j).1.2 i hij hi) r, fun hij => congrFun ((h j).2.2 i hij hi) r⟩
  · rintro ⟨h, k⟩ j
    have h0 (ha : a = 0) : split c J x j = split c J y j := by rw [h ha]
    refine ⟨⟨fun ha => congrArg Prod.fst (h0 ha), ?_⟩,
      ⟨fun ha => congrArg Prod.snd (h0 ha), ?_⟩⟩
    · intro i hi ha
      have he : i ≤ cap := hi.trans (hp _ j.isLt).1
      funext r
      exact ((symbols c p i _ _ |>.mp (k ⟨i, Nat.lt_succ_of_le he⟩ ha r)) j).1 hi
    · intro i hi ha
      have he : i ≤ cap := hi.trans (hp _ j.isLt).2
      funext r
      exact ((symbols c p i _ _ |>.mp (k ⟨i, Nat.lt_succ_of_le he⟩ ha r)) j).2 hi

end
end SectionConjecture.LogBound.TapCharts
