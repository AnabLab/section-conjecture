import SectionConjecture.LogBound.TapCharts.Characters

/-!
# Extra registers in an adapted chart

Sections 16 and 21. Uniform fibres give a common decomposition
for both profiles. Preserve the entire row at zero, and read only
the selected character at the positive taps.
-/

namespace SectionConjecture.LogBound.TapCharts

noncomputable section
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Schanuel.Presentation Schanuel.Circuit Schanuel.ShiftedLattice FlagTests
open Matrix Filter
open scoped Classical

variable [OperatorBounds] {ι : Type} {C : PriceSystem ι}

open scoped Topology
variable {J : ι → Type} [∀ i, Fintype (J i)] {m u v : ℝ}

open TapTemplates Flags RaySizes
variable {A : Type} [AddCommGroup A] [Finite A] {n cap : ℕ}
  (c : Chart A n) {p q : Flags.Profile}



/-- The tests read on a larger alphabet, retaining the whole row at zero. -/
def test {X I : Type} (m u z : ℝ) (t : Sites A cap)
    (read : X → I → AddChar A ℂ) : Tests X :=
  fun a x y => (a = 0 → x = y) ∧
    ∀ i, a = (m + i.val * u) * z → ∀ r : I, (t i).r (read x r) (read y r)

omit [OperatorBounds] [Finite A] in
/-- The zero test on both components is exactly equality of the whole row. -/
theorem full {X B I : Type} (z : ℝ) (t : Sites A cap) (read : X → I → AddChar A ℂ)
    (f : X ≃ (I → AddChar A ℂ) × B) (hf : ∀ x, (f x).1 = read x)
    (a : ℝ) (x y : X) :
    (seen m u z t a (f x).1 (f y).1 ∧ (a = 0 → (f x).2 = (f y).2)) ↔
      test m u z t read a x y := by
  constructor
  · rintro ⟨⟨h,g⟩,k⟩
    exact ⟨fun e => f.injective (Prod.ext (h e) (k e)), by simpa only [hf] using g⟩
  · rintro ⟨h,g⟩
    exact ⟨⟨fun e => by rw [h e], by simpa only [hf] using g⟩, fun e => by rw [h e]⟩

/-- Extra modes affect neither the squared speed nor the placement
of any given character partition. -/
theorem extra (l : Laced C) (w : FlagTemplateLaws C)
    (hm : 0 ≤ m) (hu : 0 ≤ u)
    (hr : Tendsto (fun i => C.step i ^ 2 * Fintype.card (J i)) C.U (𝓝 v))
    (hN : C.fire.Allows (Nat.card A)) (hp : p.Fits n cap) (hq : q.Fits n cap)
    {X B : Safe C.mood} (read : ∀ i, X i → J i → AddChar A ℂ)
    (f : ∀ i, X i ≃ (J i → AddChar A ℂ) × B i) (hf : ∀ i x, (f i x).1 = read i x) :
    Pair C X
      (fun i => test m u (C.step i) (slots c p cap) (read i))
      (fun i => test m u (C.step i) (slots c q cap) (read i))
      (v * u ^ 2 / 2 * ∑ j ∈ Finset.range n, square c p q j) := by
  have h := (characters c l w hm hu hr hN hp hq).prod l (idle C B)
  rw [add_zero] at h
  exact h.rows l f (fun i => full _ _ _ (f i) (hf i)) (fun i => full _ _ _ (f i) (hf i))

end
end SectionConjecture.LogBound.TapCharts
