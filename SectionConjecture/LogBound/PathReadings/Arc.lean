import SectionConjecture.LogBound.PathReadings.Band

/-!
# The arc marking on the same fibre

Lemma 20.2 and Addendum `prop:L202`. A compatible long
root suffices even when its cycle frame changes.
-/

namespace SectionConjecture.LogBound.PathReadings

noncomputable section

open Marking PathCoordinates PathLifts ShortTranslations
variable {A : Type} [AddCommGroup A] {h d n b j m W : ℕ} {y : A}
  {a : Mark h (2 ^ (j + m)) y} {B : Marking.Basis h n A} {x z : A}

  {s R : A} {ν : Request h d}
  (hc : Reading j m a B x z) (hn : n = 2 ^ m)
  (hs : x = s + B.map (reduce n fun i => ν.exp i)) (hr : (2 ^ j : ℕ) • R = s + z)

include hc hn hs hr in
/-- The proposed split root belongs to the very fibre of the
nominated marking. No choice of arc basis enters this check. -/
theorem end_eq : (2 ^ (j + m) : ℕ) • R = y := by
  have h : (2 ^ m : ℕ) • x = (2 ^ m : ℕ) • s := by
    rw [← hn, hs, smul_add, B.annihilate, add_zero]
  have h₀ := a.projects
  rw (occs := .pos [1]) [pow_add] at h₀
  rw [mul_comm, mul_smul, hc.root, smul_add, h] at h₀
  rw [pow_add, mul_comm, mul_smul, hr, smul_add, h₀]

/-- Any arc cycle basis is allowed once the endpoint has
been identified. -/
def arc (C : Marking.Basis h (2 ^ (j + m)) A) : Mark h (2 ^ (j + m)) y :=
  ⟨R, end_eq hc hn hs hr, C⟩

/-- The action on the digits forced by the marking, valid
for all choices of the arc basis, generator and band. -/
theorem agrees (C : Marking.Basis h (2 ^ (j + m)) A)
    (e : 2 ^ (j + m) = W * 2 ^ b) (hw : W ≠ 0)
    (χ : (ZMod (2 ^ b))ˣ) (w : ℕ) :
    Agrees m ν (band a (arc hc hn hs hr C) e hw χ w).c :=
  agreement hc _ hr e hw χ w hn ν hs

end
end SectionConjecture.LogBound.PathReadings
