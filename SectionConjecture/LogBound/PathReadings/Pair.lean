import SectionConjecture.LogBound.PathReadings.Arc

/-!
# One arc point for all cycle bases

Lemma 20.2 and Addendum `prop:L202`. The root identity is
independent of the later choice of integral cycles.
-/

namespace SectionConjecture.LogBound.PathReadings

noncomputable section

open Marking PathCoordinates PathLifts ShortTranslations
variable {A : Type} [AddCommGroup A] {h d n b j m W : ℕ} {y : A}
  {a : Mark h (2 ^ (j + m)) y} {B : Marking.Basis h n A} {x z : A}

  {s R : A} {ν : Request h d}
  (hc : Reading j m a B x z) (hn : n = 2 ^ m)
  (hs : x = s + B.map (reduce n fun i => ν.exp i)) (hr : (2 ^ j : ℕ) • R = s + z)

/-- The projected arc root can be used with every arc basis,
with the same path substitution on all shorter bands. -/
def Paired (m j : ℕ) (a : Mark h (2 ^ (j + m)) y) (R : A) (ν : Request h d) : Prop :=
  ∀ C : Marking.Basis h (2 ^ (j + m)) A, ∃ r : Mark h (2 ^ (j + m)) y,
    r.root = R ∧ r.basis = C ∧
    ∀ (b W : ℕ) (e : 2 ^ (j + m) = W * 2 ^ b) (hw : W ≠ 0)
      (χ : (ZMod (2 ^ b))ˣ) (w : ℕ), Agrees m ν (band a r e hw χ w).c

include hc hn hs hr in
/-- Readings and (12.4) suffice for this simultaneous choice. -/
theorem paired : Paired m j a R ν :=
  fun C => ⟨arc hc hn hs hr C, rfl, rfl, fun _ _ e hw χ w =>
    agrees hc hn hs hr C e hw χ w⟩

/-- In particular one can take the actual arc basis determined
by an intermediate diagram, whenever the arc root is this one. -/
theorem Paired.change (h₀ : Paired m j a R ν)
    (r : Mark h (2 ^ (j + m)) y) (hR : r.root = R)
    (e : 2 ^ (j + m) = W * 2 ^ b) (hw : W ≠ 0)
    (χ : (ZMod (2 ^ b))ˣ) (w : ℕ) :
    Agrees m ν (band a r e hw χ w).c := by
  obtain ⟨r', h₁, h₂, u⟩ := h₀ r.basis
  have he : r' = r := by
    cases r
    cases r'
    exact (Mark.mk.injEq ..).mpr ⟨h₁.trans hR.symm, h₂⟩
  exact he ▸ u b W e hw χ w

end
end SectionConjecture.LogBound.PathReadings
