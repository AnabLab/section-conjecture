import SectionConjecture.LogBound.KummerPanel.CompareZero
import SectionConjecture.LogBound.KummerPanel.MobiusRoot

/-!
# Changing the root parameter in the two pullbacks

Trmark 190–211. Given β^m = y, change the parameter on the first chart
to β X u, leaving the second at X. The factor u with constant term one
absorbs the Möbius denominator. We keep the exact parameter of the
specialization to read the effect in marked coordinates later.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open PowerSeries LaurentSeries

variable {A B F S : Type} [CommRing A] [CommRing B] [CommRing F] [Algebra B F]
  [CommRing S] [Algebra A S] (D : Tab A) (f : B →+* D.L) (E : Tab A) (g : B →+* E.L)

/-- Two maps to the same open line, specified on its coordinate x.
They agree over the constants, so equality on x suffices. -/
structure Pulls (c y : A) (m : ℕ) : Prop where
  coord : ∃ x : B, f x = algebraMap A _ c * D.z ^ m ∧
    g x * (1 + algebraMap A _ (y - 1) * E.z ^ m) = algebraMap A _ (c * y) * E.z ^ m ∧
    ∀ {T : Type} [CommRing T] (l : D.L →+* T) (r : E.L →+* T),
      (∀ a : A, l (algebraMap A _ a) = r (algebraMap A _ a)) →
      l (f x) = r (g x) → l.comp f = r.comp g

variable {D f E g} {c y : A} {m : ℕ}

/-- The two punctured arcs on the original line are equal. -/
theorem Pulls.agree (h : Pulls D f E g c y m)
    (β : S) (hβ : β ^ m = algebraMap A S y) {u : S⟦X⟧}
    (hu : u ^ m * denominator (algebraMap A S y) m = 1)
    (p : D.R →+* S⟦X⟧) (ha : ∀ a, p (algebraMap A _ a) = C (algebraMap A S a))
    (hw : p D.w = C β * X * u)
    (hv : IsUnit (algebraMap S⟦X⟧ S⸨X⸩ (p D.w))) :
    ∀ b, D.extend ((algebraMap S⟦X⟧ S⸨X⸩).comp p) hv (f b) =
      E.mer (algebraMap A S) 1 (g b) := by
  let j := algebraMap S⟦X⟧ S⸨X⸩
  let l := D.extend (j.comp p) hv
  let r := E.mer (algebraMap A S) 1
  have hl (a : A) : l (algebraMap A _ a) = j (C (algebraMap A S a)) := by
    rw [IsScalarTower.algebraMap_apply A D.R, Tab.extend_apply, RingHom.comp_apply, ha]
  have hr (a : A) : r (algebraMap A _ a) = j (C (algebraMap A S a)) := by
    rw [Tab.mer_base, IsScalarTower.algebraMap_apply S S⟦X⟧]
    rfl
  have hw' : l D.z = j (C β * X * u) := by
    rw [Tab.z, Tab.extend_apply, RingHom.comp_apply, hw]
  have hz : r E.z = j X := by simp [r, j]
  obtain ⟨x, hx, hy, ext⟩ := h.coord
  apply RingHom.congr_fun (ext l r (fun a => (hl a).trans (hr a).symm) ?_)
  have hd : IsUnit (j (denominator (algebraMap A S y) m)) :=
    (show IsUnit (denominator (algebraMap A S y) m) from
      ⟨⟨_, u ^ m, (mul_comm ..).trans hu, hu⟩, rfl⟩).map j
  apply hd.mul_right_cancel
  have eq := congrArg r hy
  simp only [map_mul, map_add, map_one, map_pow, hr, hz, map_sub] at eq
  rw [hx, map_mul, hl, map_pow, hw', ← map_pow, ← map_mul, ← map_mul, mobius_pull _ _ _ hβ hu]
  symm
  simpa only [denominator, map_mul, map_add, map_pow, map_one, map_sub] using eq

variable [Module.Finite B F] [IsReduced S]

/-- Change from the first to the second normalized fibre after
adjoining a root of the moving unit. -/
theorem Pulls.compare (h : Pulls D f E g c y m) (hh : D.Healed f F)
    (hm : m ≠ 0) (hi : IsUnit (m : S)) (β : S) (hb : IsUnit β)
    (hβ : β ^ m = algebraMap A S y) (s : Fibre D f F →ₐ[A] S) :
    ∃ t : Fibre E g F →ₐ[A] S, ∃ (l : F →+* S⸨X⸩) (p : D.R →+* S⟦X⟧) (u : S⟦X⟧),
      constantCoeff u = 1 ∧ u ^ m * denominator (algebraMap A S y) m = 1 ∧
      (∀ a, p (algebraMap A _ a) = C (algebraMap A S a)) ∧ p D.w = C β * X * u ∧
      Specializes D f p s.toRingHom l ∧
      Specializes E g (E.jet (algebraMap A S) 1) t.toRingHom l := by
  obtain ⟨u, ⟨hu, he⟩, _⟩ := mobius_root hm hi (algebraMap A S y)
  let p := D.ptHom (C.comp (algebraMap A S)) (C β * X * u) (by
    rw [isUnit_iff_constantCoeff, Polynomial.hom_eval₂, map_mul, map_mul,
      constantCoeff_X, mul_zero, zero_mul]
    exact D.clear_zero _)
  have ha (a : A) : p (algebraMap A _ a) = C (algebraMap A S a) := D.ptHom_base ..
  have hw : p D.w = C β * X * u := D.ptHom_w ..
  have hc : constantCoeff.comp p = (algebraMap A S).comp (zeroSection D) := by
    apply D.extR <;> simp [zeroSection, ha, hw]
  have hv : IsUnit (algebraMap S⟦X⟧ S⸨X⸩ (p D.w)) := by
    rw [hw, map_mul, map_mul]
    have hv : IsUnit u := isUnit_iff_constantCoeff.mpr (hu ▸ isUnit_one)
    exact (((hb.map C).map _).mul (IsLocalization.Away.algebraMap_isUnit X)).mul (hv.map _)
  obtain ⟨t, l, hs, ht⟩ := compare_zero D f E g hh p (RingHom.congr_fun hc) hv
    (h.agree β hβ he p ha hw hv) s
  exact ⟨t, l, p, u, hu, he, ha, hw, hs, ht⟩

end SectionConjecture.LogBound.KummerPanel
