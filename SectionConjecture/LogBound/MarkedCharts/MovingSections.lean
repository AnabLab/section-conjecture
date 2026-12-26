import SectionConjecture.LogBound.MarkedCharts.LineTests

/-!
# Separating the moving punctures along the zero section

In trmark 189–209 the sections of the punctured line must stay disjoint.
Starting with lifts of the central holes and auxiliary section, shrink
the étale neighbourhood at the differences. This keeps the whole zero
section, since the central differences are already units on the spread.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open Polynomial

variable {E T : Type} [CommRing E] [CommRing T]

/-- The prescribed sections on the σ-neighbourhood, before shrinking.
Distinct holes have distinct readings at σ = 0. -/
structure MovingSections (q : T →+* E) (L : PuncturedLineData E) where
  holes : Finset T
  aux : T
  central : q '' (holes : Set T) = L.holes
  separate : Set.InjOn q holes
  aux_eq : q aux = L.aux

namespace MovingSections

variable {q : T →+* E} {L : PuncturedLineData E} (S : MovingSections q L)

/-- Check the section labels in the generic field of the spread. -/
def of_generic {K : Type} [Field K] (i : E →+* K) (hi : Function.Injective i)
    (P : Finset K) (a : K) (hP : i '' (L.holes : Set E) = P) (ha : i L.aux = a)
    (H : Finset T) (b : T) (hH : (i.comp q) '' (H : Set T) = P)
    (hb : i (q b) = a) (hinj : Set.InjOn (i.comp q) H) : MovingSections q L where
  holes := H
  aux := b
  central := by
    apply Set.image_injective.mpr hi
    rw [hP, Set.image_image]
    exact hH
  separate := fun _ hx _ hy h => hinj hx hy (congrArg i h)
  aux_eq := hi (hb.trans ha.symm)

/-- The differences to invert. -/
def differences : Set T :=
  {z | ∃ x ∈ insert S.aux (S.holes : Set T), ∃ y ∈ S.holes, x ≠ y ∧ z = x - y}

theorem finite : S.differences.Finite :=
  (lineTests_finite S.holes S.aux).subset fun _ h => .inr h

theorem unit {z : T} (hz : z ∈ S.differences) : IsUnit (q z) := by
  obtain ⟨x, hx, y, hy, hn, rfl⟩ := hz
  have h {i : T} (hi : i ∈ S.holes) : q i ∈ L.holes :=
    show q i ∈ (L.holes : Set E) by rw [← S.central]; exact ⟨i, hi, rfl⟩
  rw [map_sub]
  rcases hx with rfl | hx
  · rw [S.aux_eq]
    exact L.clear _ (h hy)
  · exact L.sep _ (h hx) _ (h hy) (fun he => hn (S.separate hx hy he))

/-- A single principal open in the neighbourhood. -/
def d : T := ∏ z ∈ S.finite.toFinset, z

theorem unit_d : IsUnit (q S.d) := by
  rw [d, map_prod]
  exact (IsUnit.prod_iff).mpr fun _ hz => S.unit (S.finite.mem_toFinset.mp hz)

abbrev R := Localization.Away S.d

abbrev ι : T →+* S.R := algebraMap T S.R

theorem isDomain [Nontrivial E] [IsDomain T] : IsDomain S.R :=
  IsLocalization.Away.isDomain _ (show S.d ≠ 0 from
    fun h => S.unit_d.ne_zero (by rw [h, map_zero]))

theorem etale {p : E[X] →+* T} (hp : p.Etale) : (S.ι.comp p).Etale :=
  RingHom.Etale.stableUnderComposition _ _ hp
    (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway S.d))

/-- The given zero section still lands in the open. -/
def ev : S.R →+* E := IsLocalization.Away.lift S.d S.unit_d

theorem ev_ι (z : T) : S.ev (S.ι z) = q z :=
  IsLocalization.Away.lift_eq S.d S.unit_d z

theorem zero {p : E[X] →+* T} (he : q.comp p = evalRingHom 0) :
    S.ev.comp (S.ι.comp p) = evalRingHom 0 :=
  RingHom.ext fun z => (S.ev_ι (p z)).trans (RingHom.congr_fun he z)

theorem unit_ι {z : T} (hz : z ∈ S.differences) : IsUnit (S.ι z) := by
  have h : IsUnit (S.ι S.d) := IsLocalization.Away.algebraMap_isUnit S.d
  change IsUnit (S.ι (∏ z ∈ S.finite.toFinset, z)) at h
  rw [map_prod, IsUnit.prod_iff] at h
  exact h z (S.finite.mem_toFinset.mpr hz)

variable [Nontrivial E]

open scoped Classical in
/-- The actual moving line on the smaller neighbourhood. -/
def line : PuncturedLineData S.R where
  holes := S.holes.image S.ι
  aux := S.ι S.aux
  sep := by
    intro i hi j hj hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
    rw [← map_sub]
    exact S.unit_ι ⟨x, .inr hx, y, hy, fun he => hn (congrArg S.ι he), rfl⟩
  clear := by
    intro j hj
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
    rw [← map_sub]
    refine S.unit_ι ⟨_, .inl rfl, y, hy, ?_, rfl⟩
    intro he
    have hy' : q y ∈ (L.holes : Set E) := by rw [← S.central]; exact ⟨y, hy, rfl⟩
    exact (L.clear _ hy').ne_zero (by rw [← S.aux_eq, he, sub_self])

open scoped Classical in
theorem line_holes : (S.line.holes : Set S.R) = S.ι '' (S.holes : Set T) :=
  Finset.coe_image

theorem ev_holes : S.ev '' (S.line.holes : Set S.R) = L.holes := by
  rw [S.line_holes, Set.image_image]
  simpa only [S.ev_ι] using S.central

theorem ev_aux : S.ev S.line.aux = L.aux := (S.ev_ι S.aux).trans S.aux_eq

end MovingSections
end SectionConjecture.LogBound.MarkedCharts
