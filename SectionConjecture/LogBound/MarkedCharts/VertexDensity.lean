import SectionConjecture.LogBound.TorusCharts.VertexChoice
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Simultaneous approximation inside the chosen rational chart

Trmark 163–186. For a finite set of distinct readings into the complex
numbers, the closure of the table is a subring. Constant Gaussian
rationals supply all constant vectors in the closure. Products of
two-point separators then recover every single coordinate.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts

open Set

variable {R J : Type} [CommRing R] (x : J → R →+* ℂ)

theorem dense_table [Finite J] (sep : Function.Injective x)
    (rat : ∀ r : ℚ, ∃ a : R, ∀ j, x j a = r)
    (imag : ∃ a : R, ∀ j, x j a = Complex.I) :
    DenseRange (fun a : R => fun j => x j a) := by
  classical
  let := Fintype.ofFinite J
  let A : Subring (J → ℂ) := (RingHom.pi x).range.topologicalClosure
  have point (a : R) : (fun j => x j a) ∈ A :=
    Subring.le_topologicalClosure _ ⟨a, rfl⟩
  have const (z : ℂ) : (fun _ : J => z) ∈ A := by
    let g (u : ℝ × ℝ) := (u.1 : ℂ) + u.2 * Complex.I
    have hg : Function.Surjective g := fun w => ⟨(w.re, w.im), Complex.re_add_im w⟩
    have h := Rat.denseRange_cast (𝕜 := ℝ)
    have hd := hg.denseRange.comp (h.prodMap h) (by unfold g; fun_prop)
    have closed : IsClosed {w : ℂ | (fun _ : J => w) ∈ A} :=
      (Subring.isClosed_topologicalClosure _).preimage
        (show Continuous (fun w : ℂ => fun _ : J => w) from continuous_pi fun _ => continuous_id)
    refine closure_minimal ?_ closed (hd z)
    rintro _ ⟨⟨p, q⟩, rfl⟩
    obtain ⟨u, hu⟩ := rat p
    obtain ⟨v, hv⟩ := rat q
    obtain ⟨i, hi⟩ := imag
    have eq : (fun j => x j (u + v * i)) =
        fun _ : J => g ((p : ℝ), (q : ℝ)) := by funext j; simp [hu, hv, hi, g]
    change (fun _ : J => g ((p : ℝ), (q : ℝ))) ∈ A
    rw [← eq]
    exact point _
  have two (i j : J) (hne : j ≠ i) : ∃ f ∈ A, f i = 1 ∧ f j = 0 := by
    obtain ⟨a, ha⟩ : ∃ a, x i a ≠ x j a := by
      by_contra! h
      exact hne (sep (RingHom.ext fun a => (h a).symm))
    refine ⟨_, A.mul_mem (A.sub_mem (point a) (const (x j a))) (const (x i a - x j a)⁻¹),
      ?_, ?_⟩
    · exact mul_inv_cancel₀ (sub_ne_zero.mpr ha)
    · simp
  intro y
  change y ∈ A
  rw [← Finset.univ_sum_single y]
  refine A.sum_mem fun i _ => ?_
  have every (j : J) : ∃ f ∈ A, f i = 1 ∧ (j ≠ i → f j = 0) := by
    by_cases h : j = i
    · exact ⟨1, A.one_mem, rfl, fun ne => (ne h).elim⟩
    obtain ⟨f, hf, hi, hj⟩ := two i j h
    exact ⟨f, hf, hi, fun _ => hj⟩
  choose f hf hi hj using every
  have eq : (fun _ : J => y i) * ∏ j, f j = Pi.single i (y i) := by
    funext j
    rw [Pi.mul_apply, Finset.prod_apply]
    rcases eq_or_ne j i with rfl | ne
    · simp [hi]
    · rw [Finset.prod_eq_zero (f := fun c => f c j) (Finset.mem_univ j) (hj j ne), mul_zero, Pi.single_eq_of_ne ne]
  rw [← eq]
  exact A.mul_mem (const _) (A.prod_mem fun j _ => hf j)


/-- Finitely many witnesses separate all distinct readings. These elements
can be requested before the line model and the auxiliary paths are chosen. -/
theorem dense_extra [Finite J] (sep : Function.Injective x)
    (imag : ∃ a : R, ∀ j, x j a = Complex.I) :
    ∃ s : Set R, s.Finite ∧ ∀ C : Subring R, s ⊆ C → (ℚ →+* C) →
      DenseRange (fun a : C => fun j => x j a.val) := by
  classical
  have pick (p : J × J) : ∃ a : R, x p.1 a = x p.2 a → p.1 = p.2 := by
    by_cases h : p.1 = p.2
    · exact ⟨0, fun _ => h⟩
    by_contra! hn
    exact h (sep (RingHom.ext fun a => (hn a).1))
  choose w hw using pick
  obtain ⟨u, hu⟩ := imag
  refine ⟨insert u (range w), (finite_range w).insert u, ?_⟩
  intro C mem q
  let y (j) := (x j).comp C.subtype
  have inj : Function.Injective y := by
    intro i j eq
    exact hw (i, j) (RingHom.congr_fun eq ⟨_, mem (.inr ⟨(i, j), rfl⟩)⟩)
  refine dense_table y inj (fun r => ⟨q r, fun j => ?_⟩) ⟨⟨u, mem (.inl rfl)⟩, hu⟩
  exact map_ratCast ((y j).comp q) r

variable {E A : Type} [CommRing E] [CommRing A]

/-- The subring of the original spread whose images on the lifted
base occur on the rational chart. No descent of arbitrary elements
of the lifted algebra is used. -/
def available (base : R →+* E) (incl : A →+* E) : Subring R :=
  incl.range.comap base

def availableRat (base : R →+* E) (incl : A →+* E) (u : ℚ →+* R) (v : ℚ →+* A) :
    ℚ →+* available base incl :=
  u.codRestrict (available base incl) fun q =>
    ⟨v q, RingHom.congr_fun (Subsingleton.elim (incl.comp v) (base.comp u)) q⟩

end SectionConjecture.LogBound.MarkedCharts
