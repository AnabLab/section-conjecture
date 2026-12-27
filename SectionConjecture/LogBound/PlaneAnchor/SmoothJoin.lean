import SectionConjecture.LogBound.PlaneAnchor.SmoothClock
import SectionConjecture.LogBound.PlaneAnchor.SmoothCuts
import OAI.NumberTheory.Transcendence.Geo.Analytic.Models
import Mathlib.Topology.Path

/-!
# Joining the actual arcs with constant ends

Place the pieces on slightly overlapping open intervals. On the overlap
both pieces take the value of the common vertex. In particular the affine
time formulas hold as germs even at the cuts. The same joined function
can then be differentiated in any of the plane coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Clock

open Set Topology Filter
open scoped unitInterval ContDiff
open OAI.NumberTheory.Transcendence.Analytic

/-- The clock with values in the parameter space of a path. -/
def rest (t : ℝ) : I := ⟨param t, mem t⟩

theorem continuous_rest : Continuous rest :=
  smooth.continuous.subtype_mk _

@[simp] theorem rest_zero : rest 0 = 0 := Subtype.ext zero
@[simp] theorem rest_one : rest 1 = 1 := Subtype.ext one

variable {X : Type} [TopologicalSpace X] {n : ℕ} {p : Fin (n+1) → X}
  (q : ∀ i : Fin n, Path (p i.castSucc) (p i.succ))

private def window : Set ℝ := Ioo (-(1 / 4)) (1 + 1 / 4)

private lemma inside {t : ℝ} (ht : t ∈ Icc 0 1) : window ∈ 𝓝 t :=
  isOpen_Ioo.mem_nhds ⟨lt_of_lt_of_le (by norm_num) ht.1, lt_of_le_of_lt ht.2 (by norm_num)⟩

private lemma adjacent {i j : Fin n} {t : ℝ} (hi : t - i.val ∈ window)
    (hj : t - j.val ∈ window) (h : i < j) :
    q i (rest (t - i.val)) = q j (rest (t - j.val)) := by
  have hlt : (j.val : ℝ) < i.val + 2 := by linarith [hi.2, hj.1]
  have hj' : j.val < i.val + 2 := by exact_mod_cast hlt
  have hsucc : i.val + 1 = j.val := by omega
  have hcast : (i.val : ℝ) + 1 = j.val := by exact_mod_cast hsucc
  have hi' : rest (t - i.val) = 1 := Subtype.ext (right (by linarith [hj.1]))
  have hj'' : rest (t - j.val) = 0 := Subtype.ext (left (by linarith [hi.2]))
  rw [hi', hj'', Path.target, Path.source]
  exact congrArg p (Fin.ext hsucc)

/-- On the union of the windows use any local piece containing the time.
The extension off this neighbourhood plays no role. -/
def join (x : ℝ) : X := by
  classical
  exact if h : ∃ i : Fin n, (n : ℝ) * x - i.val ∈ window then
    q h.choose (rest ((n : ℝ) * x - h.choose.val)) else p 0

private lemma join_eq (i : Fin n) {x : ℝ} (h : (n : ℝ) * x - i.val ∈ window) :
    join q x = q i (rest ((n : ℝ) * x - i.val)) := by
  classical
  have he : ∃ j : Fin n, (n : ℝ) * x - j.val ∈ window := ⟨i, h⟩
  rw [join, dite_eq_left he]
  rcases lt_trichotomy he.choose i with hl | heq | hr
  · exact adjacent q he.choose_spec h hl
  · rw [heq]
  · exact (adjacent q h he.choose_spec hr).symm

/-- The formula on a closed time piece holds in an open neighbourhood. -/
theorem germ (i : Fin n) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∀ᶠ s in 𝓝 t, join q (atTime i s) = q i (rest s) := by
  filter_upwards [inside ht] with s hs
  rw [join_eq q i (by rwa [coord]), coord]

theorem on_piece (i : Fin n) {t : ℝ} (ht : t ∈ Icc 0 1) :
    join q (atTime i t) = q i (rest t) :=
  (germ q i ht).self_of_nhds

private lemma neighbourhood (hn : 0 < n) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∃ i : Fin n, (fun s : ℝ => q i (rest ((n : ℝ) * s - i.val))) =ᶠ[𝓝 x] join q := by
  obtain ⟨i, hi⟩ := cover hn hx
  refine ⟨i, ?_⟩
  have h : Continuous (fun s : ℝ => (n : ℝ) * s - i.val) := by fun_prop
  filter_upwards [h.continuousAt (inside hi)] with s hs
  exact (join_eq q i hs).symm

theorem continuous_join (hn : 0 < n) : ContinuousOn (join q) (Icc 0 1) := by
  intro x hx
  obtain ⟨i, hi⟩ := neighbourhood q hn hx
  have h := (q i).continuous.comp (continuous_rest.comp
    (show Continuous (fun s : ℝ => (n : ℝ) * s - i.val) by fun_prop))
  exact (h.continuousAt.congr hi).continuousWithinAt

/-- Smoothness of the individual arcs in local time gives plot smoothness
of the whole path, including at the initial and final vertices. -/
theorem smooth_join [Plots X] (hn : 0 < n)
    (hs : ∀ i t, SmoothAt (fun s => q i (rest s)) t) :
    SmoothOn (join q) (Icc 0 1) := by
  intro x hx
  obtain ⟨i, hi⟩ := neighbourhood q hn hx
  have h : ContDiff ℝ ∞ (fun s : ℝ => (n : ℝ) * s - i.val) := by fun_prop
  exact ((hs i _).comp (smoothAt_of_contDiff h)).congr hi

end SectionConjecture.LogBound.PlaneAnchor.Clock
