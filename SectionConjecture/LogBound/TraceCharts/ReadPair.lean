import SectionConjecture.LogBound.TraceCharts.ReadPoint
import SectionConjecture.LogBound.TraceCharts.SharedRead

/-!
# The ordinary Taylor reading on the paired chart

Trperiod 981–1013. Restrict a single reading to the pair before
adding. Its two families of coordinates are the actual increments
from the same power series substitution.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence LocalSplitting Receiver MovingGates
open LocalSplitting.Receiver.Pullback Filter Topology Specialize VolumeComparison Puiseux
open scoped Classical

variable {k A D I Z J : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] [CommRing D]
  (m : D →+* A) (E : Type) [CommRing E] [Algebra D E] [Algebra.Etale D E]
  (w : I → A) (he : (MvPolynomial.aeval (R := k) w).toRingHom.Etale)
  {q : Cover m E →+* qbar} {η : I → Option Z}
  [Fintype Z] [Fintype J] {d : Axes J} {F : IntermediateField ℚ qbar}
  (u : Axes.Inputs d F Z) (τ : qbar →+* ℂ)

local notation "inc" => algebraMap A (Cover m E)

include he in
/-- The pair point moves continuously in each section, restricts to
the base of the translated cover, and reads the prescribed slots. -/
theorem exists_read_pair (hf : ∀ i, (u.val i).support.Finite)
    (x : A →ₐ[k] ℂ) (hx : (τ.comp q).comp inc = x.toRingHom) :
    letI := coordinates (k := k) m E w
    ∀ l : Receiver.Lift k q η, ∃ b : (J → ℂ) → A →ₐ[k] ℂ, b 0 = x ∧
      (∀ r, ContinuousAt (fun z => b z r) 0) ∧
      (∀ z, (b z).toRingHom = (readPoint l u τ z).comp inc) ∧
      (∀ z, (b z).toRingHom.comp m =
        ((readPoint l u τ z).comp (fromCover m E)).comp (algebraMap D E)) ∧
      ∀ᶠ z in 𝓝 (0 : J → ℂ), ∀ i,
        b z (w i) = x (w i) + (η i).elim 0 (fun j => eval τ z (u.val j)) := by
  let := coordinates (k := k) m E w
  have := cover_etale m E w he
  intro l
  have hconst (c : k) :
      algebraMap (MvPolynomial I k) (Cover m E) (MvPolynomial.C c) =
        inc (algebraMap k A c) := by
    change inc (MvPolynomial.aeval w (MvPolynomial.C c)) = _
    rw [MvPolynomial.aeval_C]
  let b (z : J → ℂ) : A →ₐ[k] ℂ :=
    ⟨(readPoint l u τ z).comp inc, fun c => by
      have h := readPoint_ground l u τ z c
      change readPoint l u τ z _ = τ (q (algebraMap _ _ (MvPolynomial.C c))) at h
      rw [hconst] at h
      exact h.trans ((RingHom.congr_fun hx _).trans (x.commutes c))⟩
  obtain ⟨S, ho, hs, hd, ha⟩ := readPoint_near l u τ hf (z₀ := 0) (fun _ _ => rfl)
  refine ⟨b, ?_, ?_, fun _ => rfl, ?_, ?_⟩
  · apply AlgHom.ext
    intro r
    change readPoint l u τ 0 (inc r) = x r
    rw [readPoint_zero l u τ (z := 0) (fun _ _ => rfl)]
    exact RingHom.congr_fun hx r
  · intro r
    exact (hd (inc r)).continuousOn.continuousAt (ho.mem_nhds hs)
  · intro z
    apply RingHom.ext
    intro r
    refine congrArg (readPoint l u τ z) ?_
    let := m.toAlgebra
    exact Algebra.TensorProduct.algebraMap_apply' (A := A) (B := E) r
  · filter_upwards [ho.mem_nhds hs] with z hz i
    have hi : coord k (Cover m E) i = inc (w i) := by
      change inc (MvPolynomial.aeval w (MvPolynomial.X i)) = _
      rw [MvPolynomial.aeval_X]
    have h := readPoint_coord l u τ (ha z hz) i
    rw [hi] at h
    exact h.trans (congrArg (· + _) (RingHom.congr_fun hx (w i)))

end SectionConjecture.LogBound.TraceCharts
