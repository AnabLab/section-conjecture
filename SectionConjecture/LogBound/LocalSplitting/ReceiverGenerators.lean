import SectionConjecture.LogBound.LocalSplitting.ReceiverSystem

/-!
# The finite system for the Taylor maps of a chart

Include the formal variables among the generators of the algebra of
series. In this way the argument applies both to a chart with frozen
coordinates and to a chart with additional unused variables.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver

open InverseChart MvPowerSeries

variable {F Z k R I T : Type} [Field F] [CommRing k] [CommRing R]
  [Algebra (MvPolynomial I k) R]

/-- On the ground ring the map is constant. The coordinate variables
are sent to constants plus at most one variable. -/
structure OnChart (k I : Type) [CommRing k] [Algebra (MvPolynomial I k) R]
    (f : R →+* MvPowerSeries Z F) : Prop where
  ground : ∀ a : k, ∃ c : F, f (algebraMap (MvPolynomial I k) R (MvPolynomial.C a)) = C c
  coord : ∀ i : I, ∃ (c : F) (t : Option Z),
    f (algebraMap (MvPolynomial I k) R (MvPolynomial.X i)) = C c + t.elim 0 X

namespace OnChart

variable {f : R →+* MvPowerSeries Z F} (h : OnChart k I f) (u : T → R)

/-- With the formal variables included. -/
def tuple (f : R →+* MvPowerSeries Z F) (u : T → R) : Z ⊕ T → MvPowerSeries Z F :=
  Sum.elim X (f ∘ u)

include h in
theorem mem (hu : Algebra.adjoin (MvPolynomial I k) (Set.range u) = ⊤) (a : R) :
    f a ∈ Algebra.adjoin F (Set.range (tuple f u)) := by
  let A := Algebra.adjoin F (Set.range (tuple f u))
  have hh : a ∈ Algebra.adjoin (MvPolynomial I k) (Set.range u) := by simp [hu]
  refine Algebra.adjoin_induction (p := fun b _ => f b ∈ A) ?_ ?_ ?_ ?_ hh
  · rintro _ ⟨i, rfl⟩
    exact Algebra.subset_adjoin ⟨.inr i, rfl⟩
  · intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨j, hj⟩ := h.ground c
      rw [hj]
      exact A.algebraMap_mem j
    | add p q hp hq =>
      rw [map_add, map_add]
      exact A.add_mem hp hq
    | mul_X p i hp =>
      obtain ⟨c, t, ht⟩ := h.coord i
      rw [map_mul, map_mul, ht]
      refine A.mul_mem hp (A.add_mem (A.algebraMap_mem c) ?_)
      cases t with
      | none => exact A.zero_mem
      | some j => exact Algebra.subset_adjoin ⟨.inl j, rfl⟩
  · intro x y _ _ hx hy
    rw [map_add]
    exact A.add_mem hx hy
  · intro x y _ _ hx hy
    rw [map_mul]
    exact A.mul_mem hx hy

/-- Remove the constant terms from a tuple of formal series. -/
def centred (w : T → MvPowerSeries Z F) (i : T) := w i - C (constantCoeff (w i))

@[simp] theorem centred_zero (w : T → MvPowerSeries Z F) (i : T) :
    constantCoeff (centred w i) = 0 := by simp [centred]

variable [Fintype Z] [Fintype T] [Algebra.FormallyUnramified (MvPolynomial I k) R]

include h in
theorem system (hu : Algebra.adjoin (MvPolynomial I k) (Set.range u) = ⊤) :
    ∃ S : InverseChart.System F Z (Z ⊕ T), S.Solves X (centred (tuple f u)) := by
  let A := Algebra.adjoin F (Set.range (tuple f u))
  let y (i : Z ⊕ T) : A := ⟨tuple f u i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let x (j : Z) := y (.inl j)
  let p := f.codRestrict A (h.mem u hu)
  let q : A →ₐ[F] F := { constantCoeff.comp A.val.toRingHom with
    commutes' := fun c => constantCoeff_C (σ := Z) c }
  have hx (j : Z) : q (x j) = 0 := constantCoeff_X _
  have hy : Algebra.adjoin F (Set.range y) = ⊤ := by
    have he : Set.range y = Subtype.val ⁻¹' Set.range (tuple f u) := by
      ext z
      exact ⟨fun ⟨i, hi⟩ => ⟨i, congrArg Subtype.val hi⟩, fun ⟨i, hi⟩ => ⟨i, Subtype.ext hi⟩⟩
    rw [he]
    exact Algebra.adjoin_adjoin_coe_preimage
  have hm (a : R) : (diff q (p a)).val ∈ relations q x := by
    let m := Ideal.Quotient.mk (relations q x)
    let w := p.comp (algebraMap (MvPolynomial I k) R)
    have he : m.comp w = m.comp ((algebraMap F A).comp (q.toRingHom.comp w)) := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
      · obtain ⟨b, hb⟩ := h.ground c
        have he : w (MvPolynomial.C c) = algebraMap F A b := Subtype.ext hb
        change m (w _) = m (algebraMap F A (q (w _)))
        rw [he, AlgHom.commutes]
        rfl
      · obtain ⟨b, t, ht⟩ := h.coord i
        have he : w (MvPolynomial.X i) = algebraMap F A b + t.elim 0 x := by
          cases t <;> exact Subtype.ext ht
        change m (w _) = m (algebraMap F A (q (w _)))
        have hq : q (t.elim 0 x) = 0 := by cases t <;> simp [hx]
        have ht' : m (t.elim 0 x) = 0 := by
          apply Ideal.Quotient.eq_zero_iff_mem.mpr
          cases t with
          | none => exact Ideal.zero_mem _
          | some j => exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_range_self j))
        rw [he, map_add q, AlgHom.commutes, hq, add_zero, map_add m, ht', add_zero]
        rfl
    exact in_relations (B := MvPolynomial I k) q x p
      (fun b => Ideal.Quotient.eq.mp (RingHom.congr_fun he b)) a
  have hd (i : Z ⊕ T) : (diff q (y i)).val ∈ relations q x := by
    cases i with
    | inl j =>
      change (diff q (x j)).val ∈ _
      rw [diff_val, hx, map_zero, sub_zero]
      exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_range_self j))
    | inr i => exact hm (u i)
  obtain ⟨S, hs⟩ := exists_system q x y hy hx hd
  exact ⟨S, hs.map A.val⟩

end OnChart
end SectionConjecture.LogBound.LocalSplitting.Receiver
