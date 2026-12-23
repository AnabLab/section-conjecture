import SectionConjecture.LogBound.Radii.Characters

/-!
# Extending a marking without further losses

Lemma C.1 (`lem:onedisk`). The map `r` restricts to a smaller
disk and `k` evaluates at the centre. The same restriction works
for every factor of a product of covers.
-/

namespace SectionConjecture.LogBound.Radii

noncomputable section

variable {A B S K : Type} [CommRing A] [CommRing B] [CommRing S] [CommRing K]
  [Algebra A B] {r : A →+* S} {k : S →+* K} {n : ℕ}

/-- A marking at the centre determines one and only one section
on the specified smaller disk. -/
def Extends (B : Type) [CommRing B] [Algebra A B] (r : A →+* S) (k : S →+* K) : Prop :=
  ∀ x : B →+* K, Over (k.comp r) x →
    ∃! g : B →+* S, Over r g ∧ k.comp g = x

/-- A prescribed root at the centre determines the section of a double
cover given by a square-root equation, including when it splits. -/
theorem SquarePresentation.extends {f : A} {y : B} (h : SquarePresentation f y)
    (root : ∀ z : K, z ^ 2 = k (r f) → ∃! w : S, w ^ 2 = r f ∧ k w = z) :
    Extends B r k := by
  intro x hx
  have hz : (x y) ^ 2 = k (r f) := by
    rw [← map_pow, h.1, hx]
    rfl
  obtain ⟨w, ⟨hw, hwx⟩, unique⟩ := root (x y) hz
  obtain ⟨g, ⟨hg, hgy⟩, hg'⟩ := h.2 S r w hw
  refine ⟨g, ⟨hg, ?_⟩, ?_⟩
  · apply (h.2 K (k.comp r) (x y) hz).unique
    · exact ⟨fun a => congrArg k (hg a), by rw [RingHom.comp_apply, hgy, hwx]⟩
    · exact ⟨hx, rfl⟩
  · rintro g' ⟨h', hx'⟩
    refine hg' g' ⟨h', unique (g' y) ⟨?_, ?_⟩⟩
    · rw [← map_pow, h.1, h']
    · exact DFunLike.congr_fun hx' y

/-- Extend the restrictions of the marking in parallel. Uniqueness on
the base point and on the disk both use the product property. -/
theorem IsProduct.extends {Q : Fin n → Subalgebra A B} (h : IsProduct Q)
    (each : ∀ i, Extends (Q i) r k) : Extends B r k := by
  intro x hx
  let t (i : Fin n) := x.comp (Q i).val.toRingHom
  have ht (i : Fin n) : Over (k.comp r) (t i) := fun a => hx a
  choose u hu huv using fun i => (each i (t i) (ht i)).exists
  obtain ⟨g, ⟨hg, hgi⟩, uniq⟩ := h S r u hu
  refine ⟨g, ⟨hg, ?_⟩, ?_⟩
  · apply (h K (k.comp r) t ht).unique
    · refine ⟨fun a => congrArg k (hg a), fun i b => ?_⟩
      rw [RingHom.comp_apply, hgi]
      exact DFunLike.congr_fun (huv i) b
    · exact ⟨hx, fun _ _ => rfl⟩
  · rintro g' ⟨h', hx'⟩
    refine uniq g' ⟨h', fun i b => ?_⟩
    have he : g'.comp (Q i).val.toRingHom = u i := by
      apply (each i (t i) (ht i)).unique
      · exact ⟨fun a => h' a, by rw [← RingHom.comp_assoc, hx']⟩
      · exact ⟨hu i, huv i⟩
    exact DFunLike.congr_fun he b

end
end SectionConjecture.LogBound.Radii
