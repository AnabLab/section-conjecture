/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Coinduced
public import SectionConjecture.Ported.TauCeti.GroupTheory.GroupAction.PiTransport

/-!
# Coinduction for a transitive family of factors

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/RepresentationTheory/Coinduced.lean`.
Only the coinduction criterion for a stabilizer is included.
-/

public section

open CategoryTheory

namespace TauCeti

variable {G P ι : Type*} [Group G] [MulAction G P] {p : ι → P} {M : ι → Type*}
  (T : ∀ (g : G) {i j : ι}, p j = g • p i → M i ≃ M j) {w : ι}

/-- **Coinduction from a stabilizer.** Let `B` be a representation of `G` that decomposes as a
product `∏_{i : ι} M i` on which `g` carries the factor at `i` to the factor at `j` along
`T g : M i ≃ M j` whenever `p j = g • p i`, and let `A` be a representation of the stabilizer of
`p w` whose underlying type is identified with `M w`, the action of the stabilizer being given by
`T`. If `G` permutes the factors transitively, every element of `G` carries some factor to `w`,
and the transport maps compose, then the map `B ⟶ Coind A` adjoint to the projection
`f : B ⟶ A` to the factor at `w` is bijective. -/
theorem resCoindToHom_bijective_of_transport {k : Type*} [CommRing k] {B : Rep k G}
    {A : Rep k (MulAction.stabilizer G (p w))}
    (f : Rep.res (MulAction.stabilizer G (p w)).subtype B ⟶ A) (e : B ≃ ∀ i, M i)
    (he : ∀ (g : G) (x : B) {i j : ι} (h : p j = g • p i), e (B.ρ g x) j = T g h (e x i))
    (eA : A ≃ M w) (hf : ∀ x, eA (f.hom x) = e x w)
    (hA : ∀ (d : MulAction.stabilizer G (p w)) (a : A),
      eA (A.ρ d a) = T d (MulAction.mem_stabilizer_iff.mp d.2).symm (eA a))
    (hT : ∀ (g g' : G) {i j k : ι} (h : p j = g • p i) (h' : p k = g' • p j) (a : M i),
      T g' h' (T g h a) = T (g' * g) (by rw [h', h, mul_smul]) a)
    (htrans : ∀ i, ∃ g : G, p w = g • p i) (hsurj : ∀ g : G, ∃ i, p w = g • p i) :
    Function.Bijective (Rep.resCoindToHom _ B A f).hom := by
  refine ⟨fun x x' h ↦ e.eq_of_forall_transport_component_eq T he htrans fun g ↦ ?_,
    fun F ↦ ?_⟩
  · rw [← hf, ← hf]
    exact congrArg (fun F ↦ eA (F.1 g)) h
  obtain ⟨x, hx⟩ := e.exists_forall_transport_component_eq T he hT htrans hsurj
    (fun g ↦ eA (F.1 g)) fun d hd g ↦ by
      have hF := F.2 ⟨d, MulAction.mem_stabilizer_iff.mpr hd.symm⟩ g
      simp only [Subgroup.subtype_apply] at hF
      rw [hF, hA]
  exact ⟨x, Subtype.ext <| funext fun g ↦ eA.injective <| (hf _).trans (hx g)⟩

end TauCeti
