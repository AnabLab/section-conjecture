import Mathlib.Topology.Algebra.Group.Quotient
import SectionConjecture.PartI.NormalizerSection
import TauCeti.Topology.Algebra.Group.Profinite.Section

/-!
# Descending a section along an open subgroup

Draft Lemma 8.2 (`lem:graph`, cutjoint.tex l.156–162) descends a geometrically abelian section
from `G_K` to `G_E`, for a subfield `E ⊆ K`, by a normalizer argument: "In the geometrically
abelian arithmetic fundamental group over `F`, the normalizer of `s_L(G_L)` maps onto `G_F` …
Thus the normalizer itself is the image of a section over `F`".

This file gives the group theory behind it. Let `pE : PE → GE` be a continuous surjection of
profinite groups and `D` a closed normal subgroup of `PE` in its kernel (in the application,
`PE = π₁` over `E` and `D` the closure of the commutator subgroup of the geometric fundamental
group). Let `γ : G → GE` be a continuous injection (`G = G_K ⊆ G_E`) and `u : G → PE` a
continuous lift of `γ` that is a homomorphism modulo `D`. Let `H ⊆ γ(G)` be a closed normal
subgroup of `GE`. Suppose that
* no element of the kernel outside `D` commutes with `u` over `γ⁻¹(H)` modulo `D`, and
* every element of `PE` conjugates `u` over `γ⁻¹(H)` into a conjugate of `u` by a kernel element,
  modulo `D`.

Then there is a continuous section `fE` of `pE`, a homomorphism modulo `D`, with `fE ∘ γ = u`
modulo `D` (`exists_descended_section`).

The proof. In `Q = PE ⧸ D`, the image of `u` over `H` is a subgroup whose normalizer maps onto
`GE` and meets the kernel trivially, so it is the image of a continuous section `t`
(`exists_continuous_section_of_normalizer`). The two sections `t ∘ γ` and `u` of `Q` over `G`
agree over `γ⁻¹(H)`, hence everywhere, by the centralizer condition. Finally `t` lifts
continuously to `PE` (`TauCeti.exists_continuous_section`).
-/

namespace SectionConjecture.PartI

section Normalizer

variable {Q GE : Type*} [Group Q] [Group GE] (π : Q →* GE) {H : Subgroup GE} [H.Normal]
  (s : H →* Q)

/-- An element that conjugates the image of a section over a normal subgroup into itself
normalizes it. -/
theorem mem_normalizer_range_of_conj (hs : ∀ h, π (s h) = h) {q : Q}
    (hq : ∀ h : H, q * s h * q⁻¹ ∈ s.range) : q ∈ Subgroup.normalizer (s.range : Set Q) := by
  refine Subgroup.mem_normalizer_iff.mpr fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · obtain ⟨h, rfl⟩ := hw
    exact hq h
  · obtain ⟨h', hh'⟩ := hw
    have hh'π : (h' : GE) = π q * π w * (π q)⁻¹ := by
      rw [← hs h', hh', map_mul, map_mul, map_inv]
    have hπ : π w ∈ H := by
      have h1 := Subgroup.Normal.conj_mem inferInstance (h' : GE) h'.2 (π q)⁻¹
      rwa [hh'π, inv_inv, show (π q)⁻¹ * (π q * π w * (π q)⁻¹) * π q = π w by group] at h1
    obtain ⟨h'', hh''⟩ := hq ⟨π w, hπ⟩
    have he : h'' = h' := Subtype.ext <| by
      rw [← hs h'', hh'', hh'π, map_mul, map_mul, map_inv, hs]
    refine ⟨⟨π w, hπ⟩, ?_⟩
    have h2 : q * s ⟨π w, hπ⟩ * q⁻¹ = q * w * q⁻¹ := by rw [← hh'', ← hh', he]
    simpa using h2

end Normalizer

variable {PE G GE : Type*} [Group PE] [Group G] [Group GE]
  [TopologicalSpace PE] [IsTopologicalGroup PE] [CompactSpace PE] [TotallyDisconnectedSpace PE]
  [TopologicalSpace G] [CompactSpace G] [TopologicalSpace GE] [T2Space GE]

/-- **Descent of a section by the normalizer argument** (draft Lemma 8.2, `lem:graph`,
cutjoint.tex l.156–162). Let `pE : PE → GE` be a continuous surjection of profinite groups, `D` a
closed normal subgroup of `PE` in its kernel, `γ : G → GE` a continuous injection from a compact
group, and `u : G → PE` a continuous lift of `γ` that is a homomorphism modulo `D`. Let `H ⊆ γ(G)`
be a closed normal subgroup of `GE`. Suppose that no element of the kernel outside `D` commutes
with `u` over `γ⁻¹(H)` modulo `D`, and that each `y ∈ PE` conjugates `u` over `γ⁻¹(H)` into a
conjugate of `u` by a kernel element `z`, modulo `D`. Then `u` descends: there is a continuous
section `fE` of `pE`, a homomorphism modulo `D`, with `fE ∘ γ = u` modulo `D`.

The proof is the normalizer argument in `PE ⧸ D` (`exists_continuous_section_of_normalizer`),
followed by uniqueness of the extension from `γ⁻¹(H)` to `G` (as in `conj_eq_of_conj_on_normal`)
and a continuous lift to `PE` (`TauCeti.exists_continuous_section`). -/
theorem exists_descended_section (pE : PE →* GE) (hpE : Continuous pE)
    (hsurj : Function.Surjective pE) (D : Subgroup PE) [D.Normal] (hD : IsClosed (D : Set PE))
    (hDle : D ≤ pE.ker) (γ : G →* GE) (hγ : Function.Injective γ) (hγc : Continuous γ)
    (u : G → PE) (hu : Continuous u) (hres : ∀ g, pE (u g) = γ g)
    (hab : ∀ g h, u (g * h) * (u g * u h)⁻¹ ∈ D)
    (H : Subgroup GE) [H.Normal] (hHc : IsClosed (H : Set GE)) (hHle : H ≤ γ.range)
    (hcent : ∀ a ∈ pE.ker, (∀ g, γ g ∈ H → a * u g * a⁻¹ * (u g)⁻¹ ∈ D) → a ∈ D)
    (hnorm : ∀ y : PE, ∃ z ∈ pE.ker, ∀ g g', γ g ∈ H → γ g' = pE y * γ g * (pE y)⁻¹ →
      y * u g * y⁻¹ * (z * u g' * z⁻¹)⁻¹ ∈ D) :
    ∃ fE : GE → PE, Continuous fE ∧ (∀ x, pE (fE x) = x) ∧
      (∀ x y, fE (x * y) * (fE x * fE y)⁻¹ ∈ D) ∧ ∀ g, u g * (fE (γ g))⁻¹ ∈ D := by
  have : IsClosed (D : Set PE) := hD
  let Q := PE ⧸ D
  let πQ : Q →* GE := QuotientGroup.lift D pE hDle
  have hπQ (y : PE) : πQ (y : Q) = pE y := QuotientGroup.lift_mk' _ _ _
  have hπQc : Continuous πQ :=
    (QuotientGroup.isQuotientMap_mk D).continuous_iff.mpr (by
      convert hpE using 1
      exact funext hπQ)
  have hmk (a b : PE) : (a : Q) = b ↔ a * b⁻¹ ∈ D := by
    rw [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]
  -- `u` is a homomorphism to `Q`.
  have hu1 : u 1 ∈ D := by
    have h := hab 1 1
    rw [one_mul, show u 1 * (u 1 * u 1)⁻¹ = (u 1)⁻¹ by group] at h
    exact D.inv_mem_iff.mp h
  let u₂ : G →* Q :=
    { toFun := fun g ↦ (u g : Q)
      map_one' := (QuotientGroup.eq_one_iff _).mpr hu1
      map_mul' := fun g h ↦ by
        rw [← QuotientGroup.mk_mul, hmk]
        exact hab g h }
  have hu₂ (g : G) : u₂ g = (u g : Q) := rfl
  have hπu₂ (g : G) : πQ (u₂ g) = γ g := by rw [hu₂, hπQ, hres]
  -- The section `s` over `H`.
  let ψ := (MonoidHom.ofInjective hγ).symm
  let s : H →* Q := u₂.comp (ψ.toMonoidHom.comp (Subgroup.inclusion hHle))
  have hψ (g : G) (hg : γ g ∈ H) : ψ (Subgroup.inclusion hHle ⟨γ g, hg⟩) = g :=
    (MulEquiv.symm_apply_eq _).mpr (Subtype.ext rfl)
  have hsγ (g : G) (hg : γ g ∈ H) : s ⟨γ g, hg⟩ = u₂ g := by
    change u₂ (ψ (Subgroup.inclusion hHle ⟨γ g, hg⟩)) = u₂ g
    rw [hψ g hg]
  have hHγ (h : H) : ∃ g, ∃ hg : γ g ∈ H, h = ⟨γ g, hg⟩ := by
    obtain ⟨g, hg⟩ := hHle h.2
    exact ⟨g, hg ▸ h.2, Subtype.ext hg.symm⟩
  have hs (h : H) : πQ (s h) = h := by
    obtain ⟨g, hg, rfl⟩ := hHγ h
    rw [hsγ g hg, hπu₂]
  have hrange : (s.range : Set Q) = (fun g ↦ (u g : Q)) '' (γ ⁻¹' (H : Set GE)) := by
    ext q
    constructor
    · rintro ⟨h, rfl⟩
      obtain ⟨g, hg, rfl⟩ := hHγ h
      exact ⟨g, hg, (hsγ g hg).symm⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨γ g, hg⟩, hsγ g hg⟩
  have hS : IsClosed (s.range : Set Q) := by
    rw [hrange]
    exact ((hHc.preimage hγc).isCompact.image
      (QuotientGroup.continuous_mk.comp hu)).isClosed
  -- The centralizer condition in `Q`.
  have hcentQ : ∀ a ∈ πQ.ker, (∀ h, a * s h = s h * a) → a = 1 := by
    intro a ha hc
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective a
    have hb : b ∈ pE.ker := by
      rw [MonoidHom.mem_ker, ← hπQ]
      exact ha
    refine (QuotientGroup.eq_one_iff b).mpr (hcent b hb fun g hg ↦ ?_)
    have h := hc ⟨γ g, hg⟩
    rw [hsγ g hg, hu₂, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hmk] at h
    rwa [show b * u g * b⁻¹ * (u g)⁻¹ = b * u g * (u g * b)⁻¹ by group]
  -- Every element of `GE` lifts to the normalizer.
  have hnormQ : ∀ x, ∃ q ∈ Subgroup.normalizer (s.range : Set Q), πQ q = x := by
    intro x
    obtain ⟨y, rfl⟩ := hsurj x
    obtain ⟨z, hz, hzD⟩ := hnorm y
    refine ⟨((z⁻¹ * y : PE) : Q), mem_normalizer_range_of_conj πQ s hs fun h ↦ ?_, ?_⟩
    · obtain ⟨g, hg, rfl⟩ := hHγ h
      have hc : pE y * γ g * (pE y)⁻¹ ∈ H :=
        Subgroup.Normal.conj_mem inferInstance _ hg (pE y)
      obtain ⟨g', hg'⟩ := hHle hc
      refine ⟨⟨γ g', hg' ▸ hc⟩, ?_⟩
      rw [hsγ g' (hg' ▸ hc), hsγ g hg, hu₂, hu₂, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
        ← QuotientGroup.mk_mul, hmk]
      have h1 := hzD g g' hg hg'
      have h2 := Subgroup.Normal.conj_mem inferInstance _ h1 z⁻¹
      convert D.inv_mem h2 using 1
      group
    · rw [hπQ, map_mul, map_inv, MonoidHom.mem_ker.mp hz, inv_one, one_mul]
  obtain ⟨t, htc, ht, hts⟩ :=
    exists_continuous_section_of_normalizer πQ s hπQc hS hs hcentQ hnormQ
  -- `t ∘ γ = u` in `Q`.
  have htγ (g : G) : t (γ g) = u₂ g := by
    let a := (u₂ g)⁻¹ * t (γ g)
    have ha : a ∈ πQ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, ht, hπu₂, inv_mul_cancel]
    have hc : ∀ h, a * s h = s h * a := by
      intro h
      obtain ⟨k, hk, rfl⟩ := hHγ h
      have hgk : γ (g * k * g⁻¹) ∈ H := by
        rw [map_mul, map_mul, map_inv]
        exact Subgroup.Normal.conj_mem inferInstance _ hk (γ g)
      have e1 := hts ⟨γ (g * k * g⁻¹), hgk⟩
      have e2 := hts ⟨γ k, hk⟩
      rw [hsγ _ hgk] at e1
      rw [hsγ _ hk] at e2
      change t (γ (g * k * g⁻¹)) = _ at e1
      change t (γ k) = _ at e2
      rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, e2]
        at e1
      rw [hsγ _ hk]
      calc (u₂ g)⁻¹ * t (γ g) * u₂ k
          = (u₂ g)⁻¹ * (t (γ g) * u₂ k * (t (γ g))⁻¹) * t (γ g) := by group
        _ = (u₂ g)⁻¹ * (u₂ g * u₂ k * (u₂ g)⁻¹) * t (γ g) := by rw [e1]
        _ = u₂ k * ((u₂ g)⁻¹ * t (γ g)) := by group
    exact (inv_mul_eq_one.mp (hcentQ a ha hc)).symm
  -- Lift `t` continuously to `PE`.
  obtain ⟨σ, hσc, hσ, -⟩ := TauCeti.exists_continuous_section D hD
  have hσt (x : GE) : ((σ (t x) : PE) : Q) = t x := hσ (t x)
  refine ⟨fun x ↦ σ (t x), hσc.comp htc, fun x ↦ ?_, fun x y ↦ ?_, fun g ↦ ?_⟩
  · rw [← hπQ, hσt, ht]
  · rw [← hmk, QuotientGroup.mk_mul, hσt, hσt, hσt, map_mul]
  · rw [← hmk, hσt, htγ, hu₂]
