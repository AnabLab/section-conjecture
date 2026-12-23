import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Group
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Descent of sections through normalizers

In the proof of draft Lemma 8.2 (`lem:graph`, "Descending the tests") a section `s` over
`G_L` of the geometrically abelian fundamental group over `F` is descended to `G_F`:

> In the geometrically abelian arithmetic fundamental group over `F`, the normalizer of
> `s_L(G_L)` maps onto `G_F` since conjugation by a lift of any element can be corrected by a
> geometric conjugation. Its geometric kernel centralizes the section and is trivial. Thus the
> normalizer itself is the image of a section over `F`.

We prove this for an arbitrary surjection of groups `π : E → G` and a section `s` over a
subgroup `H ≤ G`. The geometric kernel is `π.ker`. Over compact Hausdorff groups the section
obtained is continuous.
-/

namespace SectionConjecture.PartI

variable {E G : Type*} [Group E] [Group G] (π : E →* G) {H : Subgroup G} (s : H →* E)

/-- The geometric kernel meets the normalizer of the image of a section trivially, when no
nontrivial geometric element centralizes the section (draft Lemma 8.2, `lem:graph`). -/
theorem mem_normalizer_ker_eq_one (hs : ∀ h, π (s h) = h)
    (hcent : ∀ a ∈ π.ker, (∀ h, a * s h = s h * a) → a = 1) {n : E}
    (hn : n ∈ Subgroup.normalizer (s.range : Set E)) (hk : π n = 1) : n = 1 := by
  refine hcent n hk fun h => ?_
  obtain ⟨h', hh'⟩ := ((Subgroup.mem_normalizer_iff.mp hn) (s h)).mp ⟨h, rfl⟩
  have hp := congrArg π hh'
  rw [map_mul, map_mul, map_inv, hk, one_mul, inv_one, mul_one, hs, hs] at hp
  have he : h' = h := Subtype.ext hp
  rw [he] at hh'
  calc n * s h = n * s h * n⁻¹ * n := by group
    _ = s h * n := by rw [← hh']

/-- **The normalizer is the image of a section** (draft Lemma 8.2, `lem:graph`). If every
element of `G` lifts to the normalizer of `s(H)` and the geometric centralizer of the section
is trivial, then the normalizer maps isomorphically onto `G`. Its inverse is a section over
`G` extending `s`. -/
theorem exists_section_of_normalizer (hs : ∀ h, π (s h) = h)
    (hcent : ∀ a ∈ π.ker, (∀ h, a * s h = s h * a) → a = 1)
    (hnorm : ∀ g, ∃ e ∈ Subgroup.normalizer (s.range : Set E), π e = g) :
    ∃ t : G →* E, (∀ g, π (t g) = g) ∧ (∀ h : H, t h = s h) ∧
      ∀ g, t g ∈ Subgroup.normalizer (s.range : Set E) := by
  let N := Subgroup.normalizer (s.range : Set E)
  let r : N →* G := π.comp N.subtype
  have hinj : Function.Injective r := by
    rw [injective_iff_map_eq_one]
    intro n hn
    exact Subtype.ext (mem_normalizer_ker_eq_one π s hs hcent n.2 hn)
  have hsurj : Function.Surjective r := fun g => by
    obtain ⟨e, he, rfl⟩ := hnorm g
    exact ⟨⟨e, he⟩, rfl⟩
  let φ := MulEquiv.ofBijective r ⟨hinj, hsurj⟩
  refine ⟨N.subtype.comp φ.symm.toMonoidHom, fun g => ?_, fun h => ?_, fun g => (φ.symm g).2⟩
  · change r (φ.symm g) = g
    exact φ.apply_symm_apply g
  · have hmem : s h ∈ N := Subgroup.le_normalizer ⟨h, rfl⟩
    have he : φ.symm h = ⟨s h, hmem⟩ := by
      apply φ.injective
      rw [φ.apply_symm_apply]
      exact (hs h).symm
    change (φ.symm h : E) = s h
    rw [he]

variable [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace G]

/-- The normalizer of a closed subgroup is closed. -/
theorem isClosed_normalizer {S : Subgroup E} (hS : IsClosed (S : Set E)) :
    IsClosed (Subgroup.normalizer (S : Set E) : Set E) := by
  have he : (Subgroup.normalizer (S : Set E) : Set E) =
      (⋂ x ∈ S, (fun e => e * x * e⁻¹) ⁻¹' (S : Set E)) ∩
        ⋂ x ∈ S, (fun e => e⁻¹ * x * e) ⁻¹' (S : Set E) := by
    ext e
    simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro he
      refine ⟨fun x hx => (Subgroup.mem_normalizer_iff.mp he x).mp hx, fun x hx => ?_⟩
      have hi := (Subgroup.normalizer (S : Set E)).inv_mem he
      simpa only [inv_inv] using (Subgroup.mem_normalizer_iff.mp hi x).mp hx
    · rintro ⟨h1, h2⟩
      refine Subgroup.mem_normalizer_iff.mpr fun x => ⟨fun hx => h1 x hx, fun hx => ?_⟩
      have h3 := h2 (e * x * e⁻¹) hx
      simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at h3
      exact h3
  rw [he]
  refine (isClosed_biInter fun x _ => hS.preimage ?_).inter
    (isClosed_biInter fun x _ => hS.preimage ?_)
  · exact (continuous_id.mul continuous_const).mul continuous_inv
  · exact (continuous_inv.mul continuous_const).mul continuous_id

/-- The section over `G` is continuous when `E` is compact, `G` Hausdorff, `π` continuous and
the image of `s` closed (draft Lemma 8.2, `lem:graph`, for profinite fundamental groups). -/
theorem exists_continuous_section_of_normalizer [CompactSpace E] [T2Space G]
    (hπ : Continuous π) (hS : IsClosed (s.range : Set E)) (hs : ∀ h, π (s h) = h)
    (hcent : ∀ a ∈ π.ker, (∀ h, a * s h = s h * a) → a = 1)
    (hnorm : ∀ g, ∃ e ∈ Subgroup.normalizer (s.range : Set E), π e = g) :
    ∃ t : G →* E, Continuous t ∧ (∀ g, π (t g) = g) ∧ ∀ h : H, t h = s h := by
  obtain ⟨t, ht, hth, htN⟩ := exists_section_of_normalizer π s hs hcent hnorm
  refine ⟨t, ?_, ht, hth⟩
  let N := Subgroup.normalizer (s.range : Set E)
  have hN : IsClosed (N : Set E) := isClosed_normalizer hS
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  let r : N → G := fun n => π n
  have hr : Continuous r := hπ.comp continuous_subtype_val
  have hinj : Function.Injective r := fun a b hab => by
    have h1 : π ((a : E)⁻¹ * b) = 1 := by
      rw [map_mul, map_inv]
      exact inv_mul_eq_one.mpr hab
    have h2 := mem_normalizer_ker_eq_one π s hs hcent (N.mul_mem (N.inv_mem a.2) b.2) h1
    exact Subtype.ext (inv_mul_eq_one.mp h2)
  have hsurj : Function.Surjective r := fun g => ⟨⟨t g, htN g⟩, ht g⟩
  let φ := hr.homeoOfEquivCompactToT2 (f := Equiv.ofBijective r ⟨hinj, hsurj⟩)
  have hφ (g : G) : ((φ.symm g : N) : E) = t g := by
    have : φ.symm g = ⟨t g, htN g⟩ := φ.symm_apply_eq.mpr (ht g).symm
    rw [this]
  have hc : Continuous fun g => ((φ.symm g : N) : E) :=
    continuous_subtype_val.comp φ.symm.continuous
  rwa [show (fun g => ((φ.symm g : N) : E)) = t from funext hφ] at hc

end SectionConjecture.PartI
