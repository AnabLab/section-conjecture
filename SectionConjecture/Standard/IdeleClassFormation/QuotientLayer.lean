import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Formation.FixedField

/-!
# Finite quotients of an open subgroup as normal layers

Given a continuous surjection G → H, an open subgroup U of H and an open
normal subgroup V of U, the preimages in G form a normal layer with Galois
group canonically U/V. We use this with the quotient from the absolute Galois
group to the Galois group unramified outside S.
-/

noncomputable section

namespace SectionConjecture.Standard.QuotientLayer

open TauCeti.ClassFieldTheory

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  [Group H] [TopologicalSpace H]
  (q : G →ₜ* H) (U : Subgroup H) (hU : IsOpen (U : Set H)) (V : OpenNormalSubgroup U)

/-- The preimage of U in G. -/
def ground (hU : IsOpen (U : Set H)) : OpenSubgroup G :=
  ⟨U.comap q.toMonoidHom, hU.preimage q.continuous⟩

/-- The quotient homomorphism restricted to the preimage of U. -/
def groundHom : ground q U hU →* U :=
  (q.toMonoidHom.comp (ground q U hU).toSubgroup.subtype).codRestrict U fun g ↦ g.2

omit [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G] in
/-- Restriction to the preimage remains surjective. -/
theorem groundHom_surjective (hq : Function.Surjective q) :
    Function.Surjective (groundHom q U hU) := by
  intro u
  obtain ⟨g, hg⟩ := hq u.1
  exact ⟨⟨g, show q g ∈ U by simpa only [hg] using u.2⟩, Subtype.ext hg⟩

/-- Pull V and U back to a finite normal layer in G. -/
def layer : NormalLayer G where
  ground := ground q U hU
  top :=
    { toSubgroup := (V.toSubgroup.map U.subtype).comap q.toMonoidHom
      isOpen' := (hU.isOpenMap_subtype_val _ V.toOpenSubgroup.isOpen).preimage q.continuous }
  top_le_ground := by
    rintro g ⟨u, _, hu⟩
    change q g ∈ U
    exact (show u.1 = q g from hu) ▸ u.2
  normal := by
    constructor
    rintro x ⟨v, hv, hvx⟩ g
    let u := groundHom q U hU g
    refine ⟨u * v * u⁻¹, V.isNormal'.conj_mem _ hv _, ?_⟩
    change q g.1 * v.val * (q g.1)⁻¹ = q (g.1 * x.1 * g.1⁻¹)
    rw [show v.val = q x.1 from hvx, map_mul, map_mul, map_inv]

/-- Relative membership in the top subgroup is tested in V. -/
theorem mem_relativeTop_iff (g : (layer q U hU V).ground) :
    g ∈ (layer q U hU V).relativeTop ↔ groundHom q U hU g ∈ V := by
  constructor
  · rintro ⟨u, hu, h⟩
    exact (show u = groundHom q U hU g from Subtype.ext h) ▸ hu
  · exact fun h ↦ ⟨_, h, rfl⟩

/-- The kernel of the given quotient fixes the entire layer. -/
theorem ker_le_top : q.toMonoidHom.ker ≤ (layer q U hU V).top.toSubgroup := by
  intro g hg
  exact ⟨1, V.toSubgroup.one_mem, (MonoidHom.mem_ker.mp hg).symm⟩

private def toQuotient : (layer q U hU V).ground →* U ⧸ V.toSubgroup :=
  (QuotientGroup.mk' V.toSubgroup).comp (groundHom q U hU)

private theorem relativeTop_eq_ker :
    (layer q U hU V).relativeTop = (toQuotient q U hU V).ker := by
  ext g
  rw [mem_relativeTop_iff, MonoidHom.mem_ker]
  exact (QuotientGroup.eq_one_iff _).symm

/-- The Galois group of the lifted layer is U/V. -/
def galEquiv (hq : Function.Surjective q) : (layer q U hU V).Gal ≃* U ⧸ V.toSubgroup :=
  (QuotientGroup.quotientMulEquivOfEq (relativeTop_eq_ker q U hU V)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (toQuotient q U hU V)
      (QuotientGroup.mk_surjective.comp (groundHom_surjective q U hU hq)))

/-- On a representative, the isomorphism is induced by q. -/
theorem galEquiv_mk (hq : Function.Surjective q) (g : (layer q U hU V).ground) :
    galEquiv q U hU V hq (QuotientGroup.mk g) = QuotientGroup.mk (groundHom q U hU g) :=
  rfl

end SectionConjecture.Standard.QuotientLayer
