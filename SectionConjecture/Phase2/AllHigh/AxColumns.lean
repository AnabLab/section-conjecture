import SectionConjecture.Phase2.AllHigh.FlagDirections

/-!
# Endomorphism columns for the Lie algebra of an abelian subvariety

Poincaré reducibility supplies a retraction up to multiplication by a positive integer.
Its differential is surjective. Composing with the inclusion yields endomorphism columns
spanning the direction in `lem:ax-product`, §3 of *The Abelian Zilber–Pink Conjecture*
(24 September 2026).
-/

open SAV

namespace SectionConjecture.Phase2.AllHigh

open AV HighProjection

noncomputable section
set_option autoImplicit false

private theorem endomorphism_sum_eq_one {k : Type} [Field k] {s : ℕ} {P : AbVar k}
    (f : Fin s → endRing P) (hsum : ∀ x : P.Point k, ∑ i, hom (f i) x = x) :
    ∑ i, f i = 1 := by
  apply Subtype.ext
  change hom (∑ i, f i) = hom 1
  have hmap : hom (∑ i, f i) = ∑ i, hom (f i) := map_sum (endRing P).subtype f Finset.univ
  rw [hmap, hom_one]
  apply AddMonoidHom.ext
  intro x
  rw [AddMonoidHom.finsetSum_apply, AddMonoidHom.id_apply]
  exact hsum x

private theorem lieMap_split_sum {k : Type} [Field k] [IsAlgClosed k] [Algebra k ℂ]
    {s : ℕ} {P A : AbVar k}
    (p : Fin s → P.Point k →+ A.Point k) (hp : ∀ i, Represented (p i))
    (j : Fin s → A.Point k →+ P.Point k) (hj : ∀ i, Represented (j i))
    (hsum : ∀ x : P.Point k, ∑ i, j i (p i x) = x) :
    ∑ i, (lieMap (hj i)).comp (lieMap (hp i)) = LinearMap.id := by
  let f (i : Fin s) : endRing P := ⟨(j i).comp (p i), (hj i).comp (hp i)⟩
  have hf : (∑ i, f i) = 1 := endomorphism_sum_eq_one f hsum
  have hcomp (i : Fin s) : differentialAction P (f i) = (lieMap (hj i)).comp (lieMap (hp i)) := by
    rw [differentialAction_apply, lieEnd_eq]
    exact lieMap_comp (hp i) (hj i) ((hj i).comp (hp i))
  calc
    _ = ∑ i, differentialAction P (f i) := Finset.sum_congr rfl fun i _ => (hcomp i).symm
    _ = LinearMap.id := by rw [← map_sum (differentialAction P), hf, map_one]; rfl

private theorem lieMap_retraction {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Algebra k ℂ]
    {P : AbVar k} (B : AV.Subvariety P)
    (hb : Represented (B.embed (K := k))) :
    Function.Injective (lieMap hb) ∧
      ∃ (ρ : P.Point k →+ B.variety.Point k) (hρ : Represented ρ),
        Function.Surjective (lieMap hρ) := by
  obtain ⟨ρ, N, hN, hρ, hretract⟩ := Standard.exists_retraction B
  have hId : Represented (AddMonoidHom.id (B.variety.Point k)) := Represented.id
  have hρb : ρ.comp B.embed = N • AddMonoidHom.id (B.variety.Point k) := AddMonoidHom.ext hretract
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcomp (v : LieC B.variety) : lieMap hρ (lieMap hb v) = (N : ℂ) • v := by
    rw [lieMap_lieMap hb hρ (hId.nsmul N) hρb v, lieMap_nsmul hId,
      lieMap_id, LinearMap.smul_apply, LinearMap.id_apply]
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ⟨ρ, hρ, ?_⟩⟩
  · intro v hz
    have he := hcomp v
    rw [hz, map_zero] at he
    exact (smul_eq_zero.mp he.symm).resolve_left hN0
  · intro v
    exact ⟨lieMap hb ((N : ℂ)⁻¹ • v), by rw [hcomp, smul_inv_smul₀ hN0]⟩

private theorem columnSpace_eq_range_of_split {s : ℕ} {R U V W : Type*} [Ring R]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (D : R →+* Module.End ℂ V) (X : Fin s → Fin s → R) (L : W →ₗ[ℂ] Fin s → V)
    (r : U →ₗ[ℂ] W) (p : Fin s → U →ₗ[ℂ] V) (j : Fin s → V →ₗ[ℂ] U)
    (hr : Function.Surjective r) (hsum : ∀ u : U, ∑ i, j i (p i u) = u)
    (hcol : ∀ i v, columnMap D (X i) v = L (r (j i v))) :
    columnSpace D X = LinearMap.range L := by
  refine le_antisymm (iSup_le fun i => ?_) ?_
  · rintro _ ⟨v, rfl⟩
    exact ⟨_, (hcol i v).symm⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := hr v
    have hx : L v = ∑ i, columnMap D (X i) (p i u) := by
      simp only [hcol]
      rw [← map_sum L, ← map_sum r, hsum, hu]
    rw [hx]
    exact (columnSpace D X).sum_mem fun i _ =>
      (le_iSup (fun i => LinearMap.range (columnMap D (X i))) i) ⟨_, rfl⟩

private theorem split_range_of_maplevel {s : ℕ} {R U V W : Type*} [Ring R]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (D : R →+* Module.End ℂ V) (X : Fin s → Fin s → R) (b : W →ₗ[ℂ] U)
    (r : U →ₗ[ℂ] W) (p : Fin s → U →ₗ[ℂ] V) (j : Fin s → V →ₗ[ℂ] U)
    (q : U →ₗ[ℂ] Fin s → V) (hq : q = LinearMap.pi p)
    (hb : Function.Injective b) (hr : Function.Surjective r)
    (hs : ∑ i, (j i).comp (p i) = LinearMap.id)
    (hcol : ∀ i l, D (X i l) = ((p l).comp b).comp (r.comp (j i))) :
    Function.Injective (q.comp b) ∧ columnSpace D X = LinearMap.range (q.comp b) := by
  subst q
  have hsum (u : U) : ∑ i, j i (p i u) = u := by
    simpa only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply] using
      DFunLike.congr_fun hs u
  constructor
  · have hinj : Function.Injective (LinearMap.pi p) := by
      intro x y he
      rw [← hsum x, ← hsum y]
      exact Finset.sum_congr rfl fun i _ => congrArg (j i) (congrFun he i)
    exact hinj.comp hb
  · apply columnSpace_eq_range_of_split D X _ r p j hr hsum
    intro i v
    funext l
    change D (X i l) v = p l (b (r (j i v)))
    rw [hcol]
    rfl

/-- The projections on Lie algebras induced by a family of represented homomorphisms. -/
def projectionLie {k : Type} [Field k] [Algebra k ℂ] {s : ℕ} {P A : AbVar k}
    {p : Fin s → P.Point k →+ A.Point k} (hp : ∀ i, Represented (p i)) :
    LieC P →ₗ[ℂ] (Fin s → LieC A) :=
  LinearMap.pi fun i => lieMap (hp i)

/-- Express `projectionLie` as the product of the individual differentials. -/
theorem projectionLie_def {k : Type} [Field k] [Algebra k ℂ]
    {s : ℕ} {P A : AbVar k} {p : Fin s → P.Point k →+ A.Point k}
    (hp : ∀ i, Represented (p i)) : projectionLie hp = LinearMap.pi (fun i => lieMap (hp i)) :=
  rfl

/-- The differentials of split product projections identify the Lie algebra of an abelian
subvariety with a column space of represented endomorphisms, as used in §3, `lem:ax-product`. -/
theorem exists_columnSpace_of_split_projections {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Algebra k ℂ] {s : ℕ} {P A : AbVar k}
    (B : AV.Subvariety P) (p : Fin s → P.Point k →+ A.Point k)
    (hp : ∀ i, Represented (p i)) (j : Fin s → A.Point k →+ P.Point k)
    (hj : ∀ i, Represented (j i)) (hsum : ∀ x : P.Point k, ∑ i, j i (p i x) = x)
    (hb : Represented (B.embed (K := k))) :
    let L := (projectionLie hp).comp (lieMap hb)
    Function.Injective L ∧ ∃ X : Fin s → Fin s → endRing A,
      columnSpace (differentialAction A) X = LinearMap.range L := by
  obtain ⟨hinj, ρ, hρ, hsurj⟩ := lieMap_retraction B hb
  let X (i l : Fin s) : endRing A :=
    ⟨((p l).comp B.embed).comp (ρ.comp (j i)), ((hp l).comp hb).comp (hρ.comp (hj i))⟩
  have hcol (i l : Fin s) : differentialAction A (X i l) =
      ((lieMap (hp l)).comp (lieMap hb)).comp ((lieMap hρ).comp (lieMap (hj i))) := by
    rw [differentialAction_apply, lieEnd_eq]
    change lieMap (((hp l).comp hb).comp (hρ.comp (hj i))) = _
    rw [lieMap_comp (hρ.comp (hj i)) ((hp l).comp hb) _, lieMap_comp (hj i) hρ _,
      lieMap_comp hb (hp l) _]
  obtain ⟨hi, he⟩ := split_range_of_maplevel (differentialAction A) X (lieMap hb) (lieMap hρ)
    (fun i => lieMap (hp i)) (fun i => lieMap (hj i)) (projectionLie hp)
    (projectionLie_def hp) hinj hsurj (lieMap_split_sum p hp j hj hsum) hcol
  exact ⟨hi, X, he⟩

end

end SectionConjecture.Phase2.AllHigh
