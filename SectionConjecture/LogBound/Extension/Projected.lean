import SectionConjecture.LogBound.Extension.Input

/-!
# The projected local tuple in Lemma 12.2

Bound the field of (P, Z₀) in two ways. It is contained in the field
of the *full* input, fixed before the approximation and projection.
It is also contained in the field of the *base* input with just the a
projected vertical entries adjoined. Only this second bound has the
required dimension after a drop of rank in projection.
-/

open Filter Topology SAV IntermediateField

namespace SectionConjecture.LogBound

open AV Vertical

noncomputable section

namespace Vertical

variable {k : Type} [Field k] {L : Type} [Field L] [Algebra k L] {a m : ℕ}
  {E F D : IntermediateField k L} {u : Fin a → L}

/-- Inclusion after adjoining the vertical entries. -/
theorem enlarged_le (he : E ≤ F) (hu : ∀ i, u i ∈ F) : enlarged E u ≤ F := by
  intro x hx
  have hx' : x ∈ adjoin E (Set.range u) := hx
  clear hx
  induction hx' using IntermediateField.adjoin_induction with
  | mem x h => obtain ⟨i, rfl⟩ := h; exact hu i
  | algebraMap c => exact he c.property
  | add _ _ _ _ hx hy => exact F.add_mem hx hy
  | mul _ _ _ _ hx hy => exact F.mul_mem hx hy
  | inv _ _ hx => exact F.inv_mem hx

/-- The drop from the original rank to a does not leave the original
vertical entries in the dimension count. -/
theorem dimension (hs : Algebra.trdeg k D < (m : Cardinal)) (ha : m ≤ a)
    (he : E ≤ D) (v : Fin a → L) :
    Algebra.trdeg k (enlarged E v) < ((2 * a : ℕ) : Cardinal) := by
  have h : enlarged E v ≤ enlarged D v :=
    enlarged_le (he.trans (enlarged_base D v)) (enlarged_coord D v)
  apply projected_trdeg_lt v hs ha
  intro x hx
  exact isAlgebraic_algebraMap (A := L) (⟨x, h hx⟩ : adjoin D (Set.range v))

end Vertical

namespace Counterexample.Lift

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G A : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {n a : ℕ} {x : Counterexample G U m y} {V : Family G n} {W : Family A a}
  {T : OriginChart A} (I : x.Lift V) (F : V.Hom W) (t : W.Normalized T)

/-- Data at P = [M]π(y). The fixed section t gives the lift Y₀.
The two field estimates concern exactly the logarithm of that lift. -/
structure Projected (I : x.Lift V) (t : W.Normalized T) (q : T.R →ₐ[k] PadicAlgCl p) where
  z : T.R → PadicAlgCl p
  v : Fin a → PadicAlgCl p
  log : t.Logged (W.map q t.val) z v
  base : jointField q z ≤ jointField x.f x.z
  full : enlarged (jointField q z) v ≤ enlarged (jointField x.f x.z) I.u
  small : Algebra.trdeg k (enlarged (jointField q z) v) < ((2 * a : ℕ) : Cardinal)

/-- Project first, then count the entries for equations (12.1) and
Lemma 12.2 (`lem:equations`). The map F need only be a morphism of
extensions with target kernel dimension a. Its choice can depend on
the already prepared approximation to I. -/
theorem projected (ha : m ≤ a) (M : ℕ) (q : T.R →ₐ[k] PadicAlgCl p)
    (hq : T.toChart.point q = M • F.base _ y) : Nonempty (I.Projected t q) := by
  let E := jointField x.f x.z
  let D := enlarged E I.u
  have hE : E ≤ D := enlarged_base E I.u
  have he : Set.range x.f ∪ Set.range x.z ⊆ E := subset_adjoin k _
  have hf : ∀ r, x.f r ∈ E := fun r => he (.inl (Set.mem_range_self r))
  have hz : ∀ r, x.z r ∈ E := fun r => he (.inr (Set.mem_range_self r))
  have hp : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨z, u, hl, hb, hv⟩ := F.transport t I.log
    (S := E.toSubalgebra.toSubmodule) (U := D.toSubalgebra.toSubmodule)
    hz (fun _ h => hE h) (enlarged_coord E I.u)
    (tendsto_zero_iff_norm_tendsto_zero.mpr (Local.factorial_limit (Fact.out : p.Prime) hp))
  have hproj : W.π _ (W.map q t.val) = M • W.π _ (F.total _ I.Y) := by
    rw [t.at_point, hq, F.commute, I.projection]
  obtain ⟨hq', hc⟩ := I.correction F t M q hq E hf
  have hbase : jointField q (M • z) ≤ E := by
    apply adjoin_le_iff.mpr
    refine Set.union_subset (Set.range_subset_iff.mpr hq') (Set.range_subset_iff.mpr fun r => ?_)
    rw [Pi.smul_apply]
    exact nsmul_mem (show z r ∈ E from hb r) M
  let w := M • u + t.values (W.map q t.val - M • F.total _ I.Y)
  refine ⟨⟨M • z, w, hl.change M hproj, hbase, ?_, dimension x.small ha hbase w⟩⟩
  apply enlarged_le (hbase.trans hE)
  intro i
  exact D.add_mem (nsmul_mem (show u i ∈ D from hv i) M) (hE (hc i))

end Counterexample.Lift
end
end SectionConjecture.LogBound
