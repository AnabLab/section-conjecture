import SectionConjecture.LogBound.Equations.Jacobian
import SectionConjecture.LogBound.Equations.Ring

/-!
# The same Jacobian minor on the approximation graphs

Before the division pullback of Lemma 12.2 (`lem:equations`), take a
finite list of entries of the projected local tuple. Preserve one
nonzero minor and all equations on the graphs chosen in §11.
-/

open SAV Filter Topology

namespace SectionConjecture.LogBound.Counterexample

open AV Vertical Projection.Geometry Coordinates Equations

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {P : Projector G p} {l : o.Charts P} {s : l.Multiple}

open MvPolynomial

namespace Original.Charts.Multiple.Ring

attribute [local instance] completedAlgebra

variable (D : s.Ring c) {ι : Type} [Finite ι] (w : ι → D.S)

/-- Admissible entries of the local tuple. Besides the algebraic chart
itself, one can use regular functions of the chart and logarithm entries
wherever represented over the common algebra. -/
def Admissible : Prop := ∀ j, D.S.val (w j) ∈ enlarged (jointField s.q s.J.z) s.J.v

/-- A nonvanishing condition on a finite list of elements. -/
theorem nonzero (u : ι → D.S) (hu : ∀ i, D.S.val (u i) ≠ 0) :
    {f : D.S → ℂ_[p] | ∀ i, f (u i) ≠ 0} ∈ 𝓝 (completion k p ∘ D.S.val) := by
  apply eventually_all.mpr
  intro i
  have he : completion k p (D.S.val (u i)) ≠ 0 :=
    (map_ne_zero_iff _ (completion k p).injective).mpr (hu i)
  have h : Tendsto (fun f : D.S → ℂ_[p] => f (u i)) (𝓝 (completion k p ∘ D.S.val))
      (𝓝 (completion k p (D.S.val (u i)))) := (continuous_apply (u i)).continuousAt
  exact h.eventually (isOpen_ne.mem_nhds he)

/-- Preserve a prescribed nonsingular system under sufficiently close
approximation. In particular, its field of definition may have been
chosen before fixing the multiple of the local point. -/
theorem preserve {h : ℕ} {E : Relations.System k ι h} (hE : E.At (D.S.val ∘ w)) :
    ∀ (b : c.Prepared o.I.u) (W : Set (D.S → ℂ_[p])),
      W ∈ 𝓝 (completion k p ∘ D.S.val) →
      ∀ᶠ n in atTop, ∃ C : D.Centre b n,
        (b.model.graph n).val ∘ C.eval ∈ W ∧ E.At (C.eval ∘ w) := by
  intro b W hW
  let u (i : ↥(E.freeᶜ)) := aeval w (pderiv i.val (E.poly i))
  have hu (i) : D.S.val (u i) ≠ 0 := by
    unfold u
    rw [comp_aeval_apply]
    exact hE.pivot i
  filter_upwards [D.centres b (inter_mem hW (D.nonzero u hu))] with n hn
  obtain ⟨C, hC, hne⟩ := hn
  refine ⟨C, hC, fun i => C.equations w _ (hE.vanish i), ?_⟩
  intro i
  rw [Function.comp_def, ← comp_aeval_apply]
  intro hz
  exact hne i (congrArg (b.model.graph n).val hz |>.trans (map_zero _))

/-- One system of equations and one principal open work on the local
point and the approximating graph for all large n, even after imposing
further prescribed open conditions. -/
theorem equations [CharZero k] (hw : D.Admissible w) :
    ∃ E : Relations.System k ι (2 * P.a), E.At (D.S.val ∘ w) ∧
      ∀ (b : c.Prepared o.I.u) (W : Set (D.S → ℂ_[p])),
        W ∈ 𝓝 (completion k p ∘ D.S.val) →
        ∀ᶠ n in atTop, ∃ C : D.Centre b n,
          (b.model.graph n).val ∘ C.eval ∈ W ∧ E.At (C.eval ∘ w) := by
  obtain ⟨E, hE⟩ := Relations.exists_system (D.S.val ∘ w) hw s.J.small
  exact ⟨E, hE, D.preserve w hE⟩

/-- A finite affine embedding list together with the shifted coordinates
of the horizontal and vertical logarithms. -/
def tuple {τ ρ : Type} (q : τ → l.T.R) (z : ρ → l.T.R) :
    τ ⊕ ρ ⊕ Fin P.a → D.S :=
  Sum.elim (D.projected ∘ q)
    (Sum.elim (fun j => 1 + D.z (z j)) (fun r => 1 + D.v r))

theorem tuple_admissible {τ ρ : Type} (q : τ → l.T.R) (z : ρ → l.T.R) :
    D.Admissible (D.tuple q z) := by
  let L := jointField s.q s.J.z
  let K := enlarged L s.J.v
  have he : L ≤ K := enlarged_base L s.J.v
  have hb : Set.range s.q ∪ Set.range s.J.z ⊆ L := IntermediateField.subset_adjoin k _
  rintro (i | j | r)
  · exact he (hb (.inl (Set.mem_range_self (q i))))
  · exact K.add_mem K.one_mem (he (hb (.inr (Set.mem_range_self (z j)))))
  · exact K.add_mem K.one_mem (enlarged_coord L s.J.v r)

end Original.Charts.Multiple.Ring
end
end SectionConjecture.LogBound.Counterexample
