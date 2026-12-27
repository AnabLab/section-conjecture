import SectionConjecture.LogBound.LogComparison.ChartInput

/-!
# Reading the two independent arguments

Trperiod 779–855. Give each chart its own block of formal parameters.
Their union receives the genuine parameters of the two actual
points. The comparison for the inverse chart survives this change
of variables.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LogComparison

noncomputable section

open Filter Topology MvPowerSeries InverseChart LocalSeries

variable {k K R σ I : Type} [Field k] [NormedField K] [Algebra k K] [CommRing R] [Algebra k R]
  {q : R →ₐ[k] k} {u : σ → R} {b : Parameters q u} {f : R →ₐ[k] b.Series}
  {l : Filter I} {x y : I → R →ₐ[k] K}

/-- Concatenate both sets of selected parameters. -/
def inputs (b : Parameters q u) (x y : I → R →ₐ[k] K) (t : I) : b.J ⊕ b.J → K :=
  Sum.elim (x t ∘ b.coord) (y t ∘ b.coord)

theorem inputs_tendsto (b : Parameters q u) (hx : Near q l x) (hy : Near q l y) :
    Tendsto (inputs b x y) l (𝓝 0) := by
  refine tendsto_pi_nhds.mpr ?_
  rintro (j | j)
  · exact tendsto_pi_nhds.mp (hx.parameters b) j
  · exact tendsto_pi_nhds.mp (hy.parameters b) j

variable {T : Type}

/-- Pull the inverse back along the given list of variables. -/
def copy (f : R →ₐ[k] b.Series) (e : b.J → T) : R →ₐ[k] MvPowerSeries T k :=
  (substAlgHom (hasSubst_of_constantCoeff_zero
    (show ∀ j, constantCoeff (X (R := k) (e j)) = 0 from fun _ => constantCoeff_X _))).comp f

theorem copy_origin (hf : b.IsInverse f) (e : b.J → T) (a : R) :
    constantCoeff (copy f e a) = q a := by
  rw [copy, AlgHom.comp_apply, substAlgHom_apply, closed_point _ _, hf.origin]
  exact fun _ => constantCoeff_X _

variable [IsUltrametricDist K] [CompleteSpace K] [Fintype σ] [Fintype T]

theorem read_copy (D : ChartInput f (algebraMap k K)) (e : b.J → T)
    {w : I → T → K} (hw : Tendsto w l (𝓝 0)) (hx : Near q l x)
    (he : ∀ t j, w t (e j) = x t (b.coord j)) (a : R) :
    Reads (algebraMap k K) l w (copy f e a) (fun t => x t a) := by
  rw [copy, AlgHom.comp_apply, substAlgHom_apply]
  refine Reads.subst hw (fun j => ?_) (fun _ => constantCoeff_X _) (D.read hx a)
  refine ⟨var_mem _, Eventually.of_forall fun t => ?_⟩
  change Evaluates _ _ _ (x t (b.coord j))
  rw [← he]
  exact Evaluates.variable_eval _

end
end SectionConjecture.LogBound.LogComparison
