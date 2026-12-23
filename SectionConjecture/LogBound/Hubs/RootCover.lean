import SectionConjecture.LogBound.Hubs.Characters
import SectionConjecture.LogBound.Hubs.Simultaneous

/-!
# The common root cover

Corollary 23.5 (`cor:orduse`), the paragraph on the common root
cover. A lower level can omit variables, permute them, take
positive powers and multiply by fixed units. Its individual
supremum over the torus must be unchanged.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Hubs

noncomputable section

open UnitGrid MvPolynomial

variable {p a b : ℕ} [Fact p.Prime]

/-- One lower level of a common root cover. -/
structure RootCover (p a b : ℕ) [Fact p.Prime] where
  axis : Fin a ↪ Fin b
  power : Fin a → ℕ
  pos : ∀ i, 0 < power i
  unit : Torus p a

namespace RootCover

variable (c : RootCover p a b)

/-- Coordinates at the lower level. -/
def lower (z : Torus p b) : Torus p a := fun i =>
  ⟨(c.unit i).val * (z (c.axis i)).val ^ c.power i, by
    simp [norm_mul, (c.unit i).property, (z (c.axis i)).property]⟩

/-- Every lower tuple lifts, by algebraic closedness. -/
theorem surjective : Function.Surjective c.lower := by
  classical
  intro y
  choose t ht using fun i =>
    IsAlgClosed.exists_pow_nat_eq ((y i).val / (c.unit i).val) (c.pos i)
  have hu (i) : ‖t i‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (c.pos i).ne').mp
    rw [← norm_pow, ht, norm_div, (y i).property, (c.unit i).property, div_one, one_pow]
  let x : Torus p a := fun i => ⟨t i, hu i⟩
  let u : Torus p b := fun _ => ⟨1, norm_one⟩
  refine ⟨Function.extend c.axis x u, ?_⟩
  funext i
  apply Subtype.ext
  have hn : (c.unit i).val ≠ 0 := norm_ne_zero_iff.mp (by
    rw [(c.unit i).property]; exact one_ne_zero)
  simp only [lower, c.axis.injective.extend_apply, x, ht]
  exact mul_div_cancel₀ _ hn

/-- The substitutions are 1-Lipschitz even at high root levels. -/
theorem lipschitz : LipschitzWith 1 c.lower := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  have h := dist_le_pi_dist x y (c.axis i)
  rw [Subtype.dist_eq, dist_eq_norm] at h
  rw [Subtype.dist_eq, dist_eq_norm]
  simp only [lower, ← mul_sub, norm_mul, (c.unit i).property, one_mul]
  exact (Laurent.pow_dist (x _).property (y _).property _).trans h

/-- Polynomial substitution for the lower coordinates. -/
def subst : MvPolynomial (Fin a) ℂ_[p] →+* MvPolynomial (Fin b) ℂ_[p] :=
  eval₂Hom C fun i => C (c.unit i).val * X (c.axis i) ^ c.power i

theorem eval_subst (x : Torus p b) (F : MvPolynomial (Fin a) ℂ_[p]) :
    eval (coords x) (c.subst F) = eval (coords (c.lower x)) F := by
  have he : (eval (coords x)).comp c.subst = eval (coords (c.lower x)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [subst]
    · intro i
      simp [subst, coords, lower]
  exact DFunLike.congr_fun he F

end RootCover
/-- A single clearing multiplier remains a unit on the common cover. -/
theorem Approximable.pull {D X : Type} {T : Torus p a → Matrix D X ℂ_[p]}
    (ht : Approximable T) (c : RootCover p a b) : Approximable (T ∘ c.lower) := by
  intro δ hδ
  obtain ⟨r, F, S, hr, hF, hs⟩ := ht δ hδ
  refine ⟨c.subst r, c.subst ∘ F, S ∘ c.lower, ?_, ?_, fun x => hs (c.lower x)⟩
  · intro x
    rw [c.eval_subst, hr]
  · intro x
    simp only [Function.comp_apply, c.eval_subst]
    exact hF _

namespace Row

variable (r : Row p a) (c : RootCover p a b)

/-- Place this particular row on the common root cover. -/
def pull : Row p b where
  D := r.D
  X := r.X
  θ := r.θ
  P := r.P
  side := r.side
  cloud := r.cloud
  T := r.T ∘ c.lower
  approx := r.approx.pull c
  cont := r.cont.comp c.lipschitz.uniformContinuous
  B := r.B
  pos := r.pos
  bound x := r.bound (c.lower x)
  inverse x := r.inverse (c.lower x)

@[simp] theorem pull_value (x : Torus p b) (h : ℝ) :
    (r.pull c).value x h = r.value (c.lower x) h := rfl

@[simp] theorem pull_best (h : ℝ) : (r.pull c).best h = r.best h := by
  unfold best
  rw [show (fun z => (r.pull c).value z h) = (fun x => r.value x h) ∘ c.lower from rfl]
  exact c.surjective.iSup_comp (fun x => r.value x h)

@[simp] theorem pull_limit (x : Torus p b) :
    (r.pull c).limit x = r.limit (c.lower x) := rfl

@[simp] theorem pull_bestLimit : (r.pull c).bestLimit = r.bestLimit := by
  simp [bestLimit]

theorem pull_good (x : Torus p b) (ε : ℝ) :
    (r.pull c).Good ε x ↔ r.Good ε (c.lower x) := by
  simp [Good]

end Row

end
end SectionConjecture.LogBound.Hubs
