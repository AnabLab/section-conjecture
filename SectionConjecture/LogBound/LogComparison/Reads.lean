import SectionConjecture.LogBound.LocalSeries.Substitution
import SectionConjecture.LogBound.LocalSeries.Quotient

/-!
# Evaluation identities for a family approaching the origin

Trperiod 779–855. Keep convergence of the formal function together
with its value along the given family. This permits the same
comparison after localization and formal substitution.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LogComparison

open Filter Topology MvPowerSeries InverseChart LocalSeries

variable {k K J I : Type} [Field k] [NormedField K] [IsUltrametricDist K]
  (ψ : k →+* K) (l : Filter I) (x : I → J → K)

/-- A convergent formal expression with the specified values eventually. -/
def Reads (f : MvPowerSeries J k) (y : I → K) : Prop :=
  f ∈ convergent ψ J ∧ ∀ᶠ t in l, Evaluates ψ (x t) f (y t)

namespace Reads

variable {ψ l x} {f g h : MvPowerSeries J k} {y z w : I → K}

theorem const (a : k) : Reads ψ l x (C a) (fun _ => ψ a) :=
  ⟨(convergent ψ J).algebraMap_mem _, Eventually.of_forall fun _ => Evaluates.const _⟩

theorem add (hf : Reads ψ l x f y) (hg : Reads ψ l x g z) :
    Reads ψ l x (f + g) (fun t => y t + z t) :=
  ⟨add_mem hf.1 hg.1, (hf.2.and hg.2).mono fun _ h => h.1.add h.2⟩

theorem mul (hf : Reads ψ l x f y) (hg : Reads ψ l x g z) :
    Reads ψ l x (f * g) (fun t => y t * z t) :=
  ⟨mul_mem hf.1 hg.1, (hf.2.and hg.2).mono fun _ h => h.1.mul h.2⟩

theorem pow (hf : Reads ψ l x f y) (m : ℕ) :
    Reads ψ l x (f ^ m) (fun t => y t ^ m) :=
  ⟨pow_mem hf.1 m, hf.2.mono fun _ h => eval_pow h m⟩

variable [Fintype J] [CompleteSpace K]

theorem divide (hx : Tendsto x l (𝓝 0)) (hf : Reads ψ l x f y) (hg : Reads ψ l x g z)
    (h₀ : constantCoeff f ≠ 0) (he : f * h = g)
    (hw : ∀ᶠ t in l, y t ≠ 0 ∧ y t * w t = z t) : Reads ψ l x h w := by
  have hc := quotient hf.1 hg.1 h₀ he
  refine ⟨hc, ?_⟩
  filter_upwards [hf.2, hg.2, eventually_converges hc hx, hw] with t ht ht' hv hw
  obtain ⟨v, hv⟩ := hv
  have h' := ht.mul hv
  rw [he] at h'
  rw [← mul_left_cancel₀ hw.1 ((h'.unique ht').trans hw.2.symm)]
  exact hv

theorem subst {T : Type} [Finite T] (hx : Tendsto x l (𝓝 0))
    {u : T → MvPowerSeries J k} {v : I → T → K} {a : MvPowerSeries T k}
    (hu : ∀ j, Reads ψ l x (u j) (fun t => v t j)) (h₀ : ∀ j, constantCoeff (u j) = 0)
    (ha : Reads ψ l v a y) : Reads ψ l x (MvPowerSeries.subst u a) y := by
  have h := fun j => (hu j).1
  refine ⟨substitute ha.1 h h₀, ?_⟩
  filter_upwards [eventually_compose ha.1 h h₀ hx, eventually_all.mpr fun j => (hu j).2, ha.2]
    with t ht ht' he
  exact ht _ _ ht' he

end Reads
end SectionConjecture.LogBound.LogComparison
