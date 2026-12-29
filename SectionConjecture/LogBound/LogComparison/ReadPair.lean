import SectionConjecture.LogBound.LogComparison.Reads
import SectionConjecture.LogBound.FormalExtension.Split

/-!
# Reading functions on the product and its principal open

Trperiod 779–855. Simultaneous evaluation of two charts commutes
with every regular function on their product, including the common
principal open of the group and vertical addition laws.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LogComparison

open SAV AV FormalExtension Division Filter Topology MvPowerSeries

variable {k K J I : Type} [Field k] [NormedField K] [IsUltrametricDist K] [Algebra k K]
  {l : Filter I} {w : I → J → K} {G : AbVar k} {O : OriginChart G}

theorem read_both {f g : O.R →ₐ[k] MvPowerSeries J k} {x y : I → O.R →ₐ[k] K}
    (hf : ∀ a, Reads (algebraMap k K) l w (f a) (fun t => x t a))
    (hg : ∀ a, Reads (algebraMap k K) l w (g a) (fun t => y t a)) (a) :
    Reads (algebraMap k K) l w (both (O := O) f g a) (fun t => both (O := O) (x t) (y t) a) := by
  induction a using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [both, Algebra.TensorProduct.lift_tmul]
    exact (hf a).mul (hg b)
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb

variable [Fintype J] [CompleteSpace K] {R : Type} [CommRing R] [Algebra k R]

theorem read_away {f : R →ₐ[k] MvPowerSeries J k} {x : I → R →ₐ[k] K}
    (hw : Tendsto w l (𝓝 0))
    (hf : ∀ a, Reads (algebraMap k K) l w (f a) (fun t => x t a))
    {d : R} (h : IsUnit (f d)) (hx : ∀ᶠ t in l, IsUnit (x t d))
    (a : Localization.Away d) {y : I → K}
    (hy : ∀ᶠ t in l, ∀ h : IsUnit (x t d), Fractions.lift d (x t) h a = y t) :
    Reads (algebraMap k K) l w (Fractions.lift d f h a) y := by
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj d a
  have he {S : Type} [CommRing S] [Algebra k S] (z : R →ₐ[k] S) (hz : IsUnit (z d)) :
      z d ^ n * Fractions.lift d z hz a = z b := by
    have he := congrArg (Fractions.lift d z hz) hb
    rwa [map_mul, map_pow, Fractions.lift_apply, Fractions.lift_apply, mul_comm] at he
  refine Reads.divide hw ((hf d).pow n) (hf b) ?_ (he f h) ?_
  · exact (isUnit_iff_constantCoeff.mp (h.pow n)).ne_zero
  filter_upwards [hx, hy] with t ht hy
  exact ⟨pow_ne_zero _ ht.ne_zero, by rw [← hy ht]; exact he (x t) ht⟩

end SectionConjecture.LogBound.LogComparison
