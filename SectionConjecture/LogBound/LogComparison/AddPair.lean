import SectionConjecture.LogBound.LogComparison.ReadPair
import SectionConjecture.LogBound.LogComparison.ReadBlocks

/-!
# Reading the sum and the additive correction

Trperiod 779–855. The principal open of the addition law contains
all sufficiently small pairs. Both the formal sum and the actual
sum are read using the same localized ring. The section and fibre
coordinates are unique.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LogComparison

open SAV AV Vertical Vertical.Family FormalExtension Division InverseChart
open Filter Topology MvPowerSeries

variable {k K J I : Type} [Field k] [NormedField K] [Algebra k K] {n : ℕ}
  {G : AbVar k} {O : OriginChart G} {V : Family G n} {s : V.Normalized O}
  {l : Filter I} {w : I → J → K} {x y z : I → O.R →ₐ[k] K} {v : I → Fin n → K}
  (A : Law s K)

theorem open_pairs (hx : Near O.origin l x) (hy : Near O.origin l y) :
    ∀ᶠ t in l, IsUnit (both (O := O) (x t) (y t) A.den) := by
  have hx' (a) : Tendsto (fun t => x t a) l (𝓝 (O.atZero K a)) := hx a
  have hy' (a) : Tendsto (fun t => y t a) l (𝓝 (O.atZero K a)) := hy a
  exact ((AV.Local.pair_tendsto hx' hy' A.den).eventually
    (eventually_ne_nhds A.nonzero)).mono fun _ ht => isUnit_iff_ne_zero.mpr ht

theorem split_eq {R : Type} [CommRing R] [Algebra k R]
    {a b c : O.R →ₐ[k] R} {t : Fin n → R}
    (h : IsUnit (both (O := O) a b A.den))
    (he : V.map a s.val + V.map b s.val = split s c t) :
    let m := Fractions.lift A.den (both (O := O) a b) h
    m.comp A.sum = c ∧ m ∘ A.values = t := by
  have h' := add_split A a b 0 0 h
  simp only [zero_add, split, map_zero, add_zero] at h'
  exact split_inj s (h'.symm.trans he)

variable [Fintype J] [IsUltrametricDist K] [CompleteSpace K]
  {f g : O.R →ₐ[k] MvPowerSeries J k}

theorem read_sum (hw : Tendsto w l (𝓝 0)) (hx : Near O.origin l x) (hy : Near O.origin l y)
    (hf : ∀ a, constantCoeff (f a) = O.origin a) (hg : ∀ a, constantCoeff (g a) = O.origin a)
    (hf' : ∀ a, Reads (algebraMap k K) l w (f a) (fun t => x t a))
    (hg' : ∀ a, Reads (algebraMap k K) l w (g a) (fun t => y t a))
    (he : ∀ t, V.map (x t) s.val + V.map (y t) s.val = split s (z t) (v t)) :
    let m := Fractions.lift A.den (both (O := O) f g) (FormalExtension.regular A hf hg)
    (∀ a, Reads (algebraMap k K) l w (m.comp A.sum a) (fun t => z t a)) ∧
    (∀ j, Reads (algebraMap k K) l w (m (A.values j)) (fun t => v t j)) := by
  have h := read_away hw (read_both (O := O) hf' hg') (FormalExtension.regular A hf hg)
    (open_pairs A hx hy)
  exact ⟨fun a => h (A.sum a) (Eventually.of_forall fun t ht =>
      DFunLike.congr_fun (split_eq A ht (he t)).1 a),
    fun j => h (A.values j) (Eventually.of_forall fun t ht =>
      congrFun (split_eq A ht (he t)).2 j)⟩

end SectionConjecture.LogBound.LogComparison
