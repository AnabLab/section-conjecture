import SectionConjecture.LogBound.LogComparison.AddPair

/-!
# A common parameter disk for the three terms of addition

Trperiod 779–855. Include the two independent arguments, their
sum and the vertical correction on the same disk. The last two
are the regular expressions from the common addition open.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LogComparison

open SAV AV Vertical Vertical.Family FormalExtension Division InverseChart
open Filter Topology MvPowerSeries

variable {k K J I : Type} [Field k] [NormedField K] [Algebra k K] {n : ℕ}
  {G : AbVar k} {O : OriginChart G} {V : Family G n} {s : V.Normalized O}
  {l : Filter I} {x y z : I → O.R →ₐ[k] K} {v : I → Fin n → K}
  (A : Law s K)

theorem formal_sum {f g : O.R →ₐ[k] MvPowerSeries J k}
    (hf : ∀ a, constantCoeff (f a) = O.origin a) (hg : ∀ a, constantCoeff (g a) = O.origin a) :
    let m := Fractions.lift A.den (both (O := O) f g) (FormalExtension.regular A hf hg)
    let h := m.comp A.sum
    let t := m ∘ A.values
    (∀ a, constantCoeff (h a) = O.origin a) ∧ (∀ j, constantCoeff (t j) = 0) ∧
      V.map f s.val + V.map g s.val = split s h t := by
  let m := Fractions.lift A.den (both (O := O) f g) (FormalExtension.regular A hf hg)
  have he : V.map f s.val + V.map g s.val = split s (m.comp A.sum) (m ∘ A.values) := by
    simpa only [zero_add, split, map_zero, add_zero] using
      add_split A f g 0 0 (FormalExtension.regular A hf hg)
  have h := congrArg (V.map centre) he.symm
  rw [map_split, map_add, V.comp, V.comp, show centre.comp f = O.origin from AlgHom.ext hf,
    show centre.comp g = O.origin from AlgHom.ext hg, s.zero, zero_add, ← split_zero s] at h
  obtain ⟨ha, ht⟩ := split_inj s h
  exact ⟨DFunLike.congr_fun ha, congrFun ht, he⟩

variable {σ : Type} [Fintype σ] [IsUltrametricDist K] [CompleteSpace K]
  {u : σ → O.R} {b : Parameters O.origin u} {f : O.R →ₐ[k] b.Series}

include A in
theorem addition_inputs (D : ChartInput f (algebraMap k K))
    (hx : Near O.origin l x) (hy : Near O.origin l y)
    (he : ∀ t, V.map (x t) s.val + V.map (y t) s.val = split s (z t) (v t)) :
    let w := inputs b x y
    ∃ (a c d : O.R →ₐ[k] MvPowerSeries (b.J ⊕ b.J) k)
      (v' : Fin n → MvPowerSeries (b.J ⊕ b.J) k),
      (∀ r, constantCoeff (a r) = O.origin r) ∧ (∀ r, constantCoeff (c r) = O.origin r) ∧
      (∀ r, constantCoeff (d r) = O.origin r) ∧ (∀ j, constantCoeff (v' j) = 0) ∧
      V.map a s.val + V.map c s.val = split s d v' ∧
      (∀ r, Reads (algebraMap k K) l w (a r) (fun t => x t r)) ∧
      (∀ r, Reads (algebraMap k K) l w (c r) (fun t => y t r)) ∧
      (∀ r, Reads (algebraMap k K) l w (d r) (fun t => z t r)) ∧
      (∀ j, Reads (algebraMap k K) l w (v' j) (fun t => v t j)) := by
  have hw := inputs_tendsto b hx hy
  have ha := read_copy D Sum.inl hw hx (fun _ _ => rfl)
  have hc := read_copy D Sum.inr hw hy (fun _ _ => rfl)
  have ha₀ := copy_origin D.inverse (Sum.inl : b.J → b.J ⊕ b.J)
  have hc₀ := copy_origin D.inverse (Sum.inr : b.J → b.J ⊕ b.J)
  obtain ⟨hd₀, hv₀, h⟩ := formal_sum A ha₀ hc₀
  exact ⟨_, _, _, _, ha₀, hc₀, hd₀, hv₀, h, ha, hc, read_sum A hw hx hy ha₀ hc₀ ha hc he⟩

end SectionConjecture.LogBound.LogComparison
