import SectionConjecture.LogBound.LogComparison.NearAdd

/-!
# A uniform identity for all multiples

Trperiod 779–855. Apply the addition identity to the pair consisting
of the n-th multiple and the original point. Keep the vertical
coordinate of the multiple relative to the normalized section.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LogComparison

noncomputable section

open SAV AV Vertical Vertical.Family FormalExtension InverseChart LocalSeries
open Filter Topology

variable {k K σ I : Type} [Field k] [NormedField K] [Algebra k K] {n r : ℕ}
  {G : AbVar k} {O : OriginChart G} {V : Family G n} (s : V.Normalized O)
  {u : σ → O.R} {b : Parameters O.origin u} {e : b.J ⊕ Fin n ≃ Fin r}

/-- The vertical coordinate of an integral multiple of a section value. -/
def fibre (x : O.R →ₐ[k] K) (m : ℕ) : Fin n → K := s.values (m • V.map x s.val)

theorem step {x y z : O.R →ₐ[k] K} {m : ℕ}
    (hy : O.toChart.point y = m • O.toChart.point x)
    (hz : O.toChart.point z = (m + 1) • O.toChart.point x) :
    V.map y s.val + V.map x s.val = split s z (fibre s x (m + 1) - fibre s x m) := by
  have he (a : O.R →ₐ[k] K) (i : ℕ) (ha : O.toChart.point a = i • O.toChart.point x) :
      V.map a s.val + V.ι K (fibre s x i) = i • V.map x s.val :=
    s.decompose _ a (by rw [map_nsmul, s.at_point, ha])
  rw [split, map_sub, ← add_sub_assoc, he _ _ hz, succ_nsmul, ← he _ _ hy]
  abel

omit [Algebra k K] in
theorem pack_sub (e : b.J ⊕ Fin n ≃ Fin r) (x y : Fin n → K) (i : Fin r) :
    pack e 0 (x - y) i = pack e 0 x i - pack e 0 y i := by
  obtain ⟨j | j, rfl⟩ := e.surjective i <;> simp

variable {s} [CharZero k] [Fintype σ] [CompleteSpace K] [IsUltrametricDist K]
  {f : O.R →ₐ[k] b.Series} (A : Law s K) (P : Primitive s e)
  {l : Filter I} {x : I → O.R →ₐ[k] K} {z : I → ℕ → O.R →ₐ[k] K}

include A in
theorem multiples (D : ChartInput f (algebraMap k K))
    (hc : ∀ i, P.series i ∈ convergent (algebraMap k K) b.J)
    (hx : Near O.origin l x)
    (hz : ∀ a, ∀ U ∈ 𝓝 (algebraMap k K (O.origin a)), ∀ᶠ t in l, ∀ m, z t m a ∈ U)
    (hp : ∀ t m, O.toChart.point (z t m) = m • O.toChart.point (x t)) :
    ∀ᶠ t in l, ∀ m i, value P (z t m) i + pack e 0 (fibre s (x t) m) i =
      m • value P (x t) i := by
  let L := comap (Prod.fst : I × ℕ → I) l
  have h (d : ℕ) : Near O.origin L (fun t : I × ℕ => z t.1 (t.2 + d)) := by
    intro a
    exact tendsto_def.mpr fun U hU =>
      ((hz a U hU).comap (Prod.fst : I × ℕ → I)).mono fun t ht => ht _
  have hx' : Near O.origin L (fun t : I × ℕ => x t.1) :=
    fun a => (hx a).comp tendsto_comap
  have hs := add_value A P D hc (h 0) hx' (h 1) (fun t =>
    step s (hp t.1 t.2) (hp t.1 (t.2 + 1)))
  rw [show L = comap (Prod.fst : I × ℕ → I) l from rfl, eventually_comap] at hs
  filter_upwards [hs] with t ht m i
  let a (m : ℕ) := value P (z t m) i + pack e 0 (fibre s (x t) m) i
  have ha (m) : a (m + 1) = a m + value P (x t) i := by
    have hn := ht (t, m) rfl i
    dsimp only [Nat.add_zero] at hn
    rw [pack_sub] at hn
    unfold a
    linear_combination hn
  change a m = _
  induction m with
  | zero =>
    have h₁ : a 1 = value P (x t) i := by
      have hxe : z t 1 = x t := O.toChart.point_injective (by rw [hp, one_smul])
      have hv : fibre s (x t) 1 = 0 := by
        simpa [fibre] using s.read (x t) 0
      have h₀ : pack e (0 : b.J → K) 0 i = 0 := by
        obtain ⟨j | j, rfl⟩ := e.surjective i <;> simp
      unfold a
      rw [hxe, hv, h₀, add_zero]
    rw [zero_smul]
    exact add_right_cancel ((ha 0).symm.trans (h₁.trans (zero_add _).symm))
  | succ m ih => rw [ha, ih, succ_nsmul]

end
end SectionConjecture.LogBound.LogComparison
