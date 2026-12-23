import SectionConjecture.LogBound.Division.Equations

/-!
# The division graph in the truncated local ring

Specialize the fixed list of polynomial equations in Lemma 12.2
through any embedding into ℂ. If the denominator is nonzero at the
centre, it is invertible at every order of Taylor expansion. This
gives the graph required by the tangent and rank argument.
-/

open SAV MvPolynomial

namespace SectionConjecture.LogBound.Division

open AV Vertical Equations Equations.Jet.Ambient Evaluation Clearing

noncomputable section

namespace Evaluation

variable {k : Type} [Field k] [Algebra k ℂ] {ι τ : Type}

/-- A nonzero constant term gives a unit in the ambient jet algebra. -/
theorem unit_constant {i : ℕ} (z : Space ℂ ι (i + 1))
    (h : IsUnit (constant ι i z)) : IsUnit z := by
  have hn : IsNilpotent (z - algebraMap ℂ _ (constant ι i z)) := by
    have hm := Ideal.pow_mem_pow ((centre ι i).reduce z) (i + 1)
    rw [nilpotent] at hm
    exact ⟨i + 1, Ideal.mem_bot.mp hm⟩
  have hu := h.map (algebraMap ℂ (Space ℂ ι (i + 1)))
  have he := hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  rwa [add_sub_cancel] at he

/-- Every allowed denominator stays a unit after imposing the
equations of the chosen centre. -/
theorem unit (i : ℕ) (c : ι → ℂ) (g : τ → MvPolynomial ι ℂ) (p : MvPolynomial ι k)
    (h : IsUnit (aeval c p)) : IsUnit (aeval (input i c g) p) := by
  let P := MvPolynomial.map (algebraMap k ℂ) p
  have he : IsUnit (taylor (i + 1) c P) := by
    apply unit_constant
    rw [eval]
    unfold P
    rwa [aeval_map_algebraMap]
  have he' := he.map (project i c g)
  rw [taylor, comp_aeval_apply] at he'
  rw [← aeval_map_algebraMap ℂ]
  exact he'

end Evaluation

namespace Formula

variable {k : Type} [Field k] [Algebra k ℂ]
  {G : AbVar k} {O : OriginChart G} {σ ρ : Type} {n D h : ℕ}
  {V : Family G n} {s : V.Normalized O} {u : σ → O.R} {F : Formula k σ n}
  {E : Relations.System k (Slots σ ρ n) h} (H : Forms E.poly) (B : Presentation k u)

/-- The defining equations in a complex realization. -/
def complex (F : Formula k σ n) (D : ℕ) (j : Fin B.count ⊕ ↥(E.freeᶜ)) :=
  MvPolynomial.map (algebraMap k ℂ) (F.equations H B D j)

/-- The source equations vanish at the centre after base change. -/
theorem complex_vanish (hf : Computes s u D F) {x y : Tuple O ρ n ℂ} (hm : Maps s D x y)
    (hb : IsUnit (aeval (x.entries u) (F.bottom ρ))) (hy : E.At (y.entries u))
    (j : Fin B.count ⊕ ↥(E.freeᶜ)) : aeval (x.entries u) (F.complex H B D j) = 0 := by
  rw [complex, aeval_map_algebraMap]
  exact vanish H B hf hm hb hy.vanish j

/-- Realize (12.6) in the quotient at an arbitrary positive jet order.
The denominator condition is only at the ordinary complex centre. -/
theorem graph (hf : Computes s u D F) {x y : Tuple O ρ n ℂ} (hm : Maps s D x y)
    (hb : IsUnit (aeval (x.entries u) (F.bottom ρ))) (hy : E.At (y.entries u)) (i : ℕ) :
    Nonempty (Graph s D u i (x.entries u) (F.complex H B D)
      (E.baseChange (algebraMap k ℂ)) (y.entries u)) := by
  let c := x.entries u
  let g := F.complex H B D
  have hz : ∀ j, aeval c (g j) = 0 := complex_vanish H B hf hm hb hy
  have hu := Evaluation.unit i c g (F.bottom ρ) hb
  have ht (j) : aeval (input i c g) (F.equations H B D j) = 0 := by
    rw [← aeval_map_algebraMap ℂ]
    exact holds (c := c) (g := g) i j
  obtain ⟨X, Y, hM, hX, hY⟩ := solve H B hf (input i c g) ht hu
  let r := (residue i hz).restrictScalars k
  have hx : X.map r = x := by
    apply Tuple.injective u B.generators
    dsimp only
    rw [Tuple.map_entries, hX]
    exact residue_input i hz
  have he := hM.map r
  rw [hx] at he
  have htarg : residue i hz ∘ Y.entries u = y.entries u := by
    change r ∘ Y.entries u = _
    rw [← Tuple.map_entries, he.unique hm]
  refine ⟨⟨hz, X, Y, hM, hX, htarg, ?_⟩⟩
  intro j
  change aeval (Y.entries u) (MvPolynomial.map (algebraMap k ℂ) (E.poly j)) = 0
  exact (aeval_map_algebraMap ℂ _ _).trans (hY j)

/-- The diagonal minor at the target after the same base change. -/
theorem base_minor {a : Slots σ ρ n → ℂ} (ha : E.At a) :
    (E.baseChange (algebraMap k ℂ)).At a := by
  constructor
  · intro j
    exact (aeval_map_algebraMap ℂ a (E.poly j)).trans (ha.vanish j)
  · intro j
    change aeval a (pderiv j.val (MvPolynomial.map (algebraMap k ℂ) (E.poly j))) ≠ 0
    rw [pderiv_map, aeval_map_algebraMap]
    exact ha.pivot j

variable [Fintype σ] [Fintype ρ]

/-- The Taylor rank estimate of Lemma 12.2 for the fixed source
polynomials, after the actual division pullback. The nonzero
Jacobian condition is at the target, before division. -/
theorem rank (hd : 0 < D) (hf : Computes s u D F) {x y : Tuple O ρ n ℂ} (hm : Maps s D x y)
    (hb : IsUnit (aeval (x.entries u) (F.bottom ρ))) (hy : E.At (y.entries u))
    (i R : ℕ) (hr : i + 1 ≤ R) :
    Module.finrank ℂ (Space ℂ (Slots σ ρ n) (i + 1)) -
      Module.finrank ℂ (span (i + 1) R (x.entries u) (F.complex H B D)) ≤
        (i + 1) ^ (h - 1) := by
  obtain ⟨b⟩ := graph H B hf hm hb hy i
  exact b.rank B.generators hd (base_minor hy) hr

/-- The same construction as an input to the rank table, with
an arbitrary arc through the centre. -/
def smooth (hd : 0 < D) (hf : Computes s u D F) {x y : Tuple O ρ n ℂ} (hm : Maps s D x y)
    (hb : IsUnit (aeval (x.entries u) (F.bottom ρ))) (hy : E.At (y.entries u))
    (i R : ℕ) (hr : i + 1 ≤ R) (arc : Arc (Slots σ ρ n) i) : Ranks.Smooth h (i + 1) :=
  (graph H B hf hm hb hy i).some.smooth B.generators hd (base_minor hy) hr arc

end Formula

end
end SectionConjecture.LogBound.Division
