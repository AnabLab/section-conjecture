import SectionConjecture.LogBound.Extension.Plots

/-!
# Functoriality for morphisms of vector extensions

For §10 and Lemma 12.2 (`lem:equations`), the horizontal logarithm
only uses the source base logarithm. The vertical logarithm may use
all source entries. We prove these two bounds on the coefficient
spaces separately, without identifying a basis of differentials.
-/

open Filter Topology SAV

namespace SectionConjecture.LogBound.Vertical.Family

open AV AV.Local MvPolynomial

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {G A : AbVar k} {n a : ℕ} {V : Family G n} {W : Family A a}
  {O : OriginChart G} {T : OriginChart A}

/-- Morphisms on the base and total spaces, evaluated on k-algebras. -/
structure Hom (V : Family G n) (W : Family A a) where
  base (R : Type) [CommRing R] [Algebra k R] : G.Point R →+ A.Point R
  total (R : Type) [CommRing R] [Algebra k R] : V.B R →+ W.B R
  commute {R : Type} [CommRing R] [Algebra k R] (X : V.B R) :
    W.π R (total R X) = base R (V.π R X)
  base_map {R R' : Type} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (f : R →ₐ[k] R') (x : G.Point R) : A.map f (base R x) = base R' (G.map f x)
  total_map {R R' : Type} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (f : R →ₐ[k] R') (X : V.B R) : W.map f (total R X) = total R' (V.map f X)

namespace Normalized

variable (s : V.Normalized O)

/-- The chart σ(x)+v on the total space, with generic vertical
entries X₀,…,Xₙ₋₁. -/
def full : V.B (MvPolynomial (Fin n) O.R) :=
  V.map (IsScalarTower.toAlgHom k O.R _) s.val + V.ι _ X

theorem eval_full (x : O.R →ₐ[k] L) (y : Fin n → L) :
    V.map (productEval x y) s.full = V.map x s.val + V.ι L y := by
  have h : (productEval x y).comp (IsScalarTower.toAlgHom k O.R _) = x := by
    apply AlgHom.ext
    intro r
    change productEval x y (algebraMap O.R _ r) = x r
    rw [MvPolynomial.algebraMap_eq, productEval_C]
  have h' : productEval x y ∘ X = y := funext (productEval_X x y)
  rw [full, map_add, V.comp, h, V.vector, h']

theorem zero_full (L : Type) [NormedField L] [Algebra k L] :
    V.map (productEval (O.atZero L) (0 : Fin n → L)) s.full = 0 := by
  rw [s.eval_full, s.at_zero, map_zero, zero_add]

end Normalized

namespace Hom

variable (F : Hom V W) {S U : Submodule k L}

/-- The new base logarithm is a k-linear combination of base entries.
No auxiliary vertical coordinate enters this conclusion. -/
theorem horizontal (T : OriginChart A) {y : G.Point L} {z : O.R → L}
    (h : O.HasLog y z) (hs : ∀ r, z r ∈ S) :
    ∃ z', T.HasLog (F.base L y) z' ∧ ∀ r, z' r ∈ S := by
  obtain ⟨u, hu, ht⟩ := h
  have hc : Along S u (O.atZero L) := fun r =>
    ⟨⟨O.origin r, rfl⟩, (ht r).1, z r, hs r, (ht r).2⟩
  apply hc.base T (F.base _ (chartPoint O)) _
  · rw [F.base_map]
    change F.base L (O.toChart.point (O.atZero L)) = _
    rw [O.point_atZero, map_zero]
  · filter_upwards [hu] with j hj
    rw [F.base_map]
    change F.base L (O.toChart.point (u j)) = _
    rw [hj, map_nsmul]

variable [CharZero L] {s : V.Normalized O} {Y : V.B L} {z : O.R → L} {u : Fin n → L}

private theorem vertical_entries (h : s.Logged Y z u) (hu : ∀ i, u i ∈ U)
    (hf : Tendsto (fun j : ℕ => (j.factorial : L)) atTop (𝓝 0)) (i : Fin n) :
    First U (fun j => s.values (j.factorial • Y) i) 0 := by
  have ht := h.vertical i
  unfold HasLimit divided at ht
  refine ⟨⟨0, map_zero _⟩, ?_, u i, hu i, by simpa only [sub_zero] using ht⟩
  have he := ht.mul hf
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards with j
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]

/-- The output of a morphism still lies on the logarithm graph, with
controlled fields of definition for the two parts. -/
theorem transport (t : W.Normalized T) (h : s.Logged Y z u)
    (hs : ∀ r, z r ∈ S) (hsu : S ≤ U) (hu : ∀ i, u i ∈ U)
    (hf : Tendsto (fun j : ℕ => (j.factorial : L)) atTop (𝓝 0)) :
    ∃ z' u', t.Logged (F.total L Y) z' u' ∧ (∀ r, z' r ∈ S) ∧ ∀ i, u' i ∈ U := by
  obtain ⟨z', hz', hs'⟩ := F.horizontal T h.base hs
  obtain ⟨x, hx, ht⟩ := h.base
  have hc : Along U x (O.atZero L) := fun r =>
    ⟨⟨O.origin r, rfl⟩, (ht r).1, z r, hsu (hs r), (ht r).2⟩
  have ha := hc.product (fun j => s.values (j.factorial • Y)) (vertical_entries h hu hf)
  have he := ha.vertical t (F.total _ s.full) (F.total L Y)
  have h₀ : W.map (productEval (O.atZero L) (0 : Fin n → L)) (F.total _ s.full) = 0 := by
    rw [F.total_map, s.zero_full, map_zero]
  have hm : ∀ᶠ j in atTop, W.map (productEval (x j) (s.values (j.factorial • Y)))
      (F.total _ s.full) = j.factorial • F.total L Y := by
    filter_upwards [hx] with j hj
    have hp : O.toChart.point (x j) = V.π L (j.factorial • Y) := by rw [map_nsmul, hj]
    rw [F.total_map, s.eval_full, s.decompose _ _ hp, map_nsmul]
  obtain ⟨u', hv, hu'⟩ := he h₀ hm
  exact ⟨z', u', ⟨by rw [F.commute]; exact hz', hv⟩, hs', hu'⟩

end Hom
end
end SectionConjecture.LogBound.Vertical.Family
