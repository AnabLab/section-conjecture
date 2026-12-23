import SectionConjecture.LogBound.Extension.Projected

/-!
# Small multiples in (12.1)

After fixing the target chart and the section through zero, use
factorial multiples. The vertical correction is the negative of the
vertical coordinate in the trivialization. This proves convergence
of all entries, so the multiple may be chosen after the local radii.
-/

open Filter Topology SAV

namespace SectionConjecture.LogBound

open AV Vertical

noncomputable section

variable {k : Type} [Field k] {G A : AbVar k} {n a : ℕ}
  {T : OriginChart A} {W : Family A a}

namespace Vertical.Family.Normalized

variable {L : Type} [NormedField L] [Algebra k L] {t : W.Normalized T}
  {Y : W.B L} {z : T.R → L} {u : Fin a → L}

/-- The correction term for a lift by the chosen section. -/
theorem correction (t : W.Normalized T) (X : W.B L) (q : T.R →ₐ[k] L)
    (hq : T.toChart.point q = W.π _ X) :
    t.values (W.map q t.val - X) = -t.values X := by
  have he : W.map q t.val - X = W.ι L (-t.values X) := by
    rw [map_neg, ← neg_sub]
    exact congrArg (-·) (sub_eq_iff_eq_add'.mpr (t.decompose X q hq).symm)
  rw [he, t.on_kernel]

variable [CharZero L]

theorem Logged.section (h : t.Logged Y z u) (M : ℕ) (q : T.R →ₐ[k] L)
    (hq : T.toChart.point q = M • W.π _ Y) :
    t.Logged (W.map q t.val) (M • z) (M • u - t.values (M • Y)) := by
  have he := h.change M ((t.at_point q).trans hq)
  have hm : T.toChart.point q = W.π L (M • Y) := by rw [map_nsmul, hq]
  rwa [t.correction _ q hm, ← sub_eq_add_neg] at he

theorem Logged.vertical_zero (h : t.Logged Y z u)
    (hf : Tendsto (fun j : ℕ => (j.factorial : L)) atTop (𝓝 0)) (i : Fin a) :
    Tendsto (fun j : ℕ => t.values (j.factorial • Y) i) atTop (𝓝 0) := by
  have hi := h.vertical i
  unfold HasLimit at hi
  have he := hi.mul hf
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards with j
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))

end Vertical.Family.Normalized

namespace Counterexample.Lift

variable {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {V : Family G n}
  (I : x.Lift V) (F : V.Hom W) (t : W.Normalized T)

/-- A cofinal family of admissible M in (12.1) (`eq:change`).
The three sequences tend to the origin simultaneously. Both field
bounds and the dimension bound apply to these very entries. -/
theorem multiples (ha : m ≤ a) :
    ∃ (q : ℕ → (T.R →ₐ[k] PadicAlgCl p)) (z : ℕ → T.R → PadicAlgCl p)
      (v : ℕ → Fin a → PadicAlgCl p),
      (∀ r, Tendsto (fun j => q j r) atTop (𝓝 (T.atZero (PadicAlgCl p) r))) ∧
      Tendsto z atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, T.toChart.point (q j) = j.factorial • F.base _ y ∧
        ∃ J : I.Projected t (q j), J.z = z j ∧ J.v = v j := by
  have hp : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hf : Tendsto (fun j : ℕ => (j.factorial : PadicAlgCl p)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (Local.factorial_limit (Fact.out : p.Prime) hp)
  obtain ⟨z, u, hl, _, _⟩ := F.transport t I.log
    (S := ⊤) (U := ⊤) (fun _ => trivial) le_top (fun _ => trivial) hf
  let Y := F.total (PadicAlgCl p) I.Y
  have hb : T.HasLog (W.π _ Y) z := hl.base
  obtain ⟨q, hq, hq'⟩ := hb
  have hm (w : PadicAlgCl p) :
      Tendsto (fun j : ℕ => j.factorial • w) atTop (𝓝 0) := by
    simpa only [nsmul_eq_mul, zero_mul] using hf.mul_const w
  refine ⟨q, fun j => j.factorial • z, fun j => j.factorial • u - t.values (j.factorial • Y),
    fun r => (hq' r).1, tendsto_pi_nhds.mpr fun r => hm (z r), ?_, ?_⟩
  · apply tendsto_pi_nhds.mpr
    intro i
    have he := (hm (u i)).sub (hl.vertical_zero hf i)
    rw [sub_zero] at he
    exact he
  · filter_upwards [hq] with j hj
    have eq : W.π _ Y = F.base _ y := (F.commute I.Y).trans (congrArg (F.base _) I.projection)
    have hc := hj.trans (congrArg (j.factorial • ·) eq)
    obtain ⟨J⟩ := I.projected F t ha _ _ hc
    exact ⟨hc, J, J.log.unique (hl.section _ _ hj)⟩

end Counterexample.Lift

end
end SectionConjecture.LogBound
