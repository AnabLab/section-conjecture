import SectionConjecture.LogBound.FullRows.Leaf
import SectionConjecture.LogBound.FullRows.ReadingGates
import SectionConjecture.LogBound.FourierPump.LocalEval
import SectionConjecture.LogBound.MovingGates.Eval

/-!
# Matched leaf gates at a finite place

Proof-OrdinaryRun §14 and Proof-InternalSpecialization §1: at the issued tuple, the leaf gates of
the arc row and of the matched common row have the same frozen units. This file proves the local
lemma behind it. Two presentations of one leaf gate, possibly in different variables and over
different number fields, with the same ports, preparations and template permutation, have equal
frozen units at their tuples once their moving gates and their seed gates have equal evaluations
at every phased argument (the sampling variable turned by the `n`-th roots of unity, the cusp root
by the `d`-th roots). The frozen unit only sees the evaluation of the Fourier conjugate, which is
the Fourier projection of the evaluations at the phased arguments (`FourierPump.evalM_pump_eq`).

* `FourierPump.absolute_pump_normed`: the Fourier conjugate converges absolutely wherever the
  matrix does, at every normed field.
* `evalM_sampledOp`, `absoluteM_sampledOp`: the evaluation of the sampled operator is the
  Kronecker product of the evaluations of the moving and the seed gate.
* `leafGate_val`, `leafGate_inv_val`, `evalM_leafGate`, `absoluteM_leafGate`,
  `absoluteM_leafGate_inv`: the leaf gate and its inverse, their evaluation and absolute
  convergence.
* `frozenUnit_congr`, `frozenUnit_downU`: frozen units agree when the relabelled evaluations
  agree, in particular for a stored gate and its gate over the number field.
* `leafGate_matched`: the frozen units of two matched leaf gates agree.
* `evalM_movingGate_congr`, `phase_comp_eq`: the inputs of `leafGate_matched`, for moving gates
  with equal evaluated markings and for one seed gate on both sides.
-/

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux Groups
open HodgeBounds FourierGates Matrix OAI.Analysis.PermutationMatrix MarkedSystems MarkedCharts
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open scoped Kronecker

namespace FourierPump

variable {J K X : Type} [Field K] [Fintype J] (js jc : J) (ζ : K) (n d : ℕ) [NeZero n] [NeZero d]
  {W : Type} [NormedField W]

/-- **The Fourier conjugate converges absolutely wherever the matrix does**, at every normed
field: each coefficient of the conjugate is a coefficient of the matrix times a root of unity, or
zero. -/
theorem absolute_pump_normed {σ : K →+* W} {z : J → W} {M : Matrix X X (Puiseux J K)}
    (hζ : IsPrimitiveRoot ζ d) (ha : AbsoluteM σ z M) :
    AbsoluteM σ z (pump js jc ζ n d M) := by
  have hz : ‖σ ζ‖ = 1 :=
    norm_eq_one_of_pow_eq_one (NeZero.ne d) (by rw [← map_pow, hζ.pow_eq_one, map_one])
  intro x y
  constructor
  · intro i hi
    apply (ha x.2.2 y.2.2).regular
    intro h0
    exact hi (by simp [pump, h0])
  · refine (ha x.2.2 y.2.2).summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
    change ‖σ (coeffM (pump js jc ζ n d M) i x y) * mon z i‖ ≤
      ‖σ (coeffM M i x.2.2 y.2.2) * mon z i‖
    rw [coeffM_pump]
    simp only [kroneckerMap_apply, Pump.kick, Pump.flag, diagonal_apply, of_apply]
    split_ifs <;> simp [hz] <;> positivity

end FourierPump

namespace FullRows

section Eval

variable {J K X Y A : Type} [Field K] [Fintype J] {W : Type} [NormedField W] (σ : K →+* W)
  (z : J → W)

/-- Evaluation commutes with the Kronecker product by the identity, without any convergence. -/
theorem evalM_kron_one [DecidableEq A] (M : Matrix X Y (Puiseux J K)) :
    evalM σ z (M ⊗ₖ (1 : Matrix A A (Puiseux J K))) = evalM σ z M ⊗ₖ 1 := by
  ext ⟨x, a⟩ ⟨y, b⟩
  simp only [evalM_apply, kroneckerMap_apply, one_apply]
  split_ifs <;> simp

variable {I I' XM XS : Type} [Fintype I] [Fintype I'] [Fintype XM] [DecidableEq XM]
  [Fintype XS] [DecidableEq XS]

/-- The sampled operator converges absolutely where its moving and seed gates do. -/
theorem absoluteM_sampledOp (σ : qbar →+* W) {ψM : I ↪ J} {ψS : I' ↪ J} {gM : Air I qbar XM}
    {gS : Air I' qbar XS} (hM : AbsoluteM σ (z ∘ ψM) gM.val) (hS : AbsoluteM σ (z ∘ ψS) gS.val) :
    AbsoluteM σ z (sampledOp ψM ψS gM gS).val :=
  ((absoluteM_rename ψM gM.val σ z).mpr hM).kron ((absoluteM_rename ψS gS.val σ z).mpr hS)

/-- **The evaluation of the sampled operator** is the Kronecker product of the evaluations of the
moving gate and of the seed gate, each at the tuple restricted to its variables. -/
theorem evalM_sampledOp [CompleteSpace W] (σ : qbar →+* W) {ψM : I ↪ J} {ψS : I' ↪ J}
    {gM : Air I qbar XM} {gS : Air I' qbar XS} (hM : AbsoluteM σ (z ∘ ψM) gM.val)
    (hS : AbsoluteM σ (z ∘ ψS) gS.val) :
    evalM σ z (sampledOp ψM ψS gM gS).val =
      evalM σ (z ∘ ψM) gM.val ⊗ₖ evalM σ (z ∘ ψS) gS.val := by
  rw [sampledOp, glTens_val, renameGate_val, renameGate_val,
    evalM_kron ((absoluteM_rename ψM gM.val σ z).mpr hM) ((absoluteM_rename ψS gS.val σ z).mpr hS),
    evalM_rename, evalM_rename]

variable [DecidableEq J] (js jc : J) (n d : ℕ)

omit [Fintype I'] in
/-- Phasing keeps the absolute convergence of a matrix in fewer variables. -/
theorem absoluteM_phase_comp (hj : js ≠ jc) {ω θ : W} (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) (m : Fin n)
    (b : Fin d) {ψ : I ↪ J} {M : Matrix X Y (Puiseux I K)} (h : AbsoluteM σ (z ∘ ψ) M) :
    AbsoluteM σ (FourierPump.phase js jc n d ω θ z m b ∘ ψ) M := by
  exact (absoluteM_rename ψ M σ _).mp fun x x' =>
    FourierPump.absolute_phase js jc n d hj hω hθ m b ((absoluteM_rename ψ M σ z).mpr h x x')

end Eval

section Leaf

variable {J K X A P : Type} [Field K] [Fintype J] [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Fintype P] [DecidableEq P]
  (js jc : J) (n d : ℕ) [NeZero n] [NeZero d] (φ : K →+* qbar) {ζ : K} (h : IsPrimitiveRoot ζ d)
  (eM : Pump.Hub n d X × A ≃ P) (τ : Equiv.Perm P)

omit [Fintype J] in
/-- The matrix of a leaf gate. -/
theorem leafGate_val (g : Air J qbar X) :
    (leafGate js jc n d φ h eM τ g).val =
      (reindex eM eM (FourierPump.pump js jc (φ ζ) n d g.val ⊗ₖ 1)).submatrix τ.symm id := by
  rw [leafGate, Units.val_mul, glPerm_val, glReindex_val, glTens_val, pmat_mul]
  rfl

omit [Fintype J] in
/-- The matrix of the inverse of a leaf gate. -/
theorem leafGate_inv_val (g : Air J qbar X) :
    ((leafGate js jc n d φ h eM τ g)⁻¹).val =
      (reindex eM eM (FourierPump.pump js jc (φ ζ) n d (g⁻¹).val ⊗ₖ 1)).submatrix id τ.symm := by
  rw [leafGate, _root_.mul_inv_rev, Units.val_mul, glPerm_inv_val, ← map_inv, glReindex_val,
    glTens_inv_val, FourierPump.pumpU_inv_val, inv_one, Units.val_one, mul_pmat]

variable {W : Type} [NormedField W] (σ : qbar →+* W) (z : J → W)

/-- **The evaluation of a leaf gate**: the evaluation of the Fourier conjugate, with the identity
on the remaining registers, reindexed and permuted. -/
theorem evalM_leafGate (g : Air J qbar X) :
    evalM σ z (leafGate js jc n d φ h eM τ g).val =
      (reindex eM eM (evalM σ z (FourierPump.pump js jc (φ ζ) n d g.val) ⊗ₖ 1)).submatrix
        τ.symm id := by
  rw [leafGate_val, ← evalM_kron_one]
  rfl

/-- A leaf gate converges absolutely where its sampled operator does. -/
theorem absoluteM_leafGate {g : Air J qbar X} (hg : AbsoluteM σ z g.val) :
    AbsoluteM σ z (leafGate js jc n d φ h eM τ g).val := by
  rw [leafGate_val]
  exact fun x y => ((FourierPump.absolute_pump_normed js jc (φ ζ) n d
    (h.map_of_injective φ.injective) hg).kron absoluteM_one) _ _

/-- The inverse of a leaf gate converges absolutely where the inverse of its sampled operator
does. -/
theorem absoluteM_leafGate_inv {g : Air J qbar X} (hg : AbsoluteM σ z (g⁻¹).val) :
    AbsoluteM σ z ((leafGate js jc n d φ h eM τ g)⁻¹).val := by
  rw [leafGate_inv_val]
  exact fun x y => ((FourierPump.absolute_pump_normed js jc (φ ζ) n d
    (h.map_of_injective φ.injective) hg).kron absoluteM_one) _ _

end Leaf

section Matched

variable [HasFullValueGroup] {p : ℕ} [Fact p.Prime]

/-- **Frozen units agree when their relabelled evaluations agree**, for units in possibly
different variables, over different coefficient fields, on different ports. -/
theorem frozenUnit_congr (E : LocalPriceExtension p) {J J' K K' X' P P' : Type} [Field K]
    [Field K'] [Fintype J] [Fintype J'] [Fintype X'] [DecidableEq X'] [Fintype P] [DecidableEq P]
    [Fintype P'] [DecidableEq P'] {σ : K →+* ℂ_[p]} {σ' : K' →+* ℂ_[p]} {y : J → ℂ_[p]}
    {y' : J' → ℂ_[p]} {rel : X' ≃ P} {rel' : X' ≃ P'} {G : (Matrix P P (Puiseux J K))ˣ}
    {G' : (Matrix P' P' (Puiseux J' K'))ˣ} (h : AbsoluteM σ y G.val) (h' : AbsoluteM σ y G.inv)
    (k : AbsoluteM σ' y' G'.val) (k' : AbsoluteM σ' y' G'.inv)
    (hG : (evalM σ y G.val).submatrix rel rel = (evalM σ' y' G'.val).submatrix rel' rel') :
    frozenUnit E σ y rel G h h' = frozenUnit E σ' y' rel' G' k k' :=
  Units.ext <| Matrix.ext fun x x' => congrArg E.ι (congrFun (congrFun hG x) x')

/-- **Frozen units over a subfield.** A gate with coefficients in `L` that comes from a gate over
`K` along `φ` (for instance a stored gate over `qbar`) has the same frozen unit along `σ` as its
gate over `K` along `σ ∘ φ`. -/
theorem frozenUnit_downU (E : LocalPriceExtension p) {J K L X' P : Type} [Field K] [Field L]
    [Fintype J] [Fintype X'] [DecidableEq X'] [Fintype P] [DecidableEq P] (φ : K →+* L)
    (σ : L →+* ℂ_[p]) (y : J → ℂ_[p]) (rel : X' ≃ P) {G : (Matrix P P (Puiseux J L))ˣ}
    (hG : upU φ (downU φ G) = G) (k : AbsoluteM (σ.comp φ) y (downU φ G).val)
    (k' : AbsoluteM (σ.comp φ) y (downU φ G).inv) (h : AbsoluteM σ y G.val)
    (h' : AbsoluteM σ y G.inv) :
    frozenUnit E (σ.comp φ) y rel (downU φ G) k k' = frozenUnit E σ y rel G h h' := by
  refine frozenUnit_congr E k k' h h' ?_
  have hv : G.val = (downU φ G).val.map (up φ) := by rw [← upU_val, hG]
  rw [hv]
  rfl

variable {n d : ℕ} [NeZero n] [NeZero d] {XM XS A P R : Type} [Fintype XM] [DecidableEq XM]
  [Fintype XS] [DecidableEq XS] [Fintype A] [DecidableEq A] [Fintype P] [DecidableEq P]
  [Fintype R] [DecidableEq R]
  {I I' J K : Type} [Fintype I] [Fintype I'] [Fintype J] [DecidableEq J] [Field K]
  {L L' M K' : Type} [Fintype L] [Fintype L'] [Fintype M] [DecidableEq M] [Field K']

/-- **Matched leaf gates have equal frozen units.** Two presentations of a leaf gate: in the
variables `J` and `M`, over fields `K` and `K'` with primitive `d`-th roots `ζ` and `ζ'`,
with sampling variables `js`, `js'` and cusp roots `jc`, `jc'`, moving gates `gM`, `gM'` and seed
gates `gS`, `gS'` renamed into the variables, and tuples `y`, `y'` at which the moving and seed
gates converge absolutely. Both share the ports, the preparations `eM`, the template
permutation `τ` and the relabelling `rel` from the register. If the moving gates, and the seed
gates, have equal evaluations at every phased argument (`js` turned by `ω ^ m` for a primitive
`n`-th root `ω`, `jc` by the `b`-th power of the image of the `d`-th root), then the two leaf
gates have equal frozen units at their tuples. -/
theorem leafGate_matched (E : LocalPriceExtension p) (σ : qbar →+* ℂ_[p]) {ω : ℂ_[p]}
    (hω : IsPrimitiveRoot ω n) (eM : Pump.Hub n d (XM × XS) × A ≃ P) (τ : Equiv.Perm P)
    (rel : R ≃ P) {js jc : J} (hj : js ≠ jc) (φ : K →+* qbar) {ζ : K} (h : IsPrimitiveRoot ζ d)
    {ψM : I ↪ J} {ψS : I' ↪ J} {gM : Air I qbar XM} {gS : Air I' qbar XS} {y : J → ℂ_[p]}
    (hM : AbsoluteM σ (y ∘ ψM) gM.val) (hS : AbsoluteM σ (y ∘ ψS) gS.val)
    {js' jc' : M} (hj' : js' ≠ jc') (φ' : K' →+* qbar) {ζ' : K'} (h' : IsPrimitiveRoot ζ' d)
    {ψM' : L ↪ M} {ψS' : L' ↪ M} {gM' : Air L qbar XM} {gS' : Air L' qbar XS} {y' : M → ℂ_[p]}
    (hM' : AbsoluteM σ (y' ∘ ψM') gM'.val) (hS' : AbsoluteM σ (y' ∘ ψS') gS'.val)
    (eqM : ∀ m b, evalM σ (FourierPump.phase js jc n d ω (σ (φ ζ)) y m b ∘ ψM) gM.val =
      evalM σ (FourierPump.phase js' jc' n d ω (σ (φ' ζ')) y' m b ∘ ψM') gM'.val)
    (eqS : ∀ m b, evalM σ (FourierPump.phase js jc n d ω (σ (φ ζ)) y m b ∘ ψS) gS.val =
      evalM σ (FourierPump.phase js' jc' n d ω (σ (φ' ζ')) y' m b ∘ ψS') gS'.val)
    (k₁ : AbsoluteM σ y (leafGate js jc n d φ h eM τ (sampledOp ψM ψS gM gS)).val)
    (k₂ : AbsoluteM σ y (leafGate js jc n d φ h eM τ (sampledOp ψM ψS gM gS)).inv)
    (k₁' : AbsoluteM σ y' (leafGate js' jc' n d φ' h' eM τ (sampledOp ψM' ψS' gM' gS')).val)
    (k₂' : AbsoluteM σ y' (leafGate js' jc' n d φ' h' eM τ (sampledOp ψM' ψS' gM' gS')).inv) :
    frozenUnit E σ y rel (leafGate js jc n d φ h eM τ (sampledOp ψM ψS gM gS)) k₁ k₂ =
      frozenUnit E σ y' rel (leafGate js' jc' n d φ' h' eM τ (sampledOp ψM' ψS' gM' gS'))
        k₁' k₂' := by
  have hr : IsPrimitiveRoot (φ ζ) d := h.map_of_injective φ.injective
  have hr' : IsPrimitiveRoot (φ' ζ') d := h'.map_of_injective φ'.injective
  have hn1 : ‖ω‖ = 1 :=
    FourierPump.norm_eq_one_of_pow_eq_one (NeZero.ne n) hω.pow_eq_one
  have hd1 : ‖σ (φ ζ)‖ = 1 := FourierPump.norm_eq_one_of_pow_eq_one (NeZero.ne d)
    (by rw [← map_pow, hr.pow_eq_one, map_one])
  have hd1' : ‖σ (φ' ζ')‖ = 1 := FourierPump.norm_eq_one_of_pow_eq_one (NeZero.ne d)
    (by rw [← map_pow, hr'.pow_eq_one, map_one])
  have key := FourierPump.evalM_pump_eq js jc n d (φ ζ) js' jc' (φ' ζ') hj hj' hω hr hr'
    (absoluteM_sampledOp y σ hM hS) (absoluteM_sampledOp y' σ hM' hS') (Equiv.refl _)
    fun m b => by
      rw [evalM_sampledOp _ σ (absoluteM_phase_comp σ y js jc n d hj hn1 hd1 m b hM)
          (absoluteM_phase_comp σ y js jc n d hj hn1 hd1 m b hS),
        evalM_sampledOp _ σ (absoluteM_phase_comp σ y' js' jc' n d hj' hn1 hd1' m b hM')
          (absoluteM_phase_comp σ y' js' jc' n d hj' hn1 hd1' m b hS'), eqM, eqS]
      rfl
  refine frozenUnit_congr E k₁ k₂ k₁' k₂' ?_
  rw [evalM_leafGate, evalM_leafGate, key]
  rfl

end Matched

section Inputs

variable {W : Type} [NormedField W]

/-- **Moving gates with equal evaluated markings have equal evaluations**, in possibly different
variables. At every phased argument this is the input `eqM` of `leafGate_matched` for moving
leaf gates. -/
theorem evalM_movingGate_congr [CompleteSpace W] {S : Bottom} {M : MarkedChart S} {L : Type}
    [Fintype L] [DecidableEq L] {J J' : Type} [Fintype J] [Fintype J'] (σ : qbar →+* W)
    {z : J → W} {z' : J' → W} (ρ : M.G → Equiv.Perm L) (D m : ℕ) {n : ℕ}
    (shear : Fin (n + 1) → Equiv.Perm L) {γ : Fin (n + 1) → (M.F.A →+* Puiseux J qbar)}
    {γ' : Fin (n + 1) → (M.F.A →+* Puiseux J' qbar)} (hγ : ∀ i f, Absolute σ z (γ i f))
    (hγ' : ∀ i f, Absolute σ z' (γ' i f)) (h : ∀ i f, eval σ z (γ i f) = eval σ z' (γ' i f)) :
    evalM σ z (MovingGates.gate HahnSeries.C ρ D m shear γ).val =
      evalM σ z' (MovingGates.gate HahnSeries.C ρ D m shear γ').val := by
  have he : MovingGates.evalMarkings σ z hγ = MovingGates.evalMarkings σ z' hγ' :=
    funext fun i => RingHom.ext (h i)
  rw [MovingGates.evalM_gate σ z ρ D m shear hγ, MovingGates.evalM_gate σ z' ρ D m shear hγ', he]

/-- **Phasing commutes with matching renamings.** If two renamings of the variables `I` agree on
the tuples and send the same variables to the sampling variables and to the cusp roots, the
phased tuples agree on `I`. For one seed gate on both sides this gives the input `eqS` of
`leafGate_matched`. -/
theorem phase_comp_eq {I J J' : Type} [DecidableEq J] [DecidableEq J'] (js jc : J) (js' jc' : J')
    (n d : ℕ) (ω θ : W) {y : J → W} {y' : J' → W} {ψ : I → J} {ψ' : I → J'}
    (hy : y ∘ ψ = y' ∘ ψ') (hs : ∀ i, ψ i = js ↔ ψ' i = js') (hc : ∀ i, ψ i = jc ↔ ψ' i = jc')
    (m : Fin n) (b : Fin d) :
    FourierPump.phase js jc n d ω θ y m b ∘ ψ = FourierPump.phase js' jc' n d ω θ y' m b ∘ ψ' := by
  funext i
  have hi := congrFun hy i
  simp only [Function.comp_apply] at hi ⊢
  simp only [FourierPump.phase, hi, hs i, hc i]

end Inputs

end FullRows

end

end SectionConjecture.LogBound
