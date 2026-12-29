import SectionConjecture.LogBound.SeedEstimates.SourceRecipe

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.BlockPage

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence Groups PeriodBounds Schanuel Circuit HodgeBounds
open Arena DigitWindows Nonstandard Grid Wire Wire.Register
open scoped Alphabet

variable {B : Type} {I : B → Type} {R : B → ℕ → Type}
    {σ τ : BlockShape} {U V : PairedData}

def FixedInputs (p : BlockPage I R σ U) (f : U.W →+ U.W) : Prop :=
  ∃ e : U.X ≃+ U.X, U.tr U f = e.symm.toAddMonoidHom ∧
    ∀ (a : Arena) (T : ℝ) (s : BlockStates I R a),
      run e.toEquiv (p.value T s) = p.value T s

theorem FixedInputs.id (p : BlockPage I R σ U) :
    p.FixedInputs (.id _) := by
  exact ⟨AddEquiv.refl _, U.tr_id, fun _ _ _ => run_id _⟩

theorem FixedInputs.anchor (hot : Bool) (L : Region) (n : FI)
    {f : (Band.regionWire L n).W →+ (Band.regionWire L n).W} (h : Function.Bijective f) :
    (BlockPage.anchor (Ib := I) (Rb := R) hot L n).FixedInputs f := by
  refine ⟨(PairedData.trIso _ _ (AddEquiv.ofBijective f h)).symm, ?_, fun a T s => ?_⟩
  · rw [AddEquiv.symm_symm]
    exact AddMonoidHom.ext fun _ => rfl
  · rw [BlockPage.value_anchor]
    exact a.run_anchor _ _

theorem FixedInputs.join {p : BlockPage I R σ U} {q : BlockPage I R τ V}
    {f : U.W →+ U.W} {g : V.W →+ V.W} (x : p.FixedInputs f) (y : q.FixedInputs g) :
    (p.join q).FixedInputs (f.prodMap g) := by
  obtain ⟨e, he, hp⟩ := x
  obtain ⟨d, hd, hq⟩ := y
  refine ⟨e.prodCongr d, (PairedData.tr_eq_iff ..).mpr fun c w => ?_, fun a T s => ?_⟩
  · rw [PairedData.char_prod, PairedData.char_prod]
    exact congrArg₂ (· + ·) ((PairedData.tr_eq_iff ..).mp he c.1 w.1)
      ((PairedData.tr_eq_iff ..).mp hd c.2 w.2)
  · rw [BlockPage.value_join]
    exact (Hush.run_prod e.toEquiv d.toEquiv _ _).trans (congrArg₂ _ (hp a T s) (hq a T s))

theorem FixedInputs.surjective {p : BlockPage I R σ U} {f : U.W →+ U.W}
    (h : p.FixedInputs f) : Function.Surjective f := by
  obtain ⟨e, he, -⟩ := h
  refine (PairedData.injective_tr U U f).mp ?_
  rw [he]
  exact e.symm.injective

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.BlockPage
