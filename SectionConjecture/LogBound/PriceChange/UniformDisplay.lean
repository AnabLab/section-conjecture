import SectionConjecture.LogBound.LeafTemplates.Display

/-!
# Digit coordinates before selection

Proof-PrescribedRows §§1–2, Proof-TemplateProducts §§3–4. Work on
arithmetic registers throughout. One list of registers and one tuple
permutation must work at every price system. Their choice therefore
precedes both the choice of prices and the proof of warmth.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit Presentation FlagTests
open TapTemplates ValuedProducts AdmissibleGate AdmissibleGate.PermTrace
open scoped Classical

variable [OperatorBounds] {ι : Type} {X Y Z T : Reg ι}

/-- Points on the same arithmetic register at every price system. -/
abbrev UniformPoint (X : Reg ι) := ∀ C : PriceSystem ι, Hall C (X.safe C.mood)

namespace UniformPoint

abbrev origin (X : Reg ι) : UniformPoint X := fun C => hallO C (X.safe C.mood)

abbrev pair (x : UniformPoint X) (y : UniformPoint Y) : UniformPoint (X.prod Y) :=
  fun C => x C ⊠ y C

abbrev permute (x : UniformPoint X) (e : ∀ i, X i ≃ Y i) : UniformPoint Y :=
  fun C => run (AdmissibleGate.perm e : X.safe C.mood ⇝ Y.safe C.mood) (x C)

abbrev digit (X : Reg ι) (w : ℝ) : UniformPoint X :=
  fun C => C.ghz (X.safe C.mood) 0 w

variable {g : ℕ}

abbrev tuple (D : Fin g → Reg ι) : Reg ι := Reg.mkOf fun i => ∀ j, D j i

abbrev digits (D : Fin g → Reg ι) (u : Fin g → ℝ) : UniformPoint (tuple D) :=
  fun C => templates C (fun j => (D j).safe C.mood) u

end UniformPoint

open UniformPoint

/-- The permutation must be chosen before the price system. -/
def UniformExchange (x : UniformPoint X) (y : UniformPoint Y) : Prop :=
  ∃ e : ∀ i, X i ≃ Y i, ∀ C : PriceSystem ι, FlagTemplateLaws C →
    permute x e C = y C

/-- Arithmetic presentation by digits and one spare register. -/
def UniformDisplay (x : UniformPoint X) (u : List ℝ) : Prop :=
  ∃ (D : Fin u.length → Reg ι) (B : Reg ι),
    UniformExchange (pair (digits D u.get) (origin B)) x

/-- Retain the order of the active digits when appending more factors. -/
def UniformPrefixes (x : UniformPoint X) (u : List ℝ) : Prop :=
  ∀ ⦃Y : Reg ι⦄ ⦃y : UniformPoint Y⦄ ⦃v : List ℝ⦄, UniformDisplay y v →
    UniformDisplay (pair x y) (u ++ v)

variable {x : UniformPoint X} {y : UniformPoint Y} {z : UniformPoint Z}
    {u v : List ℝ}

theorem UniformExchange.refl (x : UniformPoint X) : UniformExchange x x :=
  ⟨fun _ => Equiv.refl _, fun C _ => run_perm_refl (x C)⟩

theorem UniformExchange.symm (h : UniformExchange x y) : UniformExchange y x := by
  obtain ⟨e, he⟩ := h
  refine ⟨fun i => (e i).symm, fun C L => ?_⟩
  unfold permute
  rw [← he C L]
  exact run_inv (AdmissibleGate.perm e) (x C)

theorem UniformExchange.trans (h : UniformExchange x y) (k : UniformExchange y z) :
    UniformExchange x z := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := k
  refine ⟨fun i => (e i).trans (f i), fun C L => ?_⟩
  rw [← hf C L]
  unfold permute
  rw [← he C L]
  unfold permute
  rw [← run_seq, perm_seq]

theorem UniformExchange.prod {w : UniformPoint T} (h : UniformExchange x y)
    (k : UniformExchange z w) : UniformExchange (pair x z) (pair y w) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := k
  refine ⟨fun i => (e i).prodCongr (f i), fun C L => ?_⟩
  unfold permute UniformPoint.pair
  rw [← he C L, ← hf C L]
  unfold permute
  rw [← run_par, perm_par]

theorem UniformExchange.assoc (x : UniformPoint X) (y : UniformPoint Y) (z : UniformPoint Z) :
    UniformExchange (pair (pair x y) z) (pair x (pair y z)) :=
  ⟨fun _ => Equiv.prodAssoc _ _ _, fun C _ => run_assoc (x C) (y C) (z C)⟩

theorem UniformExchange.swap (x : UniformPoint X) (y : UniformPoint Y) :
    UniformExchange (pair x y) (pair y x) :=
  ⟨fun _ => Equiv.prodComm _ _, fun C _ => run_swap (x C) (y C)⟩

theorem UniformExchange.right (x : UniformPoint X) :
    UniformExchange (pair x (UniformPoint.origin (Reg.const ι Unit))) x :=
  ⟨fun _ => Equiv.prodPUnit _, fun C _ => run_right (x C)⟩

theorem UniformDisplay.move (h : UniformDisplay x u) (e : UniformExchange x y) :
    UniformDisplay y u := by
  obtain ⟨D, B, he⟩ := h
  exact ⟨D, B, he.trans e⟩

theorem UniformDisplay.origin (X : Reg ι) : UniformDisplay (UniformPoint.origin X) [] := by
  let D : Fin 0 → Reg ι := Fin.elim0
  let e : ∀ i, ((∀ j, D j i) × X i) ≃ X i :=
    fun _ => (Equiv.ofUnique _ PUnit.{1}).prodCongr (Equiv.refl _) |>.trans (Equiv.punitProd _)
  refine ⟨D, X, e, fun C _ => ?_⟩
  change run (AdmissibleGate.perm e : (tuple D).safe C.mood ◇ X.safe C.mood ⇝ X.safe C.mood)
    (hallO C ((tuple D).safe C.mood) ⊠ hallO C (X.safe C.mood)) = _
  rw [← Hall.hallO_pair, run_perm_hallO]

theorem UniformDisplay.extra (h : UniformDisplay x u) (Y : Reg ι) :
    UniformDisplay (pair x (UniformPoint.origin Y)) u := by
  obtain ⟨D, B, he⟩ := h
  refine ⟨D, B.prod Y, ?_⟩
  have ho : UniformPoint.origin (B.prod Y) = pair (UniformPoint.origin B) (UniformPoint.origin Y) :=
    funext fun C => Hall.hallO_pair (C := C) _ _
  rw [ho]
  exact (UniformExchange.assoc ..).symm.trans (he.prod (.refl _))

theorem UniformPrefixes.finish (h : UniformPrefixes x u) : UniformDisplay x u := by
  have h' := (h (UniformDisplay.origin (Reg.const ι Unit))).move (.right x)
  rwa [List.append_nil] at h'

theorem UniformPrefixes.origin (X : Reg ι) : UniformPrefixes (UniformPoint.origin X) [] :=
  fun _ _ _ h => (h.extra X).move (.swap ..)

theorem UniformPrefixes.prod (h : UniformPrefixes x u) (k : UniformPrefixes y v) :
    UniformPrefixes (pair x y) (u ++ v) := by
  intro Z z w hz
  rw [List.append_assoc]
  exact (h (k hz)).move (UniformExchange.assoc ..).symm

theorem UniformPrefixes.permute (h : UniformPrefixes x u) (e : ∀ i, X i ≃ Y i) :
    UniformPrefixes (UniformPoint.permute x e) u :=
  fun _ _ _ k => (h k).move (UniformExchange.prod ⟨e, fun _ _ => rfl⟩ (.refl _))

private theorem uniform_cons (D : Fin u.length → Reg ι) (w : ℝ) :
    UniformExchange (pair (digit X w) (digits D u.get))
      (digits (Fin.cons X D) (w :: u).get) := by
  let F : Fin (u.length + 1) → Reg ι := Fin.cons X D
  refine ⟨fun i => Fin.consEquiv fun j => F j i, fun C _ => ?_⟩
  unfold digits
  rw [templates]
  rfl

/-- The inverse of the tuple permutation introduces one leading digit. -/
theorem UniformPrefixes.digit (w : ℝ) : UniformPrefixes (UniformPoint.digit X w) [w] := by
  intro Y y v hy
  obtain ⟨D, B, he⟩ := hy
  refine ⟨Fin.cons X D, B, ?_⟩
  exact (((uniform_cons (X := X) (u := v) D w).symm.prod
    (.refl (UniformPoint.origin B))).trans (.assoc ..)).trans ((UniformExchange.refl _).prod he)

end
end SectionConjecture.LogBound.PriceChange
