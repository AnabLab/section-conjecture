import SectionConjecture.LogBound.PlaneAnchor.PeriodBlocks
import SectionConjecture.LogBound.PlaneAnchor.NeckChains
import SectionConjecture.LogBound.PlaneAnchor.DiscReadings

/-!
# Period blocks of the two neck paths and the regular exterior arcs

Use the equalities at the centre of the common face germ. Reversing a tree
crossing keeps exactly the clock used by the backwards single-piece chain.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open scoped unitInterval

variable {J : Type}

namespace Node.Reading

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {C C₀ : Chart S G} {p : S} {g : G} {u v c : ℂ}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ}
    (R : Reading C p g B u v c) (R₀ : Reading C₀ p 0 B u v c)
    (hf : ∀ j, R.finitePart j (p, g, 0) = R₀.finitePart j (p, 0, 0))
    (hs : ∀ j, R.slope j (p, g, 0) = R₀.slope j (p, 0, 0))

/-- The ordinary crossing on the sheet indexed by τ. -/
def crossingBlock :
    PeriodBlock J (p, g, (0 : ℂ)) (fun y => y.2.2) (p, (0 : G), (0 : ℂ)) :=
  PeriodBlock.single (fun j y τ t => (spin * τ + R.log y) *
    C.density (B j) (y, traverse u v (spin * τ + R.log y) t))
    R.finitePart R.slope R₀.finitePart R.crossing hf

/-- The slope of the forward crossing is the ordinary period of the waist. -/
def waistBlock :
    PeriodBlock J (p, g, (0 : ℂ)) (fun y => y.2.2) (p, (0 : G), (0 : ℂ)) :=
  PeriodBlock.single (fun j y _ t => spin * C.density (B j)
    (y, traverse u (v * (y.2.2 * (C.h y / (u * v)))) spin t))
    R.slope (fun _ => 0) R₀.slope R.waist hs

theorem crossing_total (j : J) (z : S × G × ℂ) :
    (R.crossingBlock R₀ hf).total j z = R₀.finitePart j z := by
  change (∑ _ : Fin 1, R₀.finitePart j z) = _
  rw [Fintype.sum_unique]

theorem waist_total (j : J) (z : S × G × ℂ) :
    (R.waistBlock R₀ hs).total j z = R₀.slope j z := by
  change (∑ _ : Fin 1, R₀.slope j z) = _
  rw [Fintype.sum_unique]

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence Betti

variable {F : Pencil S G} {y : S × G × ℂ} {τ : ℂ} {r : ℝ}
    {Y : SchFT ℂ} {X Y' P Q : Γ(Y.X, ⊤)} {A : J → Γ(Y.X, ⊤)}
    {k : C(F.fibre y, Y.pt (Sp.pt (RingHom.id ℂ)))}
    (D : R.Realization F y τ) (H : AffineEvaluation (Y := Y) F y B k X Y' P Q A)
    (W : C.Window F y r) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r)

/-- The two crossing tests needed by PeriodBlock.realizes_pack. -/
theorem crossing_matches :
    (R.crossingBlock R₀ hf).Matches y τ (D.through_piece H W hu hv).forward ∧
    (R.crossingBlock R₀ hf).reverse.Matches y τ (D.through_piece H W hu hv).backward :=
  ⟨⟨(D.through_piece H W hu hv).forward.chain, rfl⟩,
    ⟨(D.through_piece H W hu hv).backward.chain, rfl⟩⟩

include H W hu hv in
/-- The waist needs no further flattening. -/
theorem waist_realizes {T : Type} [TopologicalSpace T]
    (f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T)) :
    Clock.RealizesRow (Y := Y) X Y' P Q A f ((R.waistBlock R₀ hs).forms y τ)
      (fun w => pathEval (D.cylinder.rimLoop.map (f.comp k).continuous) w) :=
  (D.rim_piece H W hu hv).waist_row f

end Node.Reading

namespace Arc.Chain

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : X × ℂ × ℂ → ℂ} {p q : X} {A : J → X × ℂ × ℂ → ℂ} {w : X → ℂ}
    {γ : I → ℂ × ℂ} (H : Chain F A w p q γ)
    {v v' : Fin (H.n + 1) → X → ℂ × ℂ} (hv : H.Vertices p v)
    (he : ∀ i : Fin H.n, ∀ j, let D := H.pair (H.centre i)
      D.left.value (v i.castSucc) (v i.succ) j p =
        D.right.value (v' i.castSucc) (v' i.succ) j q)

/-- Use Chain.face at the centre for he. No logarithmic term occurs on a chord. -/
def periodBlock : PeriodBlock J p w q where
  size := H.n
  density j i := (H.pair (H.centre i)).left.integrand (v i.castSucc) (v i.succ) j
  finitePart j i := (H.pair (H.centre i)).left.value (v i.castSucc) (v i.succ) j
  slope _ _ := 0
  reference j i := (H.pair (H.centre i)).right.value (v' i.castSucc) (v' i.succ) j
  expansion j i := H.readings hv i j
  agree j i := he i j

theorem periodBlock_pos : 0 < (H.periodBlock hv he).size := by
  change 0 < H.n
  refine Nat.pos_of_ne_zero fun hn => H.distinct (Fin.ext ?_)
  rw [Fin.val_zero, Fin.val_last, hn]

end Arc.Chain

end SectionConjecture.LogBound.PlaneAnchor
