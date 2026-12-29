import SectionConjecture.LogBound.PlaneAnchor.CutProduct
import SectionConjecture.LogBound.PlaneAnchor.TotalAffine

/-!
# Mapping a normalized exterior into a slice of the pencil

For trperiod, Lemma `lem:gen`, C2.12–16. The strict patches are the only
deleted points. A path on either normalized component avoiding those
patches therefore lifts to the compact exterior. Its endpoints follow
the specified labels, including their angular coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product.Slice

open AlgebraicGeometry PlaneEquation Set Topology
open OAI.NumberTheory.Transcendence

variable {S G E X O Y : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X]
    [TopologicalSpace O] [TopologicalSpace Y]
    {F : Pencil S G} {A : E → Chart S G} {U K V : Set (S × G × ℂ)} {r : ℝ}
    {u v : E → ℂ} {H : Cuts F A U K r u v} {s : ↥V}

section

variable {π : X → S × G × ℂ} {j : C(F.locus U, X)}
    {P : H.Product π j V O} {i : C(Y, X)} (D : P.Slice s i)

/-- It suffices to bound the images of the strict patches from above.
No choice of an inverse at the identified nodes is used. -/
theorem outside [CompactSpace O] [T2Space Y] {B : Type} [TopologicalSpace B]
    (k : C(B, Y)) (W : Set B) (Z : Set Y)
    (cut : ∀ e z, z ∈ (A e).strictPatch F s.val (u e) (v e) → D.affine z ∈ Z)
    (avoid : ∀ b ∈ W, k b ∉ Z) :
    ∃ c : C(↥W, O), ∀ b, D.old (c b) = k b.val := by
  have hit (b : W) : ∃ o, D.old o = k b.val := by
    change k b.val ∈ Set.range D.old
    rw [D.range]
    intro h
    obtain ⟨e, z, hz, eq⟩ := mem_iUnion.mp h
    exact avoid b.val b.property (eq ▸ cut e z hz)
  choose c hc using hit
  have cont : Continuous c := by
    apply (D.old.continuous.isClosedEmbedding D.old_inj).isEmbedding.continuous_iff.mpr
    exact (k.continuous.comp continuous_subtype_val).congr fun b => (hc b).symm
  exact ⟨⟨c, cont⟩, hc⟩

end

variable {d : ℕ} {f : S × G × ℂ → Terms d → ℂ}
    {D : Completion F U f} {i : C(Y, total U f)}
    {P : H.Product (fun t : total U f => t.val.1) D.j V O}
    (B : P.Slice s i) {k : Y → (PSpace (Fin 3)).pt ℂ}
    (image : ∀ y, (i y).val = (s.val, k y))

include image in
/-- The chart of the slice is the given central plane chart. -/
theorem affine_rep (z : F.fibre s.val) :
    PSpace.Rep (k (B.affine z)) (triple false z.val) := by
  have e := image (B.affine z)
  rw [B.inc] at e
  have he : _ = k (B.affine z) := congrArg Prod.snd e
  rw [← he]
  exact D.rep (Pencil.insert (H.sub (P.sub s.property)) z)

include image in
/-- Identify the rim on the normalization by its projective coordinates
even if the original affine chart has been changed on another fibre. -/
theorem label_eq {o : O} {e : E × Bool} {z : Circle}
    (rep : PSpace.Rep (k (B.old o)) (triple false (H.point e.1 e.2 (P.sub s.property) z).val.2)) :
    o = P.label e z := by
  apply B.old_inj
  apply B.embed
  rw [B.eq (P.label e z), P.rim, H.rim_eq D.j e (P.sub s.property)]
  have h := D.rep (H.point e.1 e.2 (P.sub s.property) z)
  apply Subtype.ext
  rw [image]
  refine Prod.ext ?_ (rep.unique h)
  change s.val = (D.j _).val.1
  rw [D.base]
  rcases e with ⟨i, _ | _⟩ <;> rfl

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product.Slice
