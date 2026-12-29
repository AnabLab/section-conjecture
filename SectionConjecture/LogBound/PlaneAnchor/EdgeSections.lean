import SectionConjecture.LogBound.PlaneAnchor.CentralFamily
import Mathlib.Logic.Equiv.Option

/-!
# Branch sections of the restricted normalization

For trperiod, Lemma `lem:gen`, C2.16 of #2721. The same list of sections
labels all the nodes in every complex fibre, with P as the extra edge.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J)

local notation "T" => SFT.base (Sp J.A)
local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)

/-- The two branches of each node lift to sections of the normalized
components. Evaluating the node sections gives a bijection over any
complex point of the base. -/
theorem Restriction.edge_sections :
    ∃ t : Option G → Bool → ((T ⟶ r.I.C) ⊕ (T ⟶ r.I.J)),
    ∃ e : Option G → (T ⟶ r.I.E),
      (∀ s : (Sp J.A).pt ℂ, Function.Bijective (fun i => (e i).an s (SFT.basePt s))) ∧
      ∀ i b, Sum.elim (fun a => a ≫ r.I.c) (fun a => a ≫ r.I.l) (t i b) =
        e i ≫ r.I.branch b := by
  let p : Option G ≃ G ⊕ PUnit.{1} := Equiv.optionEquivSumPUnit _
  let e : G ⊕ PUnit.{1} → (T ⟶ r.I.E) :=
    Sum.elim (Sum.elim (Sum.elim (fun i => r.eo i ≫ r.I.o)
      (fun i => r.ea i ≫ r.I.attach)) (fun _ => r.I.eQ)) (fun _ => r.I.eP)
  have lift (i : G ⊕ PUnit.{1}) (b : Bool) :
      ∃ z : (T ⟶ r.I.C) ⊕ (T ⟶ r.I.J),
        Sum.elim (fun a => a ≫ r.I.c) (fun a => a ≫ r.I.l) z = e i ≫ r.I.branch b := by
    rcases i with ((i | i) | i) | i
    · exact ⟨.inl (r.eo i ≫ r.I.r b), by simp only [e, Sum.elim_inl, Category.assoc, r.I.ho]⟩
    · cases b
      · exact ⟨.inr (r.ea i ≫ r.I.k), by
          simp only [e, Sum.elim_inl, Sum.elim_inr, Category.assoc, r.I.haJ]⟩
      · exact ⟨.inl (r.ea i ≫ r.I.b), by
          simp only [e, Sum.elim_inl, Sum.elim_inr, Category.assoc, r.I.haC]⟩
    · cases b
      · exact ⟨.inr r.I.jQ, r.I.hQJ.symm⟩
      · exact ⟨.inl r.I.Q, r.I.hQC.symm⟩
    · cases b
      · exact ⟨.inr r.I.jP, r.I.hPJ.symm⟩
      · exact ⟨.inl r.I.P, r.I.hPC.symm⟩
  choose t ht using lift
  refine ⟨fun i => t (p i), e ∘ p, ?_, fun i => ht (p i)⟩
  intro s
  have bij {ι X : Type} {g : (Σ _ : ι, (T).pt s) → X} (h : Function.Bijective g) :
      Function.Bijective (fun i => g ⟨i, SFT.basePt s⟩) := by
    refine ⟨fun _ _ h' => congrArg Sigma.fst (h.injective h'), fun x => ?_⟩
    obtain ⟨⟨i, y⟩, rfl⟩ := h.surjective x
    exact ⟨i, by rw [Subsingleton.elim y (SFT.basePt s)]⟩
  have hO := bij (r.links.2.2.2.2.2.2.1 s)
  have hA := bij (r.links.2.2.2.2.2.2.2.1 s)
  have point (U : Type) [Unique U] : Function.Bijective (fun _ : U => SFT.basePt s) :=
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨default, Subsingleton.elim _ _⟩⟩
  have eq : Function.Bijective (fun i => (e i).an s (SFT.basePt s)) := by
    convert (r.I.hE s).bijective.comp
      (((hO.sumMap hA).sumMap (point Unit)).sumMap (point PUnit.{1})) using 1
    funext i
    rcases i with ((i | i) | i) | i <;> simp [e]
  exact eq.comp p.bijective

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
