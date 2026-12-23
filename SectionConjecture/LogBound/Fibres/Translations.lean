import SectionConjecture.LogBound.Markings.Increase

/-!
# Arbitrary initial records in (12.4)

The origin for comparing a marked division to the small one can
depend on the complete fibre. The action is the same permutation
action as before, and the Kummer translations act on every record.
-/

open SAV

namespace SectionConjecture.LogBound.Marking

noncomputable section

variable {h n : ℕ}

namespace Frame

variable {A Γ : Type} [AddCommGroup A] [Group Γ] {ρ : Γ →* AddMonoid.End A}
  (D : Frame h n ρ) {Z : Type} [Group Z] (χ : Γ →* Z)

/-- Displacement of the conjugate division from the point of record z. -/
theorem relative (g : Γ) (z : Records h n) :
    ρ g⁻¹ D.r = D.atRecord z + ρ g⁻¹ (D.b.map (D.label χ g • z)) := by
  have he := congrArg (ρ g⁻¹) (D.eval_perm g z)
  change ρ g⁻¹ (D.atRecord (D.perm g z)) = (ρ g⁻¹ * ρ g) (D.atRecord z) at he
  rw [← map_mul, inv_mul_cancel, map_one, AddMonoid.End.one_apply] at he
  rw [label_smul, ← sub_eq_iff_eq_add, ← map_sub]
  exact he

/-- The action on the additional cyclotomic coordinate is unrestricted. -/
theorem translate (z : Records h n) (g : Γ) (hg : ρ g D.r = D.r + D.b.map z)
    (hb : ∀ w, ρ g (D.b.map w) = D.b.map w) :
    ∃ u : D.group χ, ∀ y : Records h n, u • y = y + z := by
  refine ⟨D.label χ g⁻¹, fun y => ?_⟩
  have he := D.relative χ g⁻¹ y
  rw [inv_inv, hg, hb, atRecord] at he
  apply D.b.inj
  rw [map_add]
  exact add_left_cancel (a := D.r - D.b.map y) (he.symm.trans (by abel))

end Frame

namespace Generic

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {A : AbVar F} {L : IntermediateField F K} [NeZero n]
  (D : Generic A L h n)

theorem relative (g : L.fixingSubgroup) (z : Records h n) :
    A.map g.val.symm.toAlgHom D.r = D.frame.atRecord z +
      A.map g.val.symm.toAlgHom (D.b.map (D.label g • z)) :=
  D.frame.relative _ g z

theorem translate (z : Records h n) (g : L.fixingSubgroup)
    (hg : A.map g.val.toAlgHom D.r = D.r + D.b.map z)
    (hb : ∀ w, A.map g.val.toAlgHom (D.b.map w) = D.b.map w) :
    ∃ u : D.H, ∀ y : Records h n, u • y = y + z :=
  D.frame.translate _ z g hg hb

end Generic

/-- Every Kummer displacement gives a translation of the full record set. -/
theorem Generic.all_records {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra F ℂ_[p]]
    {A : AbVar F} {L : IntermediateField F ℂ_[p]} {s l : ℕ} [NeZero n]
    (D : Generic A L h n) (hn : n = 2 ^ l)
    (ht : TranslationFloor A L (A.map L.val D.P) s) (z : Records h n) :
    ∃ u : D.H, ∀ y : Records h n, u • y = y + (2 ^ s : ℕ) • z := by
  subst n
  obtain ⟨σ, hσ, hf, he⟩ := (ht l).2 D.r (D.b.map z) D.division (D.b.annihilated z)
  refine D.translate _ ⟨σ, (L.mem_fixingSubgroup_iff _).mpr hσ⟩ ?_ ?_
  · rw [map_nsmul]
    exact he
  · exact fun w => hf l _ (D.b.annihilated w)

end
end SectionConjecture.LogBound.Marking
