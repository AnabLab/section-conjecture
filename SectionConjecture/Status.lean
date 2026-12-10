module

public import SectionConjecture.Statements

/-!
# Proof status

Both targets are open. Each declaration below checks that the named target is
a proposition. Neither check constructs a proof or assumes the proposition.
Add a theorem of the exact target type when a proof is available.
-/

#check (SectionConjecture.BirationalSectionConjecture : Prop)
#check (SectionConjecture.EtaleSectionConjecture : Prop)

-- These report dependencies of the definitions, not proofs of the conjectures.
/-- info: 'SectionConjecture.BirationalSectionConjecture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SectionConjecture.BirationalSectionConjecture

/-- info: 'SectionConjecture.EtaleSectionConjecture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SectionConjecture.EtaleSectionConjecture
