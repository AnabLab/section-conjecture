# Mathematical checks for the formalization

These notes explain individual steps of [Sections, covers and abelian logarithms](../manuscript/traced.tex). Each one gives the hypotheses used, the deduction and the limits of the conclusion. The file links point to Lean definitions or results relevant to that step. A link alone says nothing about whether a proof is complete.

Start with the question nearest your goal. For Theorem 5.1, read the local estimate before the global argument. For Theorem 19.1, start with the order of selection, then trace the marked points and the local identifications it needs.

## Questions and sources

### §2 · [Why large differents control torsion and bounded differents give finitely many jets](Proof-IntegralNorms.md)

[intnorms](../manuscript/intnorms.tex)

[`LargeDifferent`](../SectionConjecture/PartI/LargeDifferent.lean) · [`FirstJets`](../SectionConjecture/PartI/FirstJets.lean) · [`UniformTrace`](../SectionConjecture/PartI/UniformTrace.lean)

### §§3–4 · [How the local error and the lower rank depend on the two levels](Proof-LocalTower.md)

[metrodisks](../manuscript/metrodisks.tex) · [splitlocal](../manuscript/splitlocal.tex) · [layer](../manuscript/layer.tex)

[`MetroRed`](../SectionConjecture/PartI/MetroRed.lean) · [`SplitNorm`](../SectionConjecture/PartI/SplitNorm.lean) · [`SplitRank`](../SectionConjecture/PartI/SplitRank.lean)

### §5 · [How one regular pairing gives growth at every sufficiently large new level](Proof-GlobalTower.md)

[splitglobal](../manuscript/splitglobal.tex)

[`Approximation`](../SectionConjecture/PartI/Approximation.lean) · [`RegularPairingApprox`](../SectionConjecture/PartI/RegularPairingApprox.lean) · [`MetroTowerProof`](../SectionConjecture/PartI/MetroTowerProof.lean)

### §§6–9 · [Where (L) enters and how the local points give one global conjugator](Proof-LogToPoint.md)

[exactintro](../manuscript/exactintro.tex) · [cuttest](../manuscript/cuttest.tex) · [layerfinite](../manuscript/layerfinite.tex) · [cutjoint](../manuscript/cutjoint.tex) · [genapp](../manuscript/genapp.tex)

[`Omit`](../SectionConjecture/PartI/Omit.lean) · [`OmissionLevel`](../SectionConjecture/PartI/OmissionLevel.lean) · [`Main`](../SectionConjecture/PartI/Main.lean) · [`Statement`](../SectionConjecture/Statement.lean)

### §§10–12 · [How to keep one projection, one closed point and one jet dimension](Proof-DivisionPoints.md)

[trperiod](../manuscript/trperiod.tex) · [fxgrid](../manuscript/fxgrid.tex)

[`Kummer`](../SectionConjecture/LogBound/Kummer.lean) · [`Packets`](../SectionConjecture/LogBound/Packets.lean) · [`Codimension`](../SectionConjecture/LogBound/RationalJets/Codimension.lean)

### §§14, 19–21 and Appendix C · [Why the split neighbourhood and the full-fibre matching work at all levels](Proof-MarkedFibres.md)

[trperiod](../manuscript/trperiod.tex) · [trmark](../manuscript/trmark.tex) · [trlist](../manuscript/trlist.tex) · [trradius](../manuscript/trradius.tex) · [relativepaths](../manuscript/relativepaths.tex) · [basischange](../manuscript/basischange.tex) · [trwindow](../manuscript/trwindow.tex)

[`Actual`](../SectionConjecture/LogBound/MarkedAgreement/Actual.lean) · [`Route`](../SectionConjecture/LogBound/MovingGates/Route.lean) · [`Receiver`](../SectionConjecture/LogBound/PadicMatch/Receiver.lean)

### §23.8 and Appendix A · [Which data are fixed before the common arithmetic and geometric selection](Proof-Selection.md)

[fxgrid](../manuscript/fxgrid.tex) · [trchoice](../manuscript/trchoice.tex) · [choiceorbit](../manuscript/choiceorbit.tex) · [trsync](../manuscript/trsync.tex) · [trcal](../manuscript/trcal.tex) · [resgrid](../manuscript/resgrid.tex)

[`Inputs`](../SectionConjecture/LogBound/TorusSelection/Inputs.lean) · [`Existence`](../SectionConjecture/LogBound/JointInputs/Existence.lean) · [`Replica`](../SectionConjecture/LogBound/JointInputs/Replica.lean)

## Scope and conventions

The line references use the frozen TeX sources. File names such as “trperiod 476–499” refer to the corresponding lines of [trperiod.tex](../manuscript/trperiod.tex). Consult the [errata](../manuscript/ERRATA.md) and [addendum](../manuscript/Addendum-Sections-covers-and-abelian-logarithms.tex) alongside the draft. In particular, the selection note distinguishes the estimate in Appendix A from the formulation in the addendum.

The reports take the cited results of [OpenAI/math at the pinned revision](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints) as inputs and check how they are applied. The abbreviations [A], [M] and [S] refer to the preprints on adelic comparison, monodromy and periods, and the $p$-adic Schanuel conjecture. Standard results used in the manuscript retain their usual hypotheses. The notes do not settle any open Lean goal or certify the whole proof.

For the dependency lists see [Part I](PartI.md), [the logarithm bound](LogBound.md), [the addendum index](Addendum.md) and [the reviews of the inputs](InputReviews.md).
