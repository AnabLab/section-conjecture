# Mathematical checks for the formalization

These notes explain individual steps of [Sections, covers and abelian logarithms](../manuscript/traced.tex). Each one gives the hypotheses used, the deduction and the limits of the conclusion. The file links point to Lean definitions or results relevant to that step. A link alone says nothing about whether a proof is complete.

Start with the [audit conclusion and corrections](Proof-Conclusions.md) for the route to Theorem 1.1 and its assumptions. The [assembly check](Proof-Assembly.md) identifies the interfaces between the two halves of the argument. For a single proof obligation, find the relevant section below. For Theorem 5.1, read the local estimate before the global argument. For Theorem 19.1, start with the order of selection, then trace the marked points and the local identifications it needs.

## Questions and sources

The [dependency map](Proof-DependencyMap.md) lists the numbered results in the manuscript and addendum in order. It also links each correction to the deduction that uses it.

### §2 · [Why large differents control torsion and bounded differents give finitely many jets](Proof-IntegralNorms.md)

[intnorms](../manuscript/intnorms.tex)

[`LargeDifferent`](../SectionConjecture/PartI/LargeDifferent.lean) · [`FirstJets`](../SectionConjecture/PartI/FirstJets.lean) · [`UniformTrace`](../SectionConjecture/PartI/UniformTrace.lean)

### §§2 and 4 · [How uniform is the trace divisibility bound?](Proof-TraceDivisibility.md)

The group trace is divisible before completion, with constants independent of dimension and residue degree given a bound on the ramification of the good field. Examples test the sharp slope, growing wild fields, unramified points outside the packet and stabilization modulo $p^m$.

### §§2–4 · [When does one finite extension suffice in the local tower?](Proof-RegularTower.md)

[First jets](../manuscript/intnorms.tex#L235-L310) · [Disk count](../manuscript/metrodisks.tex#L77-L217) · [Fixed cyclic covers](../manuscript/splitlocal.tex#L87-L201)

### §§3–4 · [How the local error and the lower rank depend on the two levels](Proof-LocalTower.md)

[metrodisks](../manuscript/metrodisks.tex) · [splitlocal](../manuscript/splitlocal.tex) · [layer](../manuscript/layer.tex)

[`MetroRed`](../SectionConjecture/PartI/MetroRed.lean) · [`SplitNorm`](../SectionConjecture/PartI/SplitNorm.lean) · [`SplitRank`](../SectionConjecture/PartI/SplitRank.lean)

### §4 · [Which field gives good reduction for the cyclic factors?](Proof-ValuationDescent.md)

[One field before the tower](Proof-ValuationDescent.md#1-one-choice-before-the-tower) · [Descent to a prescribed field](Proof-ValuationDescent.md#2-if-the-finite-field-of-definition-is-specified-first) · [Both norm identities](Proof-ValuationDescent.md#3-both-identities-for-a-sum-of-automorphisms)

### §§4–5 · [Which field gives the Kummer norm at a completion?](Proof-QuotientNorm.md)

[splitlocal](../manuscript/splitlocal.tex) · [splitglobal](../manuscript/splitglobal.tex)

[KummerGraphGeom](../SectionConjecture/PartI/KummerGraphGeom.lean) · [KummerPairs](../SectionConjecture/PartI/KummerPairs.lean) · [LocalCoverQuotient](../SectionConjecture/PartI/LocalCoverQuotient.lean)

### §5 · [How many classes at a finite level come from integral classes on the tower?](Proof-CohomologySpecialization.md)

[splitglobal](../manuscript/splitglobal.tex)

[Approximation](../SectionConjecture/PartI/Approximation.lean) · [CohomologySpecialization](../SectionConjecture/PartI/CohomologySpecialization.lean) · [UniformIwasawa](../SectionConjecture/Standard/UniformIwasawa.lean) · [UniformQuotientRank](../SectionConjecture/PartI/UniformQuotientRank.lean)

### §5 · [Which cohomology, ring and duality inputs suffice at one level?](Proof-GrowthInputs.md)

[The fixed ramification set](../manuscript/splitglobal.tex#L83-L130) · [Integral classes and matrix ranks](../manuscript/splitglobal.tex#L185-L306) · [The unrestricted global class](../manuscript/splitglobal.tex#L483-L497)

### §5 · [How much global cohomology survives at one place?](Proof-FiniteLocalization.md)

[Counting with finite coefficients](Proof-FiniteLocalization.md#2-the-image-at-one-completion-with-finite-coefficients) · [Uniform lifting loss](Proof-FiniteLocalization.md#3-the-loss-in-lifting-classes-is-bounded-for-this-cover) · [Rational duality](Proof-FiniteLocalization.md#4-check-of-the-integral-to-rational-identification-in-the-manuscript)

### §5 · [Can torsion in the regular pairing be bounded independently of the quotient?](Proof-IntegralPairing.md)

[The growing local obstruction](Proof-IntegralPairing.md#1-the-obstruction-on-the-regular-quotients) · [Examples](Proof-IntegralPairing.md#2-checks-at-small-primes) · [Coefficient choices](Proof-IntegralPairing.md#3-where-each-coefficient-system-is-used)

### §5 · [How one regular pairing gives growth at every sufficiently large new level](Proof-GlobalTower.md)

[Which curve realizes a local open subgroup?](Proof-LocalCover.md) gives the comparison over extensions that may be transcendental and identifies the exact geometric pro-$p$ kernel.

[splitglobal](../manuscript/splitglobal.tex)

[`Approximation`](../SectionConjecture/PartI/Approximation.lean) · [`RegularPairingApprox`](../SectionConjecture/PartI/RegularPairingApprox.lean) · [`MetroTowerProof`](../SectionConjecture/PartI/MetroTowerProof.lean)

### §§6–9 · [How much local information suffices for the final step on every pointed cover?](Proof-SinglePrime.md)

[Finite ambiguity](Proof-SinglePrime.md#1-the-finite-ambiguity) · [One global point](Proof-SinglePrime.md#2-recover-the-global-point) · [Counterexamples to weaker tests](Proof-SinglePrime.md#3-why-different-local-tests-cannot-be-substituted)

### §§5–8 · [How much growth is needed for the finite-level criterion?](Proof-SeveralLevels.md)

[Generation using several levels](Proof-SeveralLevels.md#2-generation-on-a-common-component) · [Stable character list](Proof-SeveralLevels.md#4-which-character-list-has-to-be-stable) · [Why graph descent matters](Proof-SeveralLevels.md#5-why-one-still-descends-at-an-isomorphism-graph)

### §§6–9 · [Where (L) enters and how the local points give one global conjugator](Proof-LogToPoint.md)

[The local section theorem and descent of marks](Proof-LocalMarks.md) checks the full local splittings, the abelian comparison and the extra descent at places over 2.

[exactintro](../manuscript/exactintro.tex) · [cuttest](../manuscript/cuttest.tex) · [layerfinite](../manuscript/layerfinite.tex) · [cutjoint](../manuscript/cutjoint.tex) · [genapp](../manuscript/genapp.tex)

[`Omit`](../SectionConjecture/PartI/Omit.lean) · [`OmissionLevel`](../SectionConjecture/PartI/OmissionLevel.lean) · [`Main`](../SectionConjecture/PartI/Main.lean) · [`Statement`](../SectionConjecture/Statement.lean)

[The domain of descent and avoidance](Proof-DescentDomain.md) checks the image on constants and the common density-zero deletion. [A second proof for the full section](Proof-PointedCovers.md) uses the abelian conclusion on each pointed cover and compares at just one fixed odd place.

### §7 · [Which fibre bounds enter the Zilber–Pink input and which enter the finite pushdown?](Proof-PrefixFibres.md)

[layerfinite](../manuscript/layerfinite.tex) · [Phase 2](Phase2.md)

[ZPOpen](../SectionConjecture/PartI/ZPOpen.lean) · [FiberDimension](../SectionConjecture/Standard/FiberDimension.lean) · [PrefixSequence](../SectionConjecture/Phase2/PrefixSequence.lean) · [PrefixSequenceLow](../SectionConjecture/Phase2/PrefixSequenceLow.lean)

### §7 · [Why are the character tests chosen separately on each locus?](Proof-CharacterExamples.md)

Three examples explain the use of the normalization, the finite-index loss in monodromy and the dependence on the locus. Two nonisomorphic conjugate curves of genus four share primitive differentials through a common quotient at every level. The tests in Proposition 7.2 remove them.

### §9 · [How little information about a point on each cover suffices?](Proof-CofinalPoints.md)

[Finiteness from the non-density input](Proof-CofinalPoints.md#2-the-rational-points-form-a-finite-set) · [Choice of one point and one conjugator](Proof-CofinalPoints.md#3-choose-the-point-and-the-conjugator) · [Quotient groups](Proof-CofinalPoints.md#4-why-iteration-depends-on-the-quotient)

### §§10–24 · [Which tensor results can be used at the stated parameters?](Proof-CitationScope.md)

[Citation inventory](systems-inputs.md) · [Scope of the inputs](../manuscript/exactintro.tex#L102-L122)

### §§6–14 · [Where does the degree of the varying field enter the Kummer arguments?](Proof-KummerFields.md)

[Division over the joint locus](../manuscript/layerfinite.tex#L39-L65) · [Homotheties on the product](../manuscript/cutjoint.tex#L52-L86) · [The graph and the field of constants](../manuscript/trperiod.tex#L221-L280)

### §§10–12 · [How to keep one projection, one closed point and one jet dimension](Proof-DivisionPoints.md)

[trperiod](../manuscript/trperiod.tex) · [fxgrid](../manuscript/fxgrid.tex)

[`Kummer`](../SectionConjecture/LogBound/Kummer.lean) · [`Packets`](../SectionConjecture/LogBound/Packets.lean) · [`Codimension`](../SectionConjecture/LogBound/RationalJets/Codimension.lean)

### §§10–13 · [How to ensure a nonzero local direction and one admissible closed point](Proof-GenuineDivision.md)

[Point choice](../manuscript/trperiod.tex) · [Division points](Proof-DivisionPoints.md)

### §§12–14 and 17 · [Which ranks can be fixed across the lifts?](Proof-LiftRanks.md)

[Jet comparisons](Proof-LiftRanks.md#4-two-independent-comparisons-of-jets) · [Uniform omitted index](Proof-LiftRanks.md#5-the-omitted-hodge-index)

### §§13–14 · [Why the entire arc jet, the geometric spread and the matched coefficient flags work together](Proof-ArcFlags.md)

[Which field pays for arc division?](Proof-ArcField.md) checks integrality when the selected prime splits in a later field, including the arbitrary bound on the polynomial list.

[trperiod](../manuscript/trperiod.tex) · [relativepaths](../manuscript/relativepaths.tex) · [trmark](../manuscript/trmark.tex) · [fxgrid](../manuscript/fxgrid.tex)

[`Pair`](../SectionConjecture/LogBound/JointPlan/Centres/Pair.lean) · [`Extension`](../SectionConjecture/LogBound/JointPlan/Centres/Extension.lean) · [`Hodge`](../SectionConjecture/LogBound/JointPlan/Centres/Hodge.lean)

### §§16–17 and §19 · [Why the ten rank tests have a common kernel contribution and when inverse bounds are needed](Proof-RankTable.md)

[Shared slots and scales](Proof-RankTable.md#what-must-be-shared-across-the-slots-of-a-sample) · [Bounded inverses at zero output](Proof-RankTable.md#how-to-impose-zero-output-with-bounded-inverses) · [Integral lifts and finite changes of coordinates](Proof-RankTable.md#can-one-use-the-same-integral-columns-at-every-lift) · [Passing to the grids](Proof-RankTable.md#how-do-the-bounds-pass-to-the-grids) · [The scalar sublist on the arc](Proof-RankTable.md#does-the-arc-calculation-restrict-to-the-scalar-sublist)

[Quotient tests from bounded retractions](Proof-RankTable.md#obtaining-a-quotient-test-from-one-bounded-retraction) · [Regularity of the lift population](Proof-RankTable.md#what-the-band-bounds-prove-for-the-lift-population)

[poread](../manuscript/poread.tex) · [trrank](../manuscript/trrank.tex) · [fxeliminate](../manuscript/fxeliminate.tex) · [trmark](../manuscript/trmark.tex)

[`Table`](../SectionConjecture/LogBound/RankTests/Table.lean) · [`Simultaneous`](../SectionConjecture/LogBound/JointPlan/Centres/Simultaneous.lean) · [`Markers`](../SectionConjecture/LogBound/JointPlan/Markers.lean) · [`Tables`](../SectionConjecture/LogBound/JointPlan/Tables.lean)

### §§14 and 17 · [Which frame bounds hold uniformly on the grids of the selected lifts?](Proof-GridProfiles.md)

[The inverse ramp](Proof-GridProfiles.md#1-the-cost-of-the-constant-jet) · [Uniform output sections](Proof-GridProfiles.md#2-one-bound-for-the-four-active-retractions) · [Choosing profiles and identifying distances](Proof-GridProfiles.md#4-where-the-measurements-enter)

### §§15–17 · [How the five comparisons, the common law and the translated tests force the numerical contradiction](Proof-Metric.md)

[pometric](../manuscript/pometric.tex) · [poread](../manuscript/poread.tex) · [trrank](../manuscript/trrank.tex) · [trlist](../manuscript/trlist.tex)

[`Comparison`](../SectionConjecture/LogBound/Comparison.lean) · [`RankTable`](../SectionConjecture/LogBound/RankTable.lean) · [`Numerical`](../SectionConjecture/LogBound/Numerical.lean) · [`Obstruction`](../SectionConjecture/LogBound/Obstruction.lean)

### §§14–21 · [Which digit operations preserve a marked reading?](Proof-MarkedDigits.md)

[A cleared isogeny and the measured moving lattice](Proof-ColdQuotient.md) · [trmark](../manuscript/trmark.tex) · [basischange](../manuscript/basischange.tex) · [trcal](../manuscript/trcal.tex)

### §§14, 17, 21 and 23.8 · [How the two profiles measure the supplied grid](Proof-ProbeGrids.md)

[trperiod](../manuscript/trperiod.tex) · [pometric](../manuscript/pometric.tex) · [trsync](../manuscript/trsync.tex)

[`Frame.Samples`](../SectionConjecture/LogBound/JointPlan/Centres.lean) · [`Probes`](../SectionConjecture/LogBound/MeasuredFlags/Probes.lean)

### §§14 and 17 · [Why the same measurements work at every positive integral rate](Proof-ProbeRate.md)

[`Tables`](../SectionConjecture/LogBound/JointPlan/Tables.lean) · [`Layer`](../SectionConjecture/LogBound/GridInputs/Assembly.lean) · [`PreservesZero`](../SectionConjecture/LogBound/Active/Vanishing.lean)

### §§18, 23 and Addendum §§2–3 · [How can the larger exponent and longer integers be used?](Proof-ScaleCoding.md)

[Exponent gaps](Proof-ScaleCoding.md#1-uniform-inequalities-before-choosing-exponents) · [Root indices](Proof-ScaleCoding.md#2-why-the-reindexed-volume-comparison-is-exact) · [Integer inputs](Proof-ScaleCoding.md#3-integer-inputs-of-arbitrary-bit-length)

### §§18, 21 and Appendix B · [How the scalar switches, shared roots and joint actions give the four receiver comparisons](Proof-ScalarJunction.md)

[pocode](../manuscript/pocode.tex) · [fxgrid](../manuscript/fxgrid.tex) · [pojunction](../manuscript/pojunction.tex) · [pogate](../manuscript/pogate.tex) · [trlist](../manuscript/trlist.tex)

[`Switch`](../SectionConjecture/LogBound/Coding/Switch.lean) · [`Denominator`](../SectionConjecture/LogBound/Coding/Denominator.lean) · [`Terminal`](../SectionConjecture/LogBound/ArcGates/Terminal.lean) · [`ActualGate`](../SectionConjecture/LogBound/EndpointFlags/ActualGate.lean)

### §§18, 21 and Appendix B · [Which endpoint representatives give the small scalar energy?](Proof-ScalarEnergy.md)

Checks the Taylor transport at the two junctions. The actual lifted data on the holes enter the energy test, while changes of representative at a junction are charged in distance. Includes the distinction between a label and an evaluation point.

### §§14, 19–21 and Appendix C · [Why the split neighbourhood and the full-fibre matching work at all levels](Proof-MarkedFibres.md)

[Continuation across the normalized cusp and uniform price bounds](Proof-RootCharts.md) checks the missing step through the origin, the Taylor costs, the time slope at the selected prime and the use of the cyclic-difference estimate on the two scalar lists.

[trperiod](../manuscript/trperiod.tex) · [trmark](../manuscript/trmark.tex) · [trlist](../manuscript/trlist.tex) · [trradius](../manuscript/trradius.tex) · [relativepaths](../manuscript/relativepaths.tex) · [basischange](../manuscript/basischange.tex) · [trwindow](../manuscript/trwindow.tex)

[`Actual`](../SectionConjecture/LogBound/MarkedAgreement/Actual.lean) · [`Route`](../SectionConjecture/LogBound/MovingGates/Route.lean) · [`Receiver`](../SectionConjecture/LogBound/PadicMatch/Receiver.lean)

### §§19–21 and Appendix A · [How can first moments suffice to recover the moving seed?](Proof-SeedSquare.md)

Checks both signs of the tail estimate, the loss from conditioning on the inner circle and the common diagonal bound used before the maximum over the markings.

### §§19–21 and Appendix A · [How to prepare one disk and one set of windows for all lifts and markings](Proof-ComplexWindow.md)

[trwindow](../manuscript/trwindow.tex) · [arrayrot](../manuscript/arrayrot.tex) · [trcal](../manuscript/trcal.tex) · [fxstart](../manuscript/fxstart.tex)

[`Charts`](../SectionConjecture/LogBound/BoundaryCosts/Charts.lean) · [`Recovery`](../SectionConjecture/LogBound/PhaseTests/Recovery.lean) · [`Replica`](../SectionConjecture/LogBound/PhaseTests/Replica.lean)

### §§19–21 and Appendix A · [How to retain the price of the actual Hodge field](Proof-FieldPrices.md)

[Energy comparisons](../manuscript/trcal.tex#L236-L275) · [Retained tests](../SectionConjecture/LogBound/RetainedTests/Centres.lean) · [Scalar balance](../SectionConjecture/LogBound/CalibratedSides/Selection.lean)

### §22 · [How one product of wires supplies the two actual operands](Proof-TemplateProducts.md)

[trmean](../manuscript/trmean.tex) · [W1–W4](../manuscript/Addendum-Sections-covers-and-abelian-logarithms.tex#L1194-L1223)

[Receiver](../SectionConjecture/LogBound/MarkedWindows/TemplateCosts.lean) · [Complex place](../SectionConjecture/LogBound/PassiveWindows/TemplateCosts.lean) · [Placement mean](../SectionConjecture/LogBound/PlacementMean/Expansion.lean)

### §22 · [Why the negative term admits a comparison on a fixed abelian variety](Proof-InternalTrace.md)

[trmean](../manuscript/trmean.tex) · [flagpivot](../manuscript/flagpivot.tex) · [fulltracebody](../manuscript/fulltracebody.tex) · [trmark](../manuscript/trmark.tex)

[`Row`](../SectionConjecture/LogBound/FullRows/Row.lean) · [`Family`](../SectionConjecture/LogBound/ScoredTrace/Family.lean) · [`Estimate`](../SectionConjecture/LogBound/Trace/Estimate.lean) · [`Fixed`](../SectionConjecture/LogBound/TraceRows/Fixed.lean)

### §22 · [Can we estimate each sheet separately or change the power of the division degree?](Proof-TraceExamples.md)

Explicit functions on elliptic curves show why Theorem 22.3 takes the positive part after the full mean and why the factor $m^{-2}$ is sharp even in high dimension. Further tests cover the product law, the sign and dependence on the division point.

### §23 · [Which estimates survive conditioning, deeper evaluation and multiplication by the window count](Proof-RowEstimates.md)

[trchoice](../manuscript/trchoice.tex) · [fxgrid](../manuscript/fxgrid.tex) · [trperiod](../manuscript/trperiod.tex) · [trsync](../manuscript/trsync.tex) · [resgrid](../manuscript/resgrid.tex)

[`Rates`](../SectionConjecture/LogBound/PriceBounds/Rates.lean) · [`Pointwise`](../SectionConjecture/LogBound/PriceBounds/Pointwise.lean) · [`Arc`](../SectionConjecture/LogBound/RowMean/Arc.lean) · [`ReadingGates`](../SectionConjecture/LogBound/FullRows/ReadingGates.lean)

### §23 · [Which bounds hold on every successful draw?](Proof-UniversalPrices.md)

Derives the logarithmic loss, proves local estimates after setting time and error coordinates, and distinguishes pointwise evaluations from the almost-everywhere identities used in the trace integral.

### §§22–23 · [Which stationary choices and density factors belong to the same sample?](Proof-CommonSample.md)

[Sampling](../manuscript/trsync.tex) · [Full-fibre trace](Proof-InternalTrace.md)

### §§22–23 · [What extra information gives the determinant, score and placewise bounds?](Proof-PricePremises.md)

[Addendum](../manuscript/Addendum-Sections-covers-and-abelian-logarithms.tex) · [Estimates](../manuscript/trchoice.tex)

### §23.7 · [Why does one unit tuple suffice for every hub position?](Proof-UnitGrid.md)

The calculation bounds the fraction of failed grid points for the finite family. It covers the limit of the hub suprema, the order of the two limits, and the distinction between nonzero minors and the scored pivots in the application.

### §23.8 and Appendix A · [Which data are fixed before the common arithmetic and geometric selection](Proof-Selection.md)

[fxgrid](../manuscript/fxgrid.tex) · [trchoice](../manuscript/trchoice.tex) · [choiceorbit](../manuscript/choiceorbit.tex) · [trsync](../manuscript/trsync.tex) · [trcal](../manuscript/trcal.tex) · [resgrid](../manuscript/resgrid.tex)

[`Inputs`](../SectionConjecture/LogBound/TorusSelection/Inputs.lean) · [`Existence`](../SectionConjecture/LogBound/JointInputs/Existence.lean) · [`Replica`](../SectionConjecture/LogBound/JointInputs/Replica.lean)

### §23.8 and Appendix A · [What has to be proved on one successful schedule?](Proof-Schedule.md)

[`measured_lists`](../SectionConjecture/LogBound/TorusSelection/MeasuredLists.lean) · [`OnGridLeaf`](../SectionConjecture/LogBound/CatalogueLevels/MeasuredLeaf.lean) · [`Measures`](../SectionConjecture/LogBound/RecoveredTables/Registered.lean)

### §23.8 · [How to choose full embeddings and phases on one subsequence](Proof-OrbitLaw.md)

[Orbit lemma](../manuscript/choiceorbit.tex) · [Conditional samples](../SectionConjecture/LogBound/RowLaws/Parameters.lean) · [Thermal prices](../SectionConjecture/LogBound/ThermalSamples/Grid.lean)

### §§19–23 · [Why one family gives all five comparisons](Proof-ComparisonChain.md)

[Theorem 19.1](../manuscript/trlist.tex#L13-L38) · [The two signs](../manuscript/flagpivot.tex) · [Error allocation](../manuscript/trchoice.tex#L425-L452)

### §§1 and 24 · [How the comparisons give (L) and how (L) enters the full point map](Proof-Assembly.md)

[exactintro](../manuscript/exactintro.tex) · [trlist](../manuscript/trlist.tex) · [trchoice](../manuscript/trchoice.tex) · [trsync](../manuscript/trsync.tex) · [trend](../manuscript/trend.tex)

[`Statement`](../SectionConjecture/LogBound/Statement.lean) · [`Main`](../SectionConjecture/LogBound/Main.lean) · [`Existence`](../SectionConjecture/LogBound/JointInputs/Existence.lean) · [`Main`](../SectionConjecture/PartI/Main.lean) · [`Pi1`](../SectionConjecture/Curves/Pi1.lean) · [`Statement`](../SectionConjecture/Statement.lean)

### Formalization notes on §§19, 21, 23 and Appendix A · [How can the window comparison use the original disk scale?](Proof-NativePanel.md)

[Auxiliary estimate](Proof-NativePanel.md#2-change-units-only-in-the-auxiliary-estimate) · [Uniform accuracy](Proof-NativePanel.md#3-a-uniform-choice-for-the-whole-book)

### Formalization notes on §§14, 16, 20–23 · [How to match reading units, paired labels and exact scores](Proof-ReceiverUnits.md)

[trmark](../manuscript/trmark.tex) · [trperiod](../manuscript/trperiod.tex) · [trwindow](../manuscript/trwindow.tex) · [trchoice](../manuscript/trchoice.tex) · [fxstart](../manuscript/fxstart.tex)

[`Signal`](../SectionConjecture/LogBound/RaySizes/Signal.lean) · [`Pair`](../SectionConjecture/LogBound/JointPlan/Centres/Pair.lean) · [`Frame`](../SectionConjecture/LogBound/JointPlan/Centres/Frame.lean) · [`Leaf`](../SectionConjecture/LogBound/FullRows/Leaf.lean) · [`HubRoot`](../SectionConjecture/LogBound/FullRows/HubRoot.lean) · [`Scores`](../SectionConjecture/LogBound/PriceRows/Scores.lean) · [`Replica`](../SectionConjecture/LogBound/JointInputs/Replica.lean)

### Formalization notes on §§20–23 · [Which geometric choices, marking lists and exact prices may vary with the scale](Proof-PrescribedRows.md)

[§6](Proof-PrescribedRows.md#6-can-one-recovery-estimate-serve-every-selection) fixes the recovery constants before selecting the levels. [§7](Proof-PrescribedRows.md#7-how-to-recover-an-address-from-the-issued-table) derives a finite range for exact weights on successful samples and identifies the table entries needed for both directions. [§8](Proof-PrescribedRows.md#8-which-repetitions-have-to-agree-across-requests) distinguishes the common law from the receiver permutation. [§9](Proof-PrescribedRows.md#9-keeping-the-prescribed-entry-through-selection) traces a prescribed key to the observed signed block. [§10](Proof-PrescribedRows.md#10-which-parts-of-the-list-construction-can-be-proved-separately) checks the address and cutoff conditions in the proposed reduction. [§11](Proof-PrescribedRows.md#11-what-does-the-jet-at-the-selected-place-fail-to-control) shows why uniform complex estimates require more than the jet and verifies the finite alphabet argument. [§12](Proof-PrescribedRows.md#12-what-must-survive-a-change-of-catalogue-address) shows which block identities transport the measured comparisons. [§13](Proof-PrescribedRows.md#13-does-one-score-grid-work-for-all-retained-exponents) derives a simultaneous mesh from integer powers of the arithmetic scale. [§14](Proof-PrescribedRows.md#14-can-the-scalar-seeds-be-fixed-before-the-accuracy) bounds the simultaneous Tate seed factors on each leaf and explains which counts depend on the accuracy.

[trmark](../manuscript/trmark.tex) · [trwindow](../manuscript/trwindow.tex) · [trchoice](../manuscript/trchoice.tex) · [trsync](../manuscript/trsync.tex) · [fxstart](../manuscript/fxstart.tex)

[`Basic`](../SectionConjecture/LogBound/MarkedCharts/Basic.lean) · [`Route`](../SectionConjecture/LogBound/MovingGates/Route.lean) · [`Uniform`](../SectionConjecture/LogBound/FullRows/Uniform.lean) · [`Interface`](../SectionConjecture/LogBound/FullRows/Interface.lean) · [`Price`](../SectionConjecture/LogBound/Output/Price.lean) · [`Trials`](../SectionConjecture/LogBound/MarkedCatalogue/Trials.lean) · [`Programs`](../SectionConjecture/LogBound/OperandTests/Programs.lean)

### Formalization notes on §§12 and 20–23 · [Which embedding is fixed when the path vertices are chosen](Proof-GroundFields.md)

[One presentation for all the complex embeddings](Proof-RelativeFlags.md) checks generation before restriction, the conjugate diagrams, the common kernel cost and the selection of one output.

[trperiod](../manuscript/trperiod.tex) · [trmark](../manuscript/trmark.tex) · [trmean](../manuscript/trmean.tex) · [trsync](../manuscript/trsync.tex)

[Constants](../SectionConjecture/LogBound/MarkedCentres/Constants.lean) · [Receivers](../SectionConjecture/LogBound/MarkedCentres/Receivers.lean) · [Embedding](../SectionConjecture/LogBound/PeriodBoxes/Embedding.lean) · [Schedule](../SectionConjecture/LogBound/JointInputs/Schedule.lean)

### §§12, 20, 22–23 · [How can every complex realization use one advance price list?](Proof-BranchPrograms.md)

This continues the field check with the common register format, the scope of the trace estimate and [the permutation of the negative receiver entries](Proof-BranchPrograms.md#pointwise-order-in-the-h-reading).

### Formalization notes on §§14–17 · [Which polynomial coefficients enter the path substitution?](Proof-PolynomialCoordinates.md)

[Integral conversion](Proof-PolynomialCoordinates.md#3-integral-conversion-and-where-to-put-it) · [Rank charts](Proof-PolynomialCoordinates.md#4-three-uses-in-the-rank-charts) · [Varying probe](Proof-PolynomialCoordinates.md#5-the-varying-probe-still-reads-the-actual-polynomial)

### Formalization notes on §§12–18 and 20 · [How early can the column counts and the band width be fixed?](Proof-Bands.md)

[trperiod](../manuscript/trperiod.tex) · [trrank](../manuscript/trrank.tex) · [pocode](../manuscript/pocode.tex) · [fxgrid](../manuscript/fxgrid.tex)

[Realizations](../SectionConjecture/LogBound/TorusSelection/Inputs.lean) · [Labels](../SectionConjecture/LogBound/Equations/Translation.lean) · [Family](../SectionConjecture/LogBound/MarkedWires/Family.lean) · [Fits](../SectionConjecture/LogBound/ScalarCopy/Depth.lean)

### Formalization notes on §§20–23 · [Which two negative rows agree at the receiver?](Proof-InternalSpecialization.md)

[trmark](../manuscript/trmark.tex) · [trmean](../manuscript/trmean.tex) · [trchoice](../manuscript/trchoice.tex)

[Five](../SectionConjecture/LogBound/SignedSamples/Five.lean) · [Matched](../SectionConjecture/LogBound/Signed/Hub.lean) · [CompiledMarked](../SectionConjecture/LogBound/FullRows/CompiledMarked.lean) · [Slopes](../SectionConjecture/LogBound/PriceBounds/Slopes.lean)

### Formalization notes on §§13, 20 and 23 · [Which series give the displacement at a marked lift?](Proof-Displacement.md)

[§7](Proof-Displacement.md#7-do-all-the-marked-centres-lie-in-the-open) checks the principal open at every label. [§8](Proof-Displacement.md#8-which-column-of-the-exponent-vector-does-fourier-sampling-read) traces the sampling and cusp variables through both changes of coordinates. [§9](Proof-Displacement.md#9-which-argument-does-the-arc-polynomial-read) checks the correction at the base time and the powers required on the root axes.

[trperiod](../manuscript/trperiod.tex) · [trmark](../manuscript/trmark.tex) · [trradius](../manuscript/trradius.tex) · [trchoice](../manuscript/trchoice.tex)

[Coords](../SectionConjecture/LogBound/MarkedCharts/Coords.lean) · [Lit](../SectionConjecture/LogBound/MovingGates/Lit.lean) · [Subst](../SectionConjecture/LogBound/MovingGates/Substitute.lean) · [Fits](../SectionConjecture/LogBound/MovingGates/Substituted.lean)

### Formalization notes on §§17–18 and 21–23 · [Which gates and mode registers occur in the five comparisons?](Proof-LastGates.md)

[trmean](../manuscript/trmean.tex) · [pocode](../manuscript/pocode.tex) · [pojunction](../manuscript/pojunction.tex) · [pogate](../manuscript/pogate.tex)

[CompiledMarked](../SectionConjecture/LogBound/FullRows/CompiledMarked.lean) · [ArcGates](../SectionConjecture/LogBound/ArcGates/Monomials.lean) · [Aligned](../SectionConjecture/LogBound/TerminalFrames/Aligned.lean)

### Formalization notes on §§17–18 and 21–23 · [Which coordinates and modes belong to the shared scalar transport?](Proof-OrdinaryRun.md)

[Keeping the extra polynomial characters](Proof-ExtraCharacters.md) checks the endpoint fields at infinity and the zero and positive taps at the finite receiver.

[§10](Proof-OrdinaryRun.md#10-does-a-passive-factor-require-a-product-state) keeps the full state across passive coordinates and checks which labels are read at the zero and heated sites. [§11](Proof-OrdinaryRun.md#11-does-the-arc-estimate-cover-the-common-time-coordinate) checks the separate constant and variable time estimates. [§12](Proof-OrdinaryRun.md#12-can-the-second-correction-remove-a-monomial-of-the-first) checks support inclusion and identifies the fixed code for the receiver. [§13](Proof-OrdinaryRun.md#13-how-do-the-actual-products-give-one-transport-for-all-five-tests) constructs one transport and checks why the final correction must stay at H. [§14](Proof-OrdinaryRun.md#14-which-reset-puts-the-receiver-readings-in-the-compiled-windows) checks the reset, the enumeration and the two root mean square bounds for the same population. [§15](Proof-OrdinaryRun.md#15-which-matrix-is-repeated-across-the-retained-frequencies) identifies the actual terminal matrix in every frequency block, including the surviving diagonal.

[trrank](../manuscript/trrank.tex) · [trwindow](../manuscript/trwindow.tex) · [pojunction](../manuscript/pojunction.tex)

[Shape](../SectionConjecture/LogBound/PolynomialCopies/Shape.lean) · [RelativeRun](../SectionConjecture/LogBound/ScalarGates/RelativeRun.lean) · [PureVar](../SectionConjecture/LogBound/ScalarGates/PureVar.lean) · [Modes](../SectionConjecture/LogBound/EndpointFlags/Modes.lean)

## Scope and conventions

The line references use the frozen TeX sources. File names such as “trperiod 476–499” refer to the corresponding lines of [trperiod.tex](../manuscript/trperiod.tex). Consult the [errata](../manuscript/ERRATA.md) and [addendum](../manuscript/Addendum-Sections-covers-and-abelian-logarithms.tex) alongside the draft. In particular, the selection note distinguishes the estimate in Appendix A from the formulation in the addendum.

The reports take the cited results of [OpenAI/math at the pinned revision](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints) as inputs and check how they are applied. The abbreviations [A], [M] and [S] refer to the preprints on adelic comparison, monodromy and periods, and the $p$-adic Schanuel conjecture. Standard results used in the manuscript retain their usual hypotheses. The notes do not settle any open Lean goal or certify the whole proof.

For the dependency lists see [Part I](PartI.md), [the logarithm bound](LogBound.md), [the addendum index](Addendum.md) and [the reviews of the inputs](InputReviews.md).
