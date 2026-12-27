# What has to be proved on one successful schedule?

[All mathematical checks](ProofChecks.md) · [Errata](../manuscript/ERRATA.md) · [Assembly issue](https://github.com/AnabLab/section-conjecture/issues/2098)

25 December 2026 · §23.8 and Appendix A · [`TorusSelection.measured_lists`](../SectionConjecture/LogBound/TorusSelection/MeasuredLists.lean#L61-L94)

**Result.** In the full statement, after choosing the lists and the regime, it is equivalent to give the following data for **each** selection and schedule required there.

1. One free outer ultrafilter $L$ on the scale indices.
2. One set of wires, lifts, distances and constants as in §1, satisfying fits, regularity and the full tables on $L$.
3. For $L$-almost every scale $i$ and all sufficiently late successful replicas $m$ at that scale, the actual `GoodLeaf` at tolerance $\delta/100$ for those data.

One can prove this using one suitable thermal series, layer and amplitude on the schedule. The other layer and amplitude choices in `OnGridLeaf` can then be handled with the same data. At **fixed** $\delta$ the exact equivalence uses $\delta/100+\eta$ for every $\eta>0$. Passage to $\delta/100$ in the full statement is justified in §5.

This is a logical reduction on paper. It gives neither the lists nor the measured estimates. In particular an almost-sure comparison for random outcomes would leave a quantifier over actual schedules to prove.

## 1. The statement with the filter exposed

Fix the data through the [selected schedule](../SectionConjecture/LogBound/TorusSelection/MeasuredLists.lean#L85-L94). Write $u$ for this schedule, $F$ for the two bands, $\epsilon>0$ for the translation exponent, $R_0$ for the jet order, $t_0$ for the time and $z$ for the regime. The scale labels $w_i$ and retained arithmetic sizes $k_i$ satisfy $k_i=w_i^2$ by [`Register.square`](../SectionConjecture/LogBound/Register/Labels.lean#L52-L96). The outcome at index $i$ is exactly [`u.result (i + 2)`](../SectionConjecture/LogBound/RowAssembly/Retain.lean#L68-L83). Write $S(i,m)$ for its [success predicate](../SectionConjecture/LogBound/Flags/Experiment.lean#L55-L82). Each such outcome has arbitrarily late successes.

The data in item 2 above are [the fields through `table`](../SectionConjecture/LogBound/CatalogueLevels/MeasuredLeaf.lean#L199-L221) with `P.fields.L.toFilter` set to $L$. Explicitly choose

* wires $K$ with `K.Fits` on $L$,
* finite label sets $\Gamma_i$, population $\omega$, good lift sets $G_d$, distances $x_d$ and constants $\beta,B_c,\varepsilon_m$,
* `Regular` and `Tables` for `SignalReadings.lifts` of these data. Its presentation $P_i$ is that of $K.P(w_i)$ with the common number of levels of $F$ at $\epsilon$ and the origin request.

The subscript in $\varepsilon_m$ follows the field `εm` in Lean. It is one real number fixed with the other constants. It cannot vary with the replica.

Let $G_\sigma(i,m)$ mean [`Simultaneous.GoodLeaf`](../SectionConjecture/LogBound/CatalogueLevels/MeasuredLeaf.lean#L111-L125) with precisely this $u,P,t_0,\omega,G_d,x_d,\sigma,\beta,B_c,\varepsilon_m,i,m$. This uses time factor $w_i/2$, exponent $m+4$, the book at $k_i$, and the original phase, reports and cloud. It includes book fitness for every group. In [`ReplicaLeaf.display`](../SectionConjecture/LogBound/CatalogueLevels/MeasuredLeaf.lean#L41-L62), at every qualifying phase, one family of raw pairs must work for every subsequent choice of units and every request. In particular the witnesses cannot change the arithmetic block at the measured units.

For a fixed series $V$, radius $N\ge1$ and field parameter $\ell_0$, [`OnGridLeaf`](../SectionConjecture/LogBound/CatalogueLevels/MeasuredLeaf.lean#L298-L307) is equivalent to the existence of items 1 and 2 and

$$
 \forall\eta>0,\qquad
 \forall^{L} i,\qquad \forall^{\mathrm{eventually}}m,\qquad
 S(i,m)\ \Longrightarrow\ G_{\delta/100+\eta}(i,m).
 \tag{1}
$$

The threshold for $m$ may depend on $i,\eta$. The scale event may depend on $\eta$. The notation $\forall^L$ means membership of the set of good indices in $L$.

The implication in [`ComparisonsLeaf.test`](../SectionConjecture/LogBound/CatalogueLevels/MeasuredLeaf.lean#L222-L225) starts with `K.Short`. It is available here. The labels increase strictly, so $w_i\to_L\infty$. Apply [`Wires.bounds`](../SectionConjecture/LogBound/Realization/Registers.lean#L43-L63) with fits, $\epsilon>0$ and the square identity. This also gives the two orders needed for [`Tables`](../SectionConjecture/LogBound/JointPlan/Tables.lean#L69-L76). The latter retains **every** positive integral stage rate, admissible stage ultrafilter and good sample. The outer choice of $L$ leaves these quantifiers in place.

## 2. Obtain one usable comparison

Suppose `OnGridLeaf` holds. Take rates from [`GridInputs.layers`](../SectionConjecture/LogBound/GridInputs/Assembly.lean#L142-L149) using [the proved grid supply](../SectionConjecture/LogBound/JointPlan/Existence.lean#L60-L66). They are chosen before $L$ and work for every input at radius $N$. Thus after the assertion returns $L$, a layer exists for [the given thermal series on $L$](../SectionConjecture/LogBound/ThermalSamples/Grid.lean#L52-L72). Obtain the [field budget](../SectionConjecture/LogBound/ScheduleFields/Grid.lean#L69-L84). After the four real choices in `OnGridLeaf`, take [admissible radii](../SectionConjecture/LogBound/ScheduleFields/Radii.lean#L37-L54) meeting both requested lower bounds. This gives a region $P$ and demands $\pi$ with [`ReadyLeaf`](../SectionConjecture/LogBound/CatalogueLevels/MeasuredLeaf.lean#L245-L255).

Use the calibration of [`impose P π`](../SectionConjecture/LogBound/ChosenModes/Scalar.lean#L34-L52). It appends the scalar demands to the tests, keeping the energy data and filter. Apply [the dyadic choice](../SectionConjecture/LogBound/Flags/Holes.lean#L178-L193) to its fixed-index eventual conditions as in [`Fields.measurements`](../SectionConjecture/LogBound/Realization/Schedule.lean#L88-L100). This gives an amplitude $A$ usable eventually for the imposed tests and with the required logarithmic growth. The retained $k_i$ agrees with the field size by the square identity. Forgetting the extra tests gives usability for $P$ itself. These are the three inputs to `ReadyLeaf`. Hence a comparison exists. The choices in this paragraph also rule out vacuity of the universal layer, radii and amplitude clauses.

## 3. Extract the late successful replicas

Only one comparison on $L$ is used from now on. In fact the same proof works starting with **any one** `ComparisonsLeaf` for which the amplitude is eventually usable for the imposed fields. Its initial fields give item 2. Fix $\eta>0$ and apply `test` to shortness and $\eta$. Obtain trials $T$ and [`PassLeaf`](../SectionConjecture/LogBound/CatalogueLevels/MeasuredLeaf.lean#L173-L179) with conditions $\operatorname{keep}(n,i)$.

First,

$$
 \forall^L i,\qquad \forall^{\mathrm{eventually}}m,\qquad
 S(i,m)\ \Longrightarrow\ \operatorname{Eligible}(T,A,i,m).
 \tag{2}
$$

Indeed the [checks of the trial net](../SectionConjecture/LogBound/ScheduleFields/Net.lean#L79-L90) are finite at each $i$ and eventually ready. The [amplitude](../SectionConjecture/LogBound/Flags/Calibration.lean#L55-L62) obeys its depth bound everywhere and its leakage inequality eventually. Apply [`RetainedTests.eventual`](../SectionConjecture/LogBound/RetainedTests/Replicas.lean#L25-L54). No cardinal bound uniform in $i$ has been used.

Suppose (1) fails at this $\eta$. Its set of bad scales belongs to $L$ by the ultrafilter property. Recursively choose $s(j)>s(j-1)$, starting at $j=0$ with no lower bound, in the intersection of this bad set and

* the set in (2),
* the set of scales with imposed usability,
* [`A.Ready j`](../SectionConjecture/LogBound/Flags/Retention.lean#L68-L75),
* the sets $\operatorname{keep}(n,\cdot)$ for $0\le n\le j$.

At each step this is a finite intersection of members of a free ultrafilter. This makes $s$ a [`Sequence`](../SectionConjecture/LogBound/RetainedTests/Centres.lean#L24-L28) for the imposed tests, hence also for the original tests. [`JointInputs.pay`](../SectionConjecture/LogBound/JointInputs/Signals.lean#L36-L53) gives `Paid` on the original trials. [`ChosenModes.balanced`](../SectionConjecture/LogBound/ChosenModes/Scalar.lean#L55-L69) gives `Balanced` for the prescribed $\pi$ from the imposed tests.

Now `PassLeaf` returns a single $j$ with eventual eligibility implying $G_{\delta/100+\eta}(s(j),m)$. Combine that implication with (2) at this very $s(j)$. This contradicts its choice in the bad set. Thus (1) holds. There is no countable intersection of members of $L$.

## 4. Reinsert the outer choices

Conversely assume the data and (1). For every rate record in `OnGridLeaf` choose the same $L$. Take any supplied layer and budget. In the four real choices take $a=c=x=y=0$. For each radius record meeting the bounds take the [location list](../SectionConjecture/LogBound/ScheduleFields/Lists.lean#L34-L65) with empty index sets and scalar condition identically true. The locations, values and their estimates are then empty families. Use any constant [demand](../SectionConjecture/LogBound/CalibratedSides/Rates.lean#L26-L30), for example the layer temperature with the other numerical fields zero. Both choices precede the amplitude.

For every amplitude allowed by `ReadyLeaf`, keep the data of item 2 verbatim. The dependence of their types on the region is through $L$ alone, as seen from the [field construction](../SectionConjecture/LogBound/RetainedTests/Fields.lean#L64-L97) and [the ordinary input](../SectionConjecture/LogBound/ThermalSamples/Grid.lean#L52-L72). In particular the presentation $P_i$ in $G_\sigma$ is a wire presentation, independent of the new region.

For each $\eta>0$ take [`Net.empty`](../SectionConjecture/LogBound/JointInputs/EmptyNet.lean#L36-L44) and set every $\operatorname{keep}(n,i)$ equal to the eventual implication at scale $i$ in (1). Each condition holds $L$-eventually. For every allowed sequence $s$ take $j=0$. The condition with $n=0$ holds at $s(0)$ and [eligibility implies success](../SectionConjecture/LogBound/RetainedTests/Replicas.lean#L38-L41). This gives `PassLeaf`. No new calibration estimate is needed, since the measured displays themselves have already been proved at every sufficiently late success in (1).

This argument uses no freedom to change the schedule or its actual readings. The new list is empty only in the auxiliary region for the logical implication. The original charged catalogue, table tests and [measured data on its pairs](../SectionConjecture/LogBound/RecoveredTables/Registered.lean#L60-L75) remain in the conclusion.

## 5. One tolerance in the full statement

Two checks justify the simplification from (1) to item 3.

### Monotonicity of the raw displays

For $0<\sigma_0\le\sigma$ a witness of $G_{\sigma_0}(i,m)$ gives one of $G_\sigma(i,m)$ with the same population, constants, book and receivers.

* The bound $\beta<\sigma_0$ persists. Since $0\le\beta<\sigma_0\le\sigma$, the right side of $\varepsilon_m(\varepsilon_m+2B_c)\le(\sigma-\beta)^2$ increases. The mean bound and book fitness are unchanged.
* For each [raw pair](../SectionConjecture/LogBound/JointPlan/Catalogue.lean#L48-L85) use [`Thresholds.widen`](../SectionConjecture/LogBound/Volume/FixedMesh.lean#L78-L98). It retains the cutoff, strikes and tails and increases the allowance. Rebuild the two [signed trials](../SectionConjecture/LogBound/Signed/Mesh.lean#L32-L36) with the same weights and blocks. Both `Uses` witnesses use the same entries and the same equalities. Only the allowance inequality weakens.
* The [programs](../SectionConjecture/LogBound/OperandTests/Programs.lean#L31-L60) keep their terms, instructions, receiver and source readings, both directions of the rows, tail bounds and weight identities. In [`Measures`](../SectionConjecture/LogBound/RecoveredTables/Registered.lean#L60-L75) keep the repetitions, points and transport. The receiver [`Close`](../SectionConjecture/LogBound/OperandTests/Endpoints.lean#L53-L55) bound weakens and the source one at $\beta$ stays unchanged. For [`Targets`](../SectionConjecture/LogBound/OperandTests/Endpoints.lean#L77-L80), in each [`Listed`](../SectionConjecture/LogBound/OperandTests/Means.lean#L54-L57) witness retain the zero equality or the same repetition and pointwise inequalities and enlarge the allowance bound. The signal, displays, ray sizes and RMS correction are identical.

The widening of the pair is independent of the tuple of units. Thus it respects the order of the two quantifiers in `ReplicaLeaf.display`. This proves item 3 implies (1).

### The reverse implication uses the earlier tolerance binder

In [the full statement](../SectionConjecture/LogBound/TorusSelection/MeasuredLists.lean#L61-L94), the setup, torus values, presentation and bands precede $t_0,\delta$. After the two inequalities $0<\delta\le1$, the only occurrence of $\delta$ in the types is in the final `OnGridLeaf`. Given the full statement, instantiate it at $\delta/2$, keeping the same earlier data. Use its witnesses for the whole remaining prefix, including the lists and regime.

At each selected schedule a thermal series exists by [`TorusLevels.tested`](../SectionConjecture/LogBound/TorusLevels/Selected.lean#L74-L79) and [`ThermalSamples.series`](../SectionConjecture/LogBound/ThermalSamples/Series.lean#L42-L69). Apply §§2–3 with this series and $\eta=\delta/200$. The tolerance in (1) is now

$$
 \frac{\delta/2}{100}+\frac{\delta}{200}=\frac{\delta}{100}.
$$

This proves item 3 for the new witnesses. It does **not** take a limit in the strict inequalities of any one fixed book.

Conversely the three items give (1) by monotonicity, and §4 applies to every series with the same data. One can even choose the outer indices $N=1,\ell_0=0$ at the reinsertion step. The actual grid used to prove item 3 may have to be much larger. In particular all the finite ranges used by the flags, grid comparisons and calibration still have to be covered in that proof.

## 6. Consequence for a division of the work

There are two sufficient forms of the geometric task.

* Prove the three items directly. Choose one thermal construction for the actual schedule and prove the measured estimate at each sufficiently late successful replica on the indicated scale set.
* Construct one region and one amplitude with eventual imposed usability and prove its comparison by the subsequence tests. Section 3 then gives (1), and §4 supplies the requested universal layer and amplitude clauses.

The scale set, lift population and wires may depend on the selected schedule. The bands, lists, regime and all earlier choices must keep the order in `measured_lists`. In particular the argument does not turn success at one embedding or for one positive-measure ensemble into success for every schedule. The [selection check](Proof-Selection.md) describes the separate arithmetic and geometric requirements.
