# Which data can be fixed before choosing the marked rows?

[All mathematical checks](ProofChecks.md) · [Errata](../manuscript/ERRATA.md)

25 December 2026 · §§20–23 · trmark 188–309, trwindow 199–214, trchoice 219–246 and 351–405, trsync 1–48

**Question.** A reduction of [jointInputs](../SectionConjecture/LogBound/JointInputs/Existence.lean) may specify the tests before sampling and ask for their geometric interpretation later. What has to be shared between those assertions?

**Conclusion.** The prescription can be chosen in advance as a rule with the arguments below. Several of its values have to vary. The following checks give necessary identifications for such a reduction and ways to obtain them from the construction in the paper. They do not supply the geometric instance in Lean.

## 1. Order of the finite choices

Use $K$ for the manuscript scale $k$, $n$ for the physical dyadic replica number, and $B$ for the manuscript cloud size. In the [receiver convention](Proof-ReceiverUnits.md) these are $K=w^2$, $n=2^{m+3}$, $B=b+1$. The indices of a [PriceRows.Suite](../SectionConjecture/LogBound/PriceRows/Block.lean) are $K,b,m$.

| When | What the choice may involve |
|---|---|
| Fixed geometric diagram | Open sets and finite étale spread, paths with their vertices, bottom covers, maps of lattices, scalar seed families and the rule assigning shears |
| Fixed accuracy and format | Uniform bounds, cutoff, accuracy of meshes, the templates of the expressions and a bound on the number of tests |
| At the packet scale, before sampling | Closed point, alternatives, genuine lifts, frame torsors at all required levels, coherent cusp roots, field for the coefficients, all the retained prescriptions |
| At a prescribed replica and cloud index | Replicated label actions, jet cutoffs, positions, number of windows, the actual scored rows for each allowed list and order |
| On the selected cloud | The constant values of finitely valued counts, the actual successful entries and their identification with the readings at the selected units |

The rule for the fourth row of the table is specified before sampling. This is compatible with one common law for every replica in trsync 1–34. The rule has to supply the data at every required replica. It cannot depend on which rotations or units subsequently succeed. The [selection check](Proof-Selection.md) explains why the successful replica itself may be chosen late.

### What changes with the level

The cover $U'\to U$ in trmark 95–121 has fixed degree. This counts lifts, before choosing frames. The set $\mathcal T_K$ in trmark 193–220 is obtained from the frames of the systems and vertices at the required binary levels. Take all frames at each distinct vertex and reuse the chosen frame at every occurrence of that vertex. On the connected spread the degree of each finite étale marking cover is constant at **that level**. This supplies equal cardinalities for both centres and all lifts there. Its field at a given centre is independent of $n,B$.

A level-independent frame count would fail even for the full frames of a free module of rank one over $\mathbb Z/2^a$, with $2^{a-1}$ frames for $a\ge1$. The actual joint frame set also includes systems and maps other than the frame at a single vertex. The type [MarkedChart.Marking](../SectionConjecture/LogBound/MarkedCharts/Basic.lean) describes the sheets of one level at a centre. A count for this type alone cannot certify that the product list uses each simultaneous choice with the correct multiplicity. The arithmetic list must enumerate the full fibre, or repeat each entry with the same multiplicity. This is the weight used in trchoice 235–246.

### What changes with the replica or cloud index

At fixed $K>1$, positive amplitude $\epsilon_K$ and replica $n$, trmark 296–298 requires

$$
 \epsilon_K\sqrt{\log K}\sqrt{nB}
 \le D_* < 2\epsilon_K\sqrt{\log K}\sqrt{nB}.
$$

A fixed Taylor order fails the lower bound as $B$ tends to infinity. Taking the next dyadic order works for sufficiently large $B$. The label type may grow too. A fixed nontrivial alphabet of size $d$ gives $d^{nB}$ strings before including modes. Fixing a scalar family in fxstart 47–80 fixes its geometric law and its independence from the moving centre. It does not fix the size of every matrix representing that law.

For a formal interface, [Route.withShear](../SectionConjecture/LogBound/MovingGates/Route.lean) keeps the centres and arcs of a route initially on the singleton label set. It inserts the permutations on the actual labels at realization. The two [uniform price lemmas](../SectionConjecture/LogBound/FullRows/Uniform.lean) put the common bound before the varying label types and cutoffs. Finite maxima or directed upper bounds on the fixed-level offsets are taken before the cloud limit. The common slopes and the coefficients multiplying $D_*$ must retain their original bounds. Summing either over every marking would introduce a new factor.

## 2. Identifying a gate over the chosen field

Let $\phi:F\to\overline{\mathbb Q}$ be the selected coefficient embedding. Let $g$ be the prescribed invertible matrix of series over $\overline{\mathbb Q}$ and $a$ the stored matrix over $F$. Require

$$
 \operatorname{upU}(\phi)(a)=g .
$$

In the pinned [scalar restriction code](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/VolumeComparison/Puiseux/ScalarRestriction.lean), downU is a total inverse choice. The equation $a=\operatorname{downU}(\phi)(g)$ alone gives no range assertion. Take the one-by-one unit with constant coefficient $\sqrt 2$ and $F=\mathbb Q$. The inverse choice exists, but the constant coefficient of the image of any candidate would be rational. The displayed equation is impossible.

One sufficient route is to prove [Stored](../SectionConjecture/LogBound/FullRows/Interface.lean) for the prescribed gate, set $a$ by descent and apply Stored.upU_downU. If the raw gate has already been constructed as a product of images under upU, use multiplicativity and the left inverse directly. Budget control of the descended object alone does not imply the displayed identity.

For the moving input first substitute the actual base increments. With $s$ the substitution, $\psi_M,\psi_S$ the two renamings and $j_c$ the pumped cusp slot, the single cusp convention requires

$$
 \psi_M(s.\iota(\mathrm{none}))=j_c=\psi_S(()) .
$$

Retain the corresponding root orders, using cusp_root in the uniform price file. Take the scalar input from the constant systems of fxstart. Tensor the inputs at the same rotation before the Fourier operation. The [leaf and last gates](../SectionConjecture/LogBound/FullRows/Leaf.lean) have different roles. The nominated permutation and final scalar motions belong to the positive calculation. For the common side the extra arc motion is the identity. On the arc side the first motion acts before the second. For left actions this gives the matrix product $T_2T_1$. In the negative calculation retain the same scores, pivots and fills without those final motions. For the negative H term retain both the [finite-place continuation](Proof-MarkedFibres.md) and the [complex mean comparison](Proof-InternalTrace.md).

## 3. The window count determines the exact price weight

Set $S=K^s$. Write $x=HR_*/(\lambda S)$, $y=\vartheta R_*/(\lambda K)$ and let $N_*,m_*$ be their upward dyadic roundings. On the cloud tail both arguments exceed one. Then

$$
 P=N_*/m_*,\qquad
 \frac{H}{2\vartheta}K^{1-s}<P<\frac{2H}{\vartheta}K^{1-s}.
$$

This follows separately from $x\le N_*<2x$ and $y\le m_*<2y$. The open interval has ratio four, hence contains at most two dyadic powers. The same ultrafilter can fix all the required counts by finite intersection at a fixed scale, prescription list and replica. There is no intersection of countably many sets of full ultrafilter measure here. For fixed $s<1$ the lower bound diverges as $K$ increases.

In [Output.Family.weight](../SectionConjecture/LogBound/Output/Price.lean) the weight is $W=\#\mathrm{Rows}\,P$, as in trchoice 351. This differs from the receiver temperature factor. A constant upper bound on the number of rows does not make $W$ independent of $K$. In the budget inequality $5W\le A Z$, where $A>0$ is the allowed error, one may replace $W$ by an upper bound when choosing $Z$. See [Four.Reads](../SectionConjecture/LogBound/SignedSamples/Four.lean) and [Five.Reads](../SectionConjecture/LogBound/SignedSamples/Five.lean). But [Table.Sees](../SectionConjecture/LogBound/MarkedCatalogue/Trials.lean) tests **equality** with the registered weight. Record the weight for the actual number of windows at each index. After choosing the cloud take its constant value there, as in trwindow 203–207. The same restriction fixes the length of the list when the other multiplicities are already fixed.

## 4. What a registered threshold identifies

With $R_p=R_c=R$, a normalized threshold $q$ gives the following two different arguments.

| Consumer | Argument |
|---|---|
| Table.Sees and the probe of [Lookup](../SectionConjecture/LogBound/OperandTests/Register.lean) | $q$ |
| [Programs.direct and inverse](../SectionConjecture/LogBound/OperandTests/Programs.lean), hence the strike argument of [canonicalScore](../SectionConjecture/LogBound/FullRows/ColumnScores.lean) | $Rq$ |

The second fill is $C_2-Rq$. For $C_2=0,R=2,q=1$ it is $-2$. Passing the bare catalogue label to canonicalScore gives $-1$. This discrepancy affects an actual column before taking a limit.

Fixing a threshold rule before sampling is compatible with exact scores. For example, put $\Gamma=\mathbb Q A_p\log p$ with $A_p>0$ the common receiver weight in the temperature. Fix a cutoff $M>0$ and an error $e>0$. Choose an integer $L>M(1+M)/e$. At each $K,m$ choose

$$
 h\in\frac{\Gamma}{R}\ \cap
 \left(\frac{M}{L+1},\frac{M}{L}\right).
$$

Density gives such a step. The mesh through $Lh$ has exactly $L+1$ points and every argument in $[0,M]$ lies at distance less than $h<e/(1+M)$ above a mesh point. These raw strikes all lie in $\Gamma$. Its cardinal bound is independent of $K,m$. Requiring the *same nonzero normalized step* at two consecutive replica exponents at a fixed scale and weight would give two nonzero elements of $\Gamma$ in ratio $\sqrt2$, impossible. This restriction arises from the exact score construction. The paper's approximation in trchoice 219–228 only needs consistent shared rounding.

Use one unstruck pair for the whole mesh. Reversal swaps the two operands. Apply the raw strike to the second operand in that order. Share the block enumeration across signs and keep the actual request index. The equality for the H internal list at the receiver is over the full continued fibre. Before selecting a successful rotation, provide the registered entries for all prescriptions at the cloud indices where they are needed. At fixed data an eventual condition in $b$ suffices when the thinned indices tend to infinity. For finitely many thresholds take the maximum of their starting indices. [Table.Displays](../SectionConjecture/LogBound/MarkedCatalogue/Trials.lean) uses exactly the retained tail. A single starting index depending only on the precision would require a stronger uniformity assertion.

These tests check how the lists enter the proof. An implication from lists satisfying them still needs to construct the ranks and short registers on the very same geometric family. Neither the cardinal estimates nor equality of the arithmetic row values alone identifies that family.

## 5. Can the geometric comparison use a catalogue for an unspecified reading time?

**Order in the paper.** [Trlist 13–39](../manuscript/trlist.tex) fixes an integer reading time $t_0\ge1$ and an accuracy. [Trchoice 378–405](../manuscript/trchoice.tex) takes all five readings with length budget $\ell=2(s_0+3)t_0$. The factor two permits the intermediate rays in the [midpoint comparison](../manuscript/pometric.tex). For a flag of length at most $s_0+3$ every temperature change through time $2t_0$ lies in $[0,\ell]$. The reference family of [trcal 21–39](../manuscript/trcal.tex) therefore includes it. Use [pojoin 19–56](../manuscript/pojoin.tex) to choose a recentering interval with $M>\ell$, $U_0-M>\ell+1$, then the finite expressions on that interval. These choices are available before fixing the embeddings and angles. The later joint tests use those expressions on the same representatives, before selecting a successful replica as in [trsync 124–145](../manuscript/trsync.tex).

The comparison at a given time can thus depend on that time. [Trrank 426–448 and 459–474](../manuscript/trrank.tex) requires arbitrary large fixed times with a common law across the requests at each time. It never asks one fixed collection of evaluated rays to work simultaneously for unbounded times. Keep this parameter distinct from the arc coordinate and the arithmetic level increment, as in [JointInputs.After](../SectionConjecture/LogBound/JointInputs/Schedule.lean).

### 5.1. A test that detects a lost parameter

In [JointPlan.Tables](../SectionConjecture/LogBound/JointPlan/Tables.lean) follow the probes through [Sees](../SectionConjecture/LogBound/MeasuredFlags/Probes.lean) to [Sampling.Observes](../SectionConjecture/LogBound/FlagLimits/Observed.lean). For every representative the two [profile coordinates](../SectionConjecture/LogBound/FlagLimits/Squares.lean) are
$$
 t_0^2\,\mathrm{speed},\qquad t_0^2\,\mathrm{speed}-\mathrm{signal}(t_0).
$$
The signal here belongs to the measured profile. In the finite construction [Frame.recorded and Frame.slot_anchor](../SectionConjecture/LogBound/JointPlan/Centres/Frame.lean) assign the first of these coordinates before averaging. For a reference chain $D$ of cap $c$ at geometric scale $w>1$, the [energy](../SectionConjecture/LogBound/RaySizes/Speed.lean) and [squared anchor](../SectionConjecture/LogBound/RaySizes/Signal.lean) are
$$
 E=\sum_{j=0}^{c-1}(2j+1)\log|D(j+1)|,\qquad A(t_0)=\frac{t_0^2 E}{\log w}.
$$
For instance take $w=2$, $D(1)$ of order two and all later subgroups trivial. Then $A(1)=1$ and $A(2)=4$. Even on the same labels, with identical weights and the same normalization, one fixed squared anchor cannot serve both times. Permuting or uniformly repeating the readings does not alter this discrepancy.

The same dependence occurs in [OperandTests.Readings.anchor](../SectionConjecture/LogBound/OperandTests/Readings.lean). In raw units the required square is $2^{b'}(wTt_0)^2 E/2$. Division by $\operatorname{uSig}(w,b',T)^2$ gives exactly $A(t_0)$. The [replica conversion](Proof-ReceiverUnits.md) cancels out of this ratio. Changing the replica index alone cannot repair a mismatch in time.

This diagnoses a possible error in a reduction. Suppose an arithmetic predicate $C(t_0,P)$ on lists $P$ ignores $t_0$ in its definition. Then a theorem taking arbitrary $P$ and deducing the required geometric construction from $C(t_0,P)$ for every $t_0$ would apply to the same $P$ at **every** time. The example rules out reusing its same actual anchors. It does not rule out a richer catalogue with distinct entries for each time. Such a theorem would need to prove that the appropriate entries are available. Naming $t_0$ in the predicate's argument list gives no such proof.

### 5.2. Fixing the accuracy before sampling

There is a useful bound in exactly the required order. Let $D_0$ be the uniform cap bound from pojoin 47–56, in the same distance units as the geometric family. Suppose the relevant finite group has order at most $w^N$ and $c$ bounds all the reference caps. Then
$$
 E\le N\log(w)\sum_{j=0}^{c-1}(2j+1)=N\log(w)c^2 .
$$
This is [cost_le](../SectionConjecture/LogBound/RaySizes/Bounds.lean). The triangle inequality bounds each geometric distance by $B=D_0+t_0c\sqrt N$. For an order bound in $K=w^2$ double its exponent to obtain $N$. A single upper bound on the fixed bands suffices. Thus the mean squared distances on the full population are at most $B^2$, independently of the number of lifts, markings or windows. If a finite representative incurs an additional error of at most one in root mean square, use $B+1$ for that family.

Fix $\sigma>0$ and $0\le\beta<\sigma$. For the exact geometric family choose
$$
 0<\varepsilon\le\min\left\{1,\frac{(\sigma-\beta)^2}{1+2B}\right\}.
$$
Then $\varepsilon(\varepsilon+2B)\le(\sigma-\beta)^2$, the condition in [RecoveredTables.corrected](../SectionConjecture/LogBound/RecoveredTables/Calibrated.lean). One can use a fixed lower bound on $\sigma$ if the final comparison is allowed a larger tolerance. These are bounds for fixed time. The independent bound on the distance to cold remains $D_0$ when taking the large-time limit.

### 5.3. A sufficient joint construction

Here is one precise place to separate construction from deduction. Keep the arithmetic lists and the following witnesses in the same existence assertion, in their original order. All later data must concern the schedules from those lists. No choice of a new schedule is implicit.

1. At the [grid](../SectionConjecture/LogBound/CatalogueLevels/Layers.lean), keep the demands before the amplitude. For every allowed amplitude give the wires, their width bound, the lifts and their regularity, and the tables of the [comparison](../SectionConjecture/LogBound/ChosenModes/Comparisons.lean). Use the [signal lifts](../SectionConjecture/LogBound/SignalReadings/Lifts.lean) at $t_0$ for the same presentation, population and geometric distances as in step 3. The short-register estimates use precisely the wires and lifts of those tables.
2. Under the shortness condition, for each accuracy slack take trials and the eventual conditions in [Pass](../SectionConjecture/LogBound/ChosenModes/Trials.lean). For each retained, paid, balanced sequence it suffices to have one of its scales such that the following data exist at every sufficiently late eligible replica. Supply one book with all its labels fitting, and one receiver list, before choosing a private rotation. For every good rotation supply [addresses](../SectionConjecture/LogBound/OperandTests/Phase.lean) for the original reports before choosing the receiver units.
3. For every chosen tuple of units and each request give one transport with sample size equal to the size at those addresses. Supply the hypotheses of [RecoveredTables.measured](../SectionConjecture/LogBound/RecoveredTables/Measured.lean) on the five ordered pairs of those addresses. This includes the charged programs in both directions, the receiver displays, complex comparisons, the raw anchor identity at $t_0$ and the two repetitions of the given lift population. Use the arc repetition for $H$ and the common repetition for all four remaining tests. The two repetitions and the common matching permutation serve the entire table. The bounds in §5.2 address the numerical hypotheses only.

**Deduction.** Transport the five pairs along the size equality in step 3. The measured theorem gives the readings for the normalized transport. [Normalization](../SectionConjecture/LogBound/SignalReadings/Transport.lean) retains the sample size, the permutation, and the same points and references with their metrics divided by the signal. This proves the display condition for the addresses. With the book and the receiver list of step 2 this supplies a [Replica](../SectionConjecture/LogBound/JointInputs/Replica.lean). Its fitting labels give [Simultaneous.Good](../SectionConjecture/LogBound/Simultaneous/Stage.lean), hence the required Pass. The common table and this short-register assertion give the comparison for each allowed amplitude, as required by Ready.

This deduction does not construct the witnesses in steps 1–3. In particular, an arbitrary list of correctly priced gates may have no specified connection to the reference flags, to the lift population or to the chosen amplitude. Those identifications are obligations of the joint construction.

### 5.4. Which amplitudes satisfy the moving cutoff bound?

The accuracy $\varepsilon$ of §5.2 and the dyadic amplitude $\epsilon_K$ of [trmark 296–298](../manuscript/trmark.tex) have different roles. For the amplitude on the selected sequence use [Amplitude.dyadic](../SectionConjecture/LogBound/Flags/Amplitude.lean) at the level supplied by [Calibration.Amplitudes](../SectionConjecture/LogBound/Flags/Calibration.lean). Write $s$ for the sequence of scales in step 2 and $r_j=A.m(s(j))$ for the retained dyadic level. Then
$$
 \epsilon_{K_j}=2^{-r_j},\qquad r_j\ge j,\qquad 2\sqrt2\,\epsilon_{K_j}\le 2\sqrt2\,2^{-j}<1\quad(j\ge 2).
$$
The middle inequality is the first component of [Ready](../SectionConjecture/LogBound/Flags/Retention.lean) on this sequence. In particular the [positive cap estimate](Proof-InternalSpecialization.md#8-the-actual-tuple-and-the-positive-cap) can use $2\sqrt2\,\epsilon_{K_j}$ as the small parameter in [Orders.of_raw](../SectionConjecture/LogBound/PriceBounds/Orders.lean) for the paired replica count. This requires the actual moving cutoff of the selected row to satisfy the upper bound of §1 at that amplitude. The numerical bound on $2^{-r_j}$ alone cannot control a separately chosen cutoff.

There is a filter issue here. Convergence on the calibration ultrafilter need not hold along an arbitrary increasing sequence. For example, the indicator of the odd integers tends to zero on an ultrafilter containing the even integers and is identically one along the odd integers. The pointwise inequality above works on every retained sequence. [Sequence.small and Sequence.high](../SectionConjecture/LogBound/RetainedTests/Centres.lean) give respectively the required decay and the growth of $\epsilon_{K_j}\log w_j$ on it, where $w_j$ is the retained scale and $K_j=w_j^2$. The second assertion also uses the scalar tests. It implies $1/\epsilon_{K_j}\le\log w_j$ eventually, sufficient for the reciprocal loss in comparing Taylor orders.

## 6. Can one recovery estimate serve every selection?

The order in [ConstructionAt](../SectionConjecture/LogBound/TorusLevels/Joint.lean) after the working opens are supplied is
$$
 \exists P\ \exists z\ \forall q\in\operatorname{Selected}(P)\quad
 \exists N,\ell_0\ \forall\text{ admissible thinnings, schedules and thermal series}.
$$
Here $P$ denotes the catalogue family, $z$ the four parameters of [Regime](../SectionConjecture/LogBound/Construction/Disks.lean), and $q$ an entire [selection of levels](../SectionConjecture/LogBound/MarkedSelection/Selection.lean). The thinning and phase choices come later. If one chooses $z$ after $q$, uniformity still needs proof. Even a family of constraints $L\ge j$ indexed by positive integers has a solution for each $j$ without having a common solution.

**Order in the manuscript.** [Trchoice 378–405](../manuscript/trchoice.tex) counts the operand comparisons before choosing the mesh. The list excludes individual windows and arithmetic presentation tests. [Trwindow 15–20, 162–207](../manuscript/trwindow.tex) takes uniform tolerances and one grid, clips the disk, then uses the same two sampling parameters for all the markings. The bound needed at [trsync 133–147](../manuscript/trsync.tex) is a sum of mean squares over that fixed list. With the choice of §5.2, the minimum precision $\sigma_0=\delta/100$ in [Comparisons.test](../SectionConjecture/LogBound/ChosenModes/Comparisons.lean) is available before any selection. The later $\eta>0$ increases the allowed error. Use the [same threshold mesh](../SectionConjecture/LogBound/Volume/FixedMesh.lean).

**A numerical choice for the Lean formulation.** Fix a positive allowance $a$ no larger than any of the finitely many allocated window errors. Take $J\ge1$ bounding the number of groups in [Book](../SectionConjecture/LogBound/ProductDisks/Book.lean). A group can include every marking, lift and window of one comparison in its product enumeration, since the marks of that comparison use the same window count. In that case only the number of comparisons enters $J$. Require this grouping in the construction. For a fixed number of comparisons, listing all their individual markings as separate groups could make this argument fail.

Set $e=a/(10\sqrt J)$. Give each group allowance $a$ and take the recovery error $z.\varepsilon=e$. Require [Chart.Estimates](../SectionConjecture/LogBound/ProductDisks/Markings.lean) at $e$ at every member of a group. Then boundary, inner and centre budgets $2e,2e,e$ satisfy Book.Fits, and
$$
 \sum_{\rm groups}\left(\frac{2e+2e+e}{a}\right)^2\le \frac14<\frac12.
$$
The first $2e$ pays for the moving and scalar errors separately. The second pays for inner oscillation and recovery. One may request bounds strictly below $e$ to absorb limiting errors. For the per-mark requirement use [addendum, lines 616–662](../manuscript/Addendum-Sections-covers-and-abelian-logarithms.tex), including its separate moving and scalar hypotheses, and the [complex window check](Proof-ComplexWindow.md). A small mean over markings alone would not justify this step.

The remaining three parameters can also be fixed at this time.

* For the strip use [M, uniform clipping](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L7799-L7808). It supplies a width independent of the thermal choices and the disk, by two tail tests. A bound on the mean square alone would not control the tails. Apply the [unit conversion](Proof-ReceiverUnits.md) when using the paired chart. Halving the chart signal doubles the strip parameter.
* For $z.C$ use the fixed sufficiently large inner depth of trwindow 34–49. With finitely many compact patches take their maximum. Increasing the depth restricts the pointwise inner estimate to a smaller disk.
* For $z.\beta_{\max}$ use $1-\delta_s/4$ from [trperiod 1176–1183](../manuscript/trperiod.tex), where $\delta_s>0$ is the width parameter of [Band.admits](../SectionConjecture/LogBound/Scales/Range.lean), distinct from the reading tolerance. Every admitted $s$ satisfies $s\le1-\delta_s/2$.

Now choose the sampling constants against these parameters by [M, recovery of the centre](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L8627-L8646). In chart units choose $H\ge z.\mathrm{lo}$ and $0<\vartheta\le z.\mathrm{hi}$. If using physical constants with twice the chart signal, use half these constants there. The board products agree. Regime.eventually_ready supplies the large-scale bound before any particular chart is chosen. One may choose $z$ even before constructing $P$ so that the catalogue uses these same sampling constants. None of this makes the replica threshold uniform over subsequent realizations. [Simultaneous.along](../SectionConjecture/LogBound/Simultaneous/Stage.lean) allows that threshold to depend on the retained scale.

## 7. How to recover an address from the issued table

[Trchoice 407–425](../manuscript/trchoice.tex) prescribes the alternatives before knowing which embedding will be used. [Trsync 100–145](../manuscript/trsync.tex) then fixes the data and uses the selected geometric comparison at a late replica. Here is a sufficient transfer argument for that order. It needs the following concrete hypotheses on the issued comparison entries.

1. Fix a retained scale $K$, replica index $m$, choice of alternative, request and test. On all sufficiently late raw cloud indices $b$, the table contains the prescribed entry in each direction at each point of the same nonempty finite mesh. Assume its cutoff and tail data satisfy [Thresholds](../SectionConjecture/LogBound/Volume/Thresholds.lean). Its test, strike, scales and signed observations are the prescribed ones. Its allowance is at most $A_0$, the allowed mesh charge. Its length $n_b>0$ is bounded and common to the two directions, all strikes and all five tests of this request. Use the same positive scales for the two orders and all strikes, as in §4.
2. For a given test the exact weight $W_b$ is a positive integer, common to both directions and every strike at $b$. This holds for positive numbers of stacked rows and windows by §3, if the same row counts have been verified. One may use different weights for different tests.
3. The entry is registered on the actual packet and centres. At success the charged readings are those for its prescribed program. A choice of the program witnessing the charges may be retained together with the entry.

**Identifying the catalogue.** Apply [TorusLevels.same](../SectionConjecture/LogBound/TorusLevels/Selected.lean) using the included coefficient data, the ground field containment and the guard on the opens. The [Issued equality](../SectionConjecture/LogBound/TorusLevels/Level.lean) identifies the entire selected level with the one built at that packet and those centres. [Bundle.level](../SectionConjecture/LogBound/CatalogueLevels/Base.lean) uses the reports of that table. Use [retained, thin and result](../SectionConjecture/LogBound/RowAssembly/Retain.lean) with their common shift by two. Writing $u$ for the outcome, the raw index at cloud position $l$ is $b_l=\mathrm{thin}(u.\mathrm{index}(l))$. The [selected thinning](../SectionConjecture/LogBound/Sampling/Plan.lean) and the outcome index are strictly increasing. The cloud filter refines the cofinite filter, so $b_l$ tends to infinity there. This proves that all the eventual hypotheses above hold together on the cloud for the finite mesh.

**Bounding the exact weights.** There is a second way to see that the weights take only finitely many values on successful observations, even if only the issued prices are available. At fixed $K,m$ the two subsequence assumptions of [Raw](../SectionConjecture/LogBound/CatalogueLevels/Raw.lean) imply eventual [Programs.Fits](../SectionConjecture/LogBound/MarkedCatalogue/Fees.lean) by [combine](../SectionConjecture/LogBound/CatalogueLevels/Offsets.lean). One can take the two enlargement arguments zero, keeping the [size constant](../SectionConjecture/LogBound/CatalogueLevels/Budget.lean) $F\ge1$. In particular, if the stated size bound failed infinitely often, one of the two types of program would fail infinitely often. A strictly increasing sequence of those raw indices with one violating program at each index contradicts the corresponding frequent estimate. This argument requires no programs at unused early indices.

At success, [Four.Reads](../SectionConjecture/LogBound/SignedSamples/Four.lean) gives $5W_b\le A_b Z_b$ using the positive form at the actual label. For $H$ use [Five.Reads](../SectionConjecture/LogBound/SignedSamples/Five.lean) with the internal form. In both cases the [common bound](../SectionConjecture/LogBound/CostedLists/Heights.lean) and [Size.windows](../SectionConjecture/LogBound/PriceBounds/Size.lean) imply
$$
 0<5W_b\le A_b Z_b\le A_0 F (K/K^{s_b})^2\le A_0 F K^2,
$$
since $K\ge2$ and $s_b\ge0$. This argument permits different exponents on different entries. Bounded integral weights have finite range. Bounded real weights alone do not suffice, since equality with the weight of the key is required.

**Constructing the two lookups before choosing units.** Fix a good private rotation $j$. If $u.\mathrm{ok}(m,l,j)$ holds on the cloud ultrafilter, use [success](../SectionConjecture/LogBound/MarkedCatalogue/Trials.lean) to apply the bound just proved. On this set take the finite partition by the vector of lengths and weights for the finite request and test list. Exactly one such cell belongs to the ultrafilter. On its intersection with the preceding conditions, choose the prescribed table indices in both orders, for every mesh point. Use these sets as the active sets of [Lookup](../SectionConjecture/LogBound/OperandTests/Register.lean). A key consists of the table index and the equality of its length with the chosen length. [Reading.report_eq](../SectionConjecture/LogBound/MarkedCatalogue/Display.lean) gives equality of its signed block with the original observation on the successful sample. Alternatively, given this equality for specified trial blocks, Table.Displays and Table.lookup return lookups with those blocks on the required set.

In the other case the complement of the success condition belongs to the ultrafilter. Empty active sets satisfy Lookup.covered there, with any fixed positive weight. No tuple satisfies [Chosen](../SectionConjecture/LogBound/Hubs/List.lean) for this rotation, since that would imply eventual success. Thus the universal assertion about choices of units has no instance in this case.

This gives [Addresses](../SectionConjecture/LogBound/OperandTests/Phase.lean) with the fixed lengths and the two orders on a common mesh. Merely matching the numerical labels would not give the required observation. For example, the key fields tested by Lookup.same do not distinguish two requests with identical scales, thresholds, weight and allowance. Two signed blocks with the same such labels can differ in a receiver entry. The construction uses the actual key or the full equality of blocks.

**Remaining geometric obligation.** For each chosen tuple and each request, transport the five ordered pairs together along the size equality for that request. The [programs](../SectionConjecture/LogBound/OperandTests/Programs.lean) must realize those blocks for every strike by one pair of lists of operands and its reversal. This is where to supply the analytic estimates, the chosen receiver evaluations and the shared frame identifications of §5.3. The address argument supplies none of these facts. A proof that a catalogue contains certain rows, followed by a proof about an independently chosen set of operands, would leave this identification open.

## 8. Which repetitions have to agree across requests?

[Theorem 19.1 and its averaging convention](../manuscript/trlist.tex) require the same complex common family with its weights for every request (lines 15–38 and 45–63). Lines 87–94 explicitly allow the matching at $p$ to depend on the request. [Statement 9](../manuscript/Addendum-Sections-covers-and-abelian-logarithms.tex) uses a single preparation and simultaneous choices of replica and phases. Apply [erratum A-4](../manuscript/ERRATA.md) to its complex $V$ test. The need for one common law is visible in [trrank 428–458](../manuscript/trrank.tex), where the numerical argument sums over the requests.

### 8.1. One law and two enumeration maps

Work at one retained stage. Write $\Xi_{\rm b},\Xi_{\rm a}$ for the common and arc lifts. They are full fibres of the same fixed cover, of the same positive degree $d_0$. Fix a bijection between them just to record both sets of geometric distances on one index set $\Gamma=\Xi_{\rm b}$. The existence of this bijection uses equal cardinality. It asserts no continuation at infinity. Any separate requirement on how to pair lifts for the rank tests must be respected when choosing it. In particular, when the rank construction already supplies a pairing, use that one. The [constant kernel calculation](Proof-RankTable.md) uses the ranks on the common open of [trmark 22–38](../manuscript/trmark.tex), so this term does not depend on the pairing. Use the full uniform law $\omega$ on $\Gamma$.

For each request $\nu$, order its two finite lists. Write $n_\nu$ for their common positive length. Project each row to its lift, using the fixed indexing above for the arc list. This gives maps
$$
 b_{\nu,0},b_{\nu,1}:\{1,\ldots,n_\nu\}\longrightarrow\Gamma .
$$
Every lift on a side has the same positive number of markings on that side. If there are $c$ markings, $P$ windows and $r$ copies of each marked window, then the lift occurs $cPr$ times and the list has $d_0 cPr$ entries. Consequently both maps have the same frequencies $\omega$. Permutations and uniform repetition preserve this assertion. The actual uniform construction can use the same length for all requests. The calculation only needs the indicated frequencies.

For a geometric distance $x(\xi,y)$ at reference $y$, let $r(a)=1$ for $H$ and $0$ for each of the other four tests. The reference $y_{\nu,a}$ uses $V_\nu$ at $V$. The repeated geometric entries satisfy
$$
 \frac{1}{n_\nu}\sum_{j=1}^{n_\nu}
 x(b_{\nu,r(a)}(j),y_{\nu,a})^2
 =\sum_{\xi\in\Gamma}\omega(\xi)x(\xi,y_{\nu,a})^2 .
$$
Group the left sum by fibres to prove the equality. This is [Repetition.mean](../SectionConjecture/LogBound/Realization/Replication.lean), applied to [the squared entries of the lifts](../SectionConjecture/LogBound/SignalReadings/Lifts.lean). The same proof works for a nonuniform law if both enumeration maps with those exact frequencies have already been supplied. An arbitrary real weight need not have a finite uniform realization.

[RecoveredTables.measured](../SectionConjecture/LogBound/RecoveredTables/Measured.lean) uses this equality to apply the same second moment bound $B^2$ to each repeated vector. Its two enumeration maps can be chosen at the individual request. The presentation, the underlying distances including the $V_\nu$ coordinates, the law, the good set and the constants remain common. Even a different ordering after choosing the units is harmless if the entries and their corrections are transported together. The addresses and their sizes precede those units. The [full mean](../SectionConjecture/LogBound/Realization/Lifts.lean) is taken before the rank argument discards exceptional lifts.

Choosing new weights per request would fail. With two lifts and two requests take squared distances $(0,1)$ and $(1,0)$. With any one law the two averages sum to one. Separate laws supported on the first and the second lift respectively give sum zero.

### 8.2. A single permutation inside each finite comparison

The order of quantifiers in Statement 9(2) alone would allow a different bijection for every reference. The stronger fact used by [Transport.common](../SectionConjecture/LogBound/Flags/Receiver.lean) follows from the construction.

* At a fixed receiver match lifts by the same split neighbourhood as in [trmark 137–151](../manuscript/trmark.tex). Match the full internal markings at the same vertices and keep the window index. The [matched fibres](Proof-MarkedFibres.md) and the nominated changes of trmark 326–362 are determined without choosing a reference.
* For that matching, [trwindow 359–390](../manuscript/trwindow.tex) carries the four references together. The same terminal operation preserves the four distances. The $H$ reading is on the original arc point. This uses the full point of [ordinary transport §10](Proof-OrdinaryRun.md#10-does-a-passive-factor-require-a-product-state).
* With the manuscript's bijection $\varphi_\nu:I_{\rm a}\to I_{\rm b}$ take its **inverse** for the common-to-arc order in Lean, conjugating by the chosen list enumerations. With copies, match corresponding copies. If the enumeration varies along the cloud at fixed finite size, the finite partition by permutations has a single cell in the ultrafilter. Use this cell for all four tests. [Normalization](../SectionConjecture/LogBound/SignalReadings/Transport.lean) keeps that permutation.

There are thus two kinds of maps. The $b_{\nu,r}$ represent the marginal geometric laws. The finite-place permutation carries the four actual measurements of one point to those of another. [Table.Exact](../SectionConjecture/LogBound/Realization/Receiver.lean) uses them in precisely these roles. Equality of marginal laws alone would be too weak. For example, let two arc columns both be $(0,1)$ and the corresponding common columns be $(0,1)$ and $(1,0)$. Each column admits a bijection, but the first forces the identity and the second forces the transposition.

## 9. Keeping the prescribed entry through selection

Here is a sufficient way to implement the address condition of §7 without comparing gates in different coordinate types. For the issued table keep the relation between a prescription and a particular key under which the row construction, both forms and the successful reading have all been proved. Alternatively, record a key for each prescription wherever the construction applies. Neither method needs an injective assignment. If two prescriptions reuse a key, verify the conditions for each use.

At retained index $i$, take the original stage and depth from the schedule at $i+2$, as in [RowAssembly.Retain](../SectionConjecture/LogBound/RowAssembly/Retain.lean). Fix the centres and one equality between the issued level and the retained level from [TorusLevels.same](../SectionConjecture/LogBound/TorusLevels/Selected.lean). This equality precedes the choices of units and serves all the requests. At replica $m$ and raw cloud index $b$, apply the function
$$
 v\longmapsto v.\mathrm{reports}.I\ m\ b
$$
to the level equality. Its source is the original table's index type. Indeed [Raw.bundle](../SectionConjecture/LogBound/CatalogueLevels/Raw.lean) retains the table, [Bundle.level](../SectionConjecture/LogBound/CatalogueLevels/Base.lean) takes its reports, and [catalogue](../SectionConjecture/LogBound/SignedSamples/Report.lean) keeps the index family and lengths.

For the selected alternative and each of the two directions, require on the successful cloud tail that the underlying key of the [lookup](../SectionConjecture/LogBound/OperandTests/Register.lean) is the image of the prescribed key under this identification. Use the thinned raw index of §7. The additional proof of the key's length in Position is immaterial by proof irrelevance. To verify the resulting signed block equality, eliminate the level equality first. The key now lies in the original table. Apply [Both.active](../SectionConjecture/LogBound/OperandTests/Phase.lean) and [Reading.report_eq](../SectionConjecture/LogBound/MarkedCatalogue/Display.lean). On the successful set the sample is evaluated by the very reading supplied with the key. This compares the two signs at once. No equality of gates across distinct presentations is required by this argument.

Finally [Programs.direct and inverse](../SectionConjecture/LogBound/OperandTests/Programs.lean) must be proved for those ordered pairs, on the same operand lists, for every mesh point. This fixes exactly where the realization of the signed observations enters. The existence of entries somewhere in a larger catalogue and the successful evaluation of some entries of that catalogue would not by themselves identify the prescribed ones. The calculation does not construct the analytic estimates or the transports required by the measured theorem.

## 10. Which parts of the list construction can be proved separately?

This checks the implications for the [proposed list statement](https://github.com/AnabLab/section-conjecture/blob/2491e66a17a1fd9052003b542a93914992a4852c/SectionConjecture/LogBound/TorusSelection/Covered.lean#L481-L523). The order in [trsync 100–158](../manuscript/trsync.tex) fixes the geometric tests on the same representatives, chooses a late replica, selects a good private phase and only then uses the receiver units. In particular the geometric tests determine which phases are good.

### The address assertion

Fix the issued data of §9, an admissible schedule and replica, and one **specified** admitted alternative for each request and test. These alternatives can already incorporate geometric constraints, for instance using the same alternative for several tests. At any private phase and tolerance $\sigma\ge\delta/100$, the two conditions *Realizable* and *Forward* together with issuance give addresses satisfying *KeyTie* for those choices. Here are the details connecting §§7 and 9 to the definitions.

* By [Realizable](https://github.com/AnabLab/section-conjecture/blob/2491e66a17a1fd9052003b542a93914992a4852c/SectionConjecture/LogBound/TorusSelection/Covered.lean#L347-L394), take $\sigma_0=\delta/100$, $e_0=\sigma_0^2/12$, the given $M\ge1$ and the prescribed step $0<h<e_0/(1+M)$. Its finite set contains zero. Every point $ih$ lies between zero and $M$ by $i\le\lfloor M/h\rfloor$. [Mesh.ofStep and Thresholds.widen](../SectionConjecture/LogBound/Volume/FixedMesh.lean) therefore give exactly this mesh with the stipulated tails, and allowance at least $e_0/(1+M)$ at $\sigma$. Both directions at every point belong to the menu. No extra registered strikes are needed.
* Write $b_l$ for the thinned index. At the successful indices, use the forward entry for **zero** at $b_l$ to determine the weight for each test. This suffices since the weight in *Realizable* is independent of the strike and direction. Choose the label of the successful draw. The count for this request is positive, hence the corresponding marked suite has index zero by [AtKey](https://github.com/AnabLab/section-conjecture/blob/2491e66a17a1fd9052003b542a93914992a4852c/SectionConjecture/LogBound/TorusSelection/Covered.lean#L238-L269). Apply *Weighs* there. The number of windows is a positive integer and [weight_pos](../SectionConjecture/LogBound/WindowPrice/Price.lean) applies even to terms without equations. Thus the weight is the real image of a **positive integer**, also for the four common tests where [Four.Reads](../SectionConjecture/LogBound/SignedSamples/Four.lean) alone has no positivity clause. Use the program specified by *AtKey* for the bound in §7. The exponent $s$ in that bound is positive by [Band.margins](../SectionConjecture/LogBound/Scales/Range.lean).
* If success holds on the ultrafilter, the single finite partition in §7 now supplies a common count per request and a weight per test. The signal is independent of $b_l$. Restrict activity to the intersection with all the forward existence conditions for the finite menu in use. At each active index **choose the keys witnessing those conditions**. Define [Lookup.key](../SectionConjecture/LogBound/OperandTests/Register.lean) by their images under issuance as in §9. For *same*, the test, strike, scales, weight and allowance are the first six fields at the key. The seventh gives the length equality. The proofs of the threshold, accuracy and level equality in [KeyTie](https://github.com/AnabLab/section-conjecture/blob/2491e66a17a1fd9052003b542a93914992a4852c/SectionConjecture/LogBound/TorusSelection/Covered.lean#L425-L454) are immaterial by proof irrelevance with the centres fixed. Merely taking the output of [Table.lookup](../SectionConjecture/LogBound/MarkedCatalogue/Trials.lean) gives equality of the blocks but loses the witness identifying the original key. For instance two distinct table indices may have identical probes.
* If success fails on the ultrafilter, still fix the eventual counts using the global bounds in *Realizable*. Take weight one and both active sets empty. The implication required in *covered* holds on the complement of success. The implication required in *KeyTie* holds there for the specified alternatives. As in §7 there is no chosen tuple on this branch. No assertion about an eventual weight for unsuccessful samples is required.

The resulting claim is only about addresses. In [ReplicaLeaf](https://github.com/AnabLab/section-conjecture/blob/2491e66a17a1fd9052003b542a93914992a4852c/SectionConjecture/LogBound/CatalogueLevels/MeasuredLeaf.lean#L109-L130) a single book of complex tests and a single receiver family precede the universal quantifier over phases. The address construction can be used **inside** that quantifier. To establish the measured estimates, retain the particular alternatives and physical identifications of the joint construction. A proof for one compatible selection at each good phase suffices. The address argument does not prove those estimates for every selection having the same numerical parameters.

### The Taylor cutoff

The [discrete choice of gates](https://github.com/AnabLab/section-conjecture/blob/2491e66a17a1fd9052003b542a93914992a4852c/SectionConjecture/LogBound/TorusSelection/LastGates.lean#L265-L291) includes the cutoff $D_{\rm Tay}$. The frame comparison at [the used band](https://github.com/AnabLab/section-conjecture/blob/2491e66a17a1fd9052003b542a93914992a4852c/SectionConjecture/LogBound/TorusSelection/Covered.lean#L247-L251) sees the shape and coordinate equivalence, independently of that cutoff. Keeping these fixed and setting the cutoff to one throughout would preserve this comparison. It would violate $\lambda D_{\rm Tay}\asymp R_*K^{-9}$ in [trchoice 70–72](../manuscript/trchoice.tex) as $\lambda$ tends to zero with $K$ and the replica fixed. Carry the actual cutoff rule into the row construction. The frame comparison by itself cannot supply it.

## 11. What does the jet at the selected place fail to control?

The [arc lemma in trperiod 808–855](../manuscript/trperiod.tex) starts from a fixed finite alphabet and substitutes the resulting parameters into fixed convergent power series. Its output includes uniform disks at infinity. The following test explains why passing only the selected-place conditions of *Realizable* to a later **universal** assertion about the arcs would lose a hypothesis.

Take the parameter $\theta$ of the paper and put $b=2R_0-1$, $N=K^2>b$. To one of the scalar series at stage $K$ add the polynomial
$$
 U_K(t)=p^{N^2}t^{N-b}(t-\theta)^b .
$$

It has the following properties.

1. Its constant term vanishes. It is defined over the same field as $\theta$. It has integral coefficients at every place over $p$ since $\theta$ is integral. The bounds on the nonconstant coefficients at the selected place persist by the ultrametric inequality.
2. For $0\le\ell<b$, the coefficient of $z^\ell$ in $U_K(\theta+z)$ is zero. This coefficient is exactly the increment in the binomial sum defining the $\ell$th jet. The addition is finite, so it preserves the required convergence of each sum.
3. The degree is exactly $N$. Thus even the **truncated** value at $\theta$ is unchanged, and the correction obtained by subtracting it from the actual entry in [§15 of the band check](Proof-Bands.md#15-uniform-error-in-the-vertical-coordinates) is unchanged. Each individual series retains any complex disk of convergence it had originally.

Yet at any fixed complex embedding $\iota$ the coefficient added in degree $N$ has logarithmic size $N^2\log p$. Worse, on the circle $|t|=\exp(-c_*K^a)$ of [pocode 77](../manuscript/pocode.tex),
$$
 \log|\iota(U_K)(t)|
 =N^2\log p-c_*(N-b)K^a+b\log|t-\iota(\theta)|
 \longrightarrow+\infty .
$$
Indeed $0<a<1$, $b$ is fixed and the last logarithm stays bounded uniformly in the phase because $\iota(\theta)\ne0$. Applied to a bounded original family this destroys boundedness even on the shrinking circles. Thus the obstruction survives a restriction to polynomial changes and exact equality at the point used for the receiver.

**Why the manuscript passes this test.** Write $q(t)=A_1 p^{c_1} t\sum d_j t^j$ as in the [arc calculation](Proof-ArcFlags.md). Let $D$ bound every conjugate of every digit in the finite alphabet, in the maximum norm. For each $0<r<1$ the norm of every conjugate on $|t|\le r$ is at most
$$
 \max_\iota|\iota(A_1p^{c_1})|\,D\,r/(1-r).
$$
Choose $r$ so this is inside a smaller closed polydisk of convergence of **all** the fixed group, chart and logarithm series. This also works for every stage, since only the digit sequence changes. Reducing $r$ further below $\min_\iota|\iota(\theta)|$ handles the division in [trperiod 886–915](../manuscript/trperiod.tex). For an ordinary entry bounded by $C$ there, Cauchy's estimate bounds the coefficients by $Cr^{-j}$. On $|t|\le r/2$ all its truncations are bounded by $2C$, with error at most $2C(|t|/r)^{N+1}$. This gives the uniform control actually used.

The example concerns only the inference from the isolated jet, coefficient and field conditions. It does not preserve the geometric construction, and gives no counterexample to the existential list statement. A separate lemma may return the actual bounded digits, fixed substitution formulas and their evaluation identities, or prove the estimates from these data before forgetting the witnesses. The same choice must supply the scalar entries and the inverse chart on the chosen disk.

## 12. What must survive a change of catalogue address?

**Claim.** Keep the raw trials of the two orders on the same mesh and at the same scales. Suppose they are paid on the reports of the actual selected level and have a single positive weight $W$ for every threshold in both orders. If the geometric comparison has already been established for these trials, it carries over to the two lookups obtained from their registration. This needs equality of observed blocks on the successful tail. A matching of the original indices as in §9 is a sufficient way to get this equality.

### Before choosing any units

Fix a replica, the book of complex tests and the hub lists, then a successful private rotation. Keep the common population and the measured columns fixed. For each request $\nu$, take one size $n_\nu$ shared by its five tests. For each test take a [Pair](../SectionConjecture/LogBound/JointPlan/Catalogue.lean) on the issued reports, with the constant weight property above. The weight may vary by request and test. The fields *first* and *second* are registration of each [raw trial](../SectionConjecture/LogBound/Signed/Mesh.lean) on the same samples. For the marked construction this follows from [Table.uses](../SectionConjecture/LogBound/MarkedCatalogue/Trials.lean) when the actual table displays the prescribed blocks. This requires the full observed block, including both signs, at the specified test, strike, arity, scales, weight and admissible allowance. A bound on the sum of the errors does not imply this.

Apply [addresses](../SectionConjecture/LogBound/MarkedCatalogue/Addresses.lean) separately to *first* and *second*. With $U$ the cloud ultrafilter, the output in each direction is a lookup $f$ such that
$$
 \forall^{U} i,\quad \mathrm{ok}(i,j)\ \Longrightarrow\
 \forall q\in Q,\quad f.\mathrm{block}(q,i)=T.\mathrm{block}(q,i).
$$
Here $j$ is the rotation and $T$ is the corresponding raw trial. The two results have exactly the parameters required for [Both and Addresses](../SectionConjecture/LogBound/OperandTests/Phase.lean). This choice of addresses can be made for all requests and tests at this stage. The [ordered pair](../SectionConjecture/LogBound/OperandTests/Register.lean) has weight $W$ on the entire mesh by construction. The two trials need not coincide with one another.

### After choosing the units

Take any tuple satisfying *Chosen*. Its first condition gives $\forall^U i,\ \mathrm{ok}(i,j)$. Intersect with the two tails above. Thus the original and new blocks agree eventually for both orders and all thresholds. If the success set does not belong to $U$, there is no chosen tuple and this step has no instances.

For a single order and threshold, let $b$ and $b'$ denote the two block sequences. Here is the transport of every field of [ValuedWindow.Rows](../SectionConjecture/LogBound/ValuedWindow/Joint.lean) under $b=^U b'$.

| Field | Justification |
| --- | --- |
| *actual*, *receiver* | Keep the actual values, receiver readings and their sampling witnesses unchanged. |
| *source* | Keep each relabelling and its filter limit. Intersect its [two eventual equalities](../SectionConjecture/LogBound/WindowPrice/Samples.lean) with the equality of blocks. |
| *ordinary*, *negative* | On the intersection with the tail in [Signed.Matched](../SectionConjecture/LogBound/Signed/Hub.lean), take the same hub row. Its supremum agrees with the new best value and the selected unit gives the same actual value. |
| *upper* | Restrict the one-sided H inequality to the intersection. It remains an inequality. |
| *finite*, *infinite* | Keep the two bounds in [Limited](../SectionConjecture/LogBound/ValuedWindow/Limits.lean), which are only eventual bounds. |

Consequently the [operand programs](../SectionConjecture/LogBound/OperandTests/Programs.lean) keep their terms, sizes, unstruck readings, weights and tail bounds. Use the preceding transport for *direct* and *inverse*. The two spaces of operands are computed from those same readings and scales. Thus the geometric points, measured transport, repetitions, targets and mean square estimates are unchanged, with only proof fields or the equality of the sizes to transport. Apply [measured](../SectionConjecture/LogBound/RecoveredTables/Measured.lean) to those data. This argument precedes averaging and preserves pointwise identities.

There is no claim that two keys with the same block have the same gate construction. In a proof starting from a particular recipe one must still establish that its **own** blocks are paid and that its own programs give the geometric estimates. Two different entries with identical readings show why equality of observations cannot recover a particular recipe in the other direction. In a finite check with two distinct keys for each block, either key gave the same observed array in 57,600 comparisons over the nonempty success subsets of six indices, arities and mesh sizes one through five, and both orders. The argument above allows the keys to coincide or differ at any subset of indices.

## 13. Does one score grid work for all retained exponents?

[Trperiod 972–979](../manuscript/trperiod.tex) uses retained rational exponents at the integer scale $K$. Write $a=u/v$ with $u\ge0$, $v\ge1$ and $v$ dividing the exponent $D$ in $K=L^D$. Then $K^a=L^{uD/v}$ is an integer. In the current [rounding](../SectionConjecture/LogBound/Scales/Rounding.lean), $D$ is the factorial of the depth. The lemma *Rounded.integral* gives this for every $v$ at most that depth, which suffices for the [retained grid](../SectionConjecture/LogBound/Active/Retained.lean). More generally the same arithmetic applies to all divisors of $D$. Work at $K\ge2$.

At the stage of [ListData.params](../SectionConjecture/LogBound/TorusLevels/Data.lean) take a finite list of the required weights $w=K^a$. These can be supplied before choosing the cloud index. Use the corresponding weight for both signs of a common test and for the internal test associated with that arc exponent. A [parameter](../SectionConjecture/LogBound/RowLaws/Parameters.lean) by itself only asserts positivity, so integrality is a choice in the construction. This weight scales the local price. It is distinct from the restoring factor $W$ of §12.

For positive signal $R$, positive allowance parameter $e_0$ and cutoff $M\ge1$, choose $r\in\mathbb Q$ by density so that
$$
 \frac{e_0}{2(1+M)}<h=\frac{r\log p}{R}<\frac{e_0}{1+M}.
$$
For every such $w$ the same step satisfies $Rh=(r/w)w\log p$ with $r/w\in\mathbb Q$. All multiples of the step satisfy the same requirement. Moreover $\lfloor M/h\rfloor+1\le 2M(1+M)/e_0+1$, independent of $R$ and $K$. This accounts for the strike on the score grid. The other column scores still require the grid choices in §§3–4. If two weights have irrational ratio, their rational lines meet only at zero, so positivity alone cannot justify a common nonzero step. The separate [square cloud index condition](../SectionConjecture/LogBound/RowExtension/Squares.lean) addresses the evaluation of rounded scores. It plays no role in this rationality argument.

## 14. Can the scalar seeds be fixed before the accuracy?

[Statement 9 and the order summary](../manuscript/Addendum-Sections-covers-and-abelian-logarithms.tex) (471–476, 927–935) choose the finite expressions and slot counts after the reading time $t$ and accuracy $\tau_0$. The proof of [Lemma 21.1](../manuscript/pojoin.tex) (58–77, 91–114) even allows unboundedly many uses of an inner computation as the accuracy increases. The question is whether a fixed bound on the number of scalar seed gates **at a single leaf** would require a different order.

**Answer.** For the preparations used here one can take the number of scalar block occurrences in the original direct sum, counting multiplicity. This bounds the length of the list of gates evaluated together at a leaf. There is no such conclusion about the number of leaves or ancillary slots.

### Which data precede the reading time?

* [Trmark 7–31 and 52–63](../manuscript/trmark.tex) fixes the moving system before the central maps and the scalar system $B_1\oplus B$. Count the copies on both sides of the scalar inclusion, including both output blocks and the equation inputs. Count repeated uses in the fixed algebraic presentation separately. The two systems have finite presentations once the parameters and the degree cutoffs are fixed. One can take the larger count for two different presentations.
* [Fxstart 10–45](../manuscript/fxstart.tex) assigns to each scalar line its index $a=D_0+j$ or $j$. Index zero uses the unit. A positive index uses the Legendre block $\operatorname{Sym}^{2a}H^1(a)$ at the prescribed section. This is one variation for the line. The [change of marker](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L8412-L8420) translates its band and relabels the digits. It adds no variation.
* [Trmark 95–110 and 163–204](../manuscript/trmark.tex) chooses paths and their vertices on the fixed spread. The [paths for a block](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L7143-L7182) come from a spanning list of translates of the auxiliary vectors. One can include the outward and return paths of all vectors for that block in its route. For the constant variations make this finite choice over a point as in [S, realization by finite expressions](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L8422-L8458). One common field for their algebraic data suffices. Labels, shears on strings, level frames, cusp root orders and mode sizes are still allowed to vary. The root orders have one common multiple at each scale by [fxstart 47–77](../manuscript/fxstart.tex).
* The preimage bands, lattice types and their fixed width bounds are discussed in [the band calculation](Proof-Bands.md#6-a-necessary-width-test-for-the-central-flags). The temperature interval, the precision of the finite means and the extension factor for recovery are chosen later by Lemma 21.1, in the order of [trchoice 378–402](../manuscript/trchoice.tex). A digit band and a temperature interval play different roles here.

### Counting simultaneous uses

Give each occurrence of a scalar block in the original presentation its own name. A template needs no name. A transported seed uses its own name once. In the [recovery step](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L8456-L8479) one endpoint is the transported reading and the other is an extended template. Both endpoints therefore use at most one name in any leaf.

For an expression $E$, let $b(E)$ bound the number of named factors along one branch after distributing products. For a permutation $P$, interpolation parameter $u$ and independent tensor factors use

$$
b(PE)=b(E),\qquad
b([E,F]_u)=\max\{b(E),b(F)\},\qquad
b(E\otimes F)=b(E)+b(F).
$$

These rules follow by induction from [arrayrot 21–29](../manuscript/arrayrot.tex). At an interpolation one chooses a leaf of one child. At a product one chooses a leaf of each. The same name may appear in different alternatives. The only point requiring care is whether a preparation itself tensors several copies of one named input.

1. In [M, residue preparation](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L6929-L6975) heating and cooling interpolate with a known reading and retain the ancillary templates. In [removing one factor](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L6604-L6615), each of $m$ placements uses one copy of the input and fills all other positions with cold anchors. Each placement thus has bound $b(E)$. Taking the inductive mean with fractions $1/j$ preserves the bound by the maximum rule. This argument uses just the instructions, so it also applies to the approximation before comparing it with the ideal split state. It iterates through the restriction and quotient.
2. The direct sum tensors the prescribed factors. Their bounds add. The [placement of centered ancillary templates](../manuscript/trwindow.tex) (149–160) again takes a mean over alternatives. [Common wire preparation](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L7065-L7089) extends each gate by identities, pads with wires and origins, and averages placements once more. The new factors have no seed cost in this count.
3. The moving and scalar expressions use [one Fourier index](../manuscript/trcal.tex) (397–410). For a fixed leaf the gates on its factors all use the same angle. The direct sum over sample indices does not form a tensor of independent copies. The argument stops at the leaf. It makes no bound of this size on products of entries or inverses later in the volume calculation.

For example, placing the first recovered line in $m$ ways and the second in $n$ ways gives $mn$ pairs of placements after distribution. At most two transported scalar factors occur at each leaf. The sum of the recovery error bounds can still depend on all the occurrences. This is why the choice of $Z$ in Lemma 21.1 follows the choice of the means.

### Scope for the Lean construction

In the [examined proposal](https://github.com/AnabLab/section-conjecture/blob/2491e66a17a1fd9052003b542a93914992a4852c/SectionConjecture/LogBound/TorusSelection/CoveredRows.lean#L349-L353), `G.nT` bounds `tb.length` in one `PointGate`. The argument gives this bound for the described realization. The [seed families](https://github.com/AnabLab/section-conjecture/blob/2491e66a17a1fd9052003b542a93914992a4852c/SectionConjecture/LogBound/TorusSelection/CoveredRows.lean#L76-L123) can have fixed geometric routes with different instances of `SeedAt` on different occurrences. A bound on the total number of such instances before fixing the accuracy would require another argument.

There is a separate issue in [the proposed leaf constructor](https://github.com/AnabLab/section-conjecture/blob/2491e66a17a1fd9052003b542a93914992a4852c/SectionConjecture/LogBound/TorusSelection/CoveredRows.lean#L423-L436). It uses exactly one [moving loop](../SectionConjecture/LogBound/MovingGates/Route.lean) with a doubled mode register. The direct sum in trmark 7–11 specifies a state. It gives no identity compressing a tensor of several such operators into one loop. Also, a branch can select the template endpoint of a recovery. A construction accommodating both cases can take finite products, including the empty product, of the actual moving operators on their separate registers. Rename to the common axes, combine the factors by [Stored.kron](../SectionConjecture/LogBound/FullRows/Combine.lean) and apply [leafGate](../SectionConjecture/LogBound/FullRows/Leaf.lean) once. This still requires the actual register identifications, evaluation and cost bounds, with the same choices on the matching rows. The count above proves none of those identities.
