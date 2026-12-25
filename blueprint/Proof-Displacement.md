# Which series give the displacement at a marked lift?

[All mathematical checks](ProofChecks.md) · [Arc](Proof-ArcFlags.md) · [Full marking fibres](Proof-MarkedFibres.md) · [Receiver specialization](Proof-InternalSpecialization.md)

25 December 2026 · §§13, 20 and 23 · trperiod 768–855 and 972–1009, trmark 95–150 and 224–267, trradius 315–342 and 363–390, trchoice 33–60

**Result.** The prescribed argument determines a unique formal expansion through each lift. At the receiving place one can give the time variable slope zero even with the discount required in *Subst.Fits*. Both conclusions use the actual chart and the specified displacement. A condition on the constant terms alone would admit the constant map. The paper specifies the full displacement in trperiod 981–997.

## 1. Fix the arguments first

Let $A$ have dimension $g$, let $B'=A^\natural$ with projection $\pi$, and let $l$ be the chosen section through zero. Write $W^0\to A^0$ for the pullback of $U'\to U$ by $q\mapsto T+l(q)$. Use all its components. At zero take an étale parameter on $A$ with inverse $\xi_A$ sending zero to zero. In the two calculations the arguments on $A$ are
$$
 x_b=Q_\varpi+\xi_A(\Delta),\qquad
 x_a=Q_a(t,\mathbf e)+\xi_A(\Delta).
$$
Here $Q_a$ is recovered by the designated étale inverse from the **group** coordinates of the truncated arc plus the corresponding errors. At zero parameters $Q_a(0,0)=0$. The remaining perturbed scalar inputs need not form a point of $A$. None is used to enforce an extra equation in this inverse.

The image on $B'$ in either case is $P_e=T+l(x_e)$. Evaluate the scalar $y'$ entries on exactly $P_e$. The other scalar inputs keep their prescribed common or arc values. The variables $\Delta$ enter this evaluation without becoming variables of the scalar jet ring. A useful check is
$$
 \pi(P_e)=\pi(T)+x_e .
$$
The derivative in $\Delta$ has rank $g$, since translation is an isomorphism and $\xi_A$ is an étale inverse. For $g>0$ a constant lift with the right value at zero cannot work. This also detects using only the truncated $y'$ entries where the moving point is required.

## 2. Characterize the series by their pullbacks

Work after choosing the embedding of the algebraic constants. Let $D$ be the formal power series ring over $\overline{\mathbb Q}$ on $\Delta$ in the common case and on $(t,\mathbf e,\Delta)$ in the arc case, with maximal ideal $\mathfrak m$. The chart inverse, the group operations, the section and the given truncations define the argument over $D$. The denominators of regular formulas in a neighbourhood of its centre map to units since their constant terms are nonzero.

For a lift $\chi$ of the centre to $U'$, the base change of $U'\to U$ along $P_e$ is finite étale over $D$. The point $\chi$ in its closed fibre lifts uniquely along
$$
 D/\mathfrak m^{n+1}\longrightarrow D/\mathfrak m^n\quad(n\ge 1)
$$
by formal étaleness, since the kernel has square zero. The lifts are compatible by uniqueness. Passing to the inverse limit gives a unique ring map on the affine chart. The point of $W^0$ gives the same construction by the pullback property.

Here is a coordinate test for the required map $\Xi$. Take generators on a chart of $A$ around $\pi(P_e(0))$ and use a section there to trivialize the vector kernel of $B'$. Let $\beta_c$ denote the pullbacks to $U'$ of the resulting chart generators and vector coordinates. Require the chosen map on constants, reduction to $\chi$, and the identities
$$
 \Xi(\beta_c)=\operatorname{coord}_c(P_e)\quad\text{for every }c .
$$
The generators determine the chart map. The vector coordinates then determine the point of the extension, and the inverted functions have forced images. The test needs the stated chart of the actual cover. Functions on a different algebra having the same values at the centre do not determine a lift of this cover.

Adjoin the independent parameter $\sigma$ with its own image $\sigma$. In [adapted coordinates](../SectionConjecture/LogBound/MarkedCharts/Coords.lean) the zeroth coordinate is $\sigma$ and the remaining $u_j$ come from $U'$. For the latter put
$$
 U_j=\Xi(u_j)-\chi(u_j).
$$
The expansion of a base function is its Taylor series at $\chi$ evaluated at these increments and the independent $\sigma$. The two maps agree modulo the parameter ideal and on the étale coordinates. Apply the same uniqueness argument to this étale coordinate map. The proof of *isTaylor_unique* uses precisely the required separatedness. This identifies the substitution into [baseSeries](../SectionConjecture/LogBound/MarkedCharts/Mixed.lean).

Use ordinary power series for this step. When the target axes take root arguments, first pull the series back along the power maps of §9. Then include them in the series with integral exponents by *sew*. Equivalently require nonnegative support on the image of the base ring. In the full Laurent ring the constant coefficient of a product need not be the product of the two constant coefficients, as $X X^{-1}=1$ shows. The possible pole belongs to a later frame function in the cusp variable.

In [Subst](../SectionConjecture/LogBound/MovingGates/Substitute.lean) keep the cusp root and $\sigma$ distinct and unmoved. Move the other chart coordinates. The $U_j$ have zero constant terms and are supported on the new variables alone, so in total new degree $n$ at most $n$ factors of moved coordinates can contribute. Their old root orders are one by [rootOrders](../SectionConjecture/LogBound/MovingGates/Price.lean). The frame evaluations and the algebraic arguments of the scalar transports must use these same choices across occurrences.

This description also fixes the order in which the scalar variables can be chosen. Take the [torus functions](../SectionConjecture/LogBound/TorusCharts/Values.lean) to be $y'\circ(T+l)$ on a principal neighbourhood of zero inside the chosen origin chart. The neighbourhood exists since the functions are regular and invertible there. A polynomial presentation exists by *Values.presentation* on the already chosen generators. The conclusion of [jointInputs](../SectionConjecture/LogBound/JointInputs/Existence.lean) permits choosing these functions, then a presentation of them, then the bands, all before the measurement time and tolerance. In [the proof of inputs](../SectionConjecture/LogBound/TorusSelection/Inputs.lean) the last two lines need just one presentation with *Nearby* for all such times and tolerances. This gives a direct route to the conclusion if a construction supplies only that presentation. For the stronger statement *Realizations* the bands have to work for every presentation. See [the separate argument for uniform bands](Proof-Bands.md).

## 3. Why a zero time slope still pays for the substitution

Fix a receiving place over the specified local field. The cost of replacing a coordinate of old slope $r\ge0$ in [Subst.Fits](../SectionConjecture/LogBound/MovingGates/Substituted.lean) is a coefficient bound with offset $-r$. A mere bound by one on the coefficients of $U_j$ would be insufficient if $r>0$.

At the lifts of $T$ bound all the old slopes by one constant $r_0$ before choosing the initial multiple. In trmark 240–254 and trradius 315–325 the extra binary levels cost zero in log radius at an odd prime. More explicitly, in [lit_route](../SectionConjecture/LogBound/MovingGates/Lit.lean) the chart functions, centres, nonzero separations and path polynomials here are fixed in finite lists. The group orders are a fixed bottom order times powers of two by [card_eq_mul_two_pow](../SectionConjecture/LogBound/MarkedCharts/MixedChart.lean). Take a common cusp root order given by a fixed multiple times a power of two. The valuations of the group and root orders therefore stay bounded. An arbitrary extra factor of unbounded $p$-valuation in the root order would spoil this argument.

For each lift through $T$, compose the fixed local inverse, translation by the displacement, section, finite étale lift and a coordinate $u_j$, and subtract its value at zero. In the designated group increments $Y$ and $\Delta$ this gives a convergent series $f_j(Y,\Delta)$ with zero constant term. There is a constant $C\ge0$ such that coefficients in total degree $l\ge1$ have norm at most $\exp(Cl)$. Indeed bound the coefficients after restriction to a smaller polydisk and absorb the fixed prefactor into $C$ using $l\ge1$. The list is finite and independent of the later truncation and marking level.

Now substitute $Y=b_k(t)+\mathbf e_{\rm grp}$. Here $b_k$ is the designated part of the truncated arc with its constant term subtracted. By trperiod 814–846 increase $c_1$ before fixing $M_0$ so every coefficient of $b_k$ has norm at most $\exp(-C-r_0)$, uniformly in $k$. Truncation preserves this estimate. The later choice of $M_0$ makes the required divided point small enough for that $c_1$ and the fixed jet order. Give time slope zero and the error and displacement variables slopes $C+r_0$ in their original, unrooted coordinates. Each input factor then has weighted coefficient norm at most $\exp(-C-r_0)$. In a term of total degree $l$ the weighted bound becomes
$$
 \exp(Cl)\exp\big(-l(C+r_0)\big)
       =\exp(-lr_0)\le\exp(-r).
$$
Each coefficient is a finite sum because the inputs have zero constant terms. The ultrametric inequality retains this bound with no combinatorial cost. This proves the required offset at this place. In root variables take the corresponding powers, so the weighted depth uses exponent divided by root order. The old pole variable is still the cusp root. A uniform increase of every new slope to pay for the substitution would lose the zero time slope.

## 4. The remaining places and the sum at infinity

For the other places use the following elementary majorant. It also works on the common list, now expanding at a lift of $T+l(Q_\varpi)$ in $\Delta$ alone. Write $d'$ for the number of input variables for a local coordinate function. Bound its coefficients in total degree $l>0$ by $\exp(C_v l)$ and those of each input series in total degree $j>0$ by $\exp(b_v j)$, with $C_v,b_v\ge0$.

At a finite place, giving each new argument slope $b_v+C_v+r$ makes every input coefficient after weighting at most $\exp(-C_v-r)$. This uses $j\ge1$. Multiplication and the ultrametric inequality give the bound of §3. At the distinguished place use §3 itself, keeping time slope zero.

At infinity let $D'$ be the number of new variables and add a fixed amount $a>0$ to these slopes. In weighted absolute coefficient sum, each input now costs at most
$$
 e^{-C_v-r}\left((1-e^{-a})^{-D'}-1\right).
$$
Indeed for every nonzero multi-index retain the factor $e^{-a j}$ and sum the product geometric series. Take $a$ large enough that the parentheses are at most $1/(2\max(1,d'))$. There are at most $(d')^l$ monomials of degree $l$ for $l\ge1$. Consequently the weighted absolute coefficient sum after composition is at most
$$
 \sum_{l\ge1} 2^{-l} e^{-rl}\le e^{-r}.
$$
This is the sum required by [Bulk](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/VolumeComparison/Puiseux/Growth.lean#L93). If there are no inputs the increment is zero. Only the new slopes changed, so the kept variables retain their original costs. Enlarge the main bound in [Ink](../SectionConjecture/LogBound/MovingGates/Meter.lean) to dominate the new slopes. It need not equal each of them.

Here is why the majorants have the required height dependence. Use fixed affine equations for the finitely many étale charts, including open conditions as equations for inverse units. Work in a simple implicit presentation, translate by the centre, and multiply the equations by the inverse Jacobian in the unknowns. The resulting recursion has no constant term or pure linear term in the unknowns, apart from the isolated variable on the left. Its coefficients and those of the output functions form a fixed finite list of rational expressions in the centre, including the nonzero inverse determinants. After adjoining any needed output variables, let $L_v\ge1$ bound the absolute values of the recursion coefficients. At finite places a coefficient of total input degree $n\ge1$ is bounded by $L_v^{2n-1}$. In a term with input degree $i$ and $j$ factors of the unknowns of degrees $n_s\ge1$, the exponent is at most
$$
 1+\sum_s(2n_s-1)=1+2(n-i)-j\le 2n-1,
$$
since $2i+j\ge2$. Each $n_s<n$ in such a term. At infinity rescale inputs by $L_v^{-2}$ and unknowns by $L_v^{-1}$. The rescaled recursion coefficients are bounded by one by the same inequality. Majorize by the scalar implicit equation obtained by replacing each input by one variable, every unknown by a single unknown, every coefficient by one and summing over the fixed term lists. Its derivative in the unknown on the right is zero at the origin. The analytic implicit function theorem and Cauchy's estimate give a fixed exponential bound, also after taking all conjugates. Undoing the rescaling proves that one can take $C_v=2\log L_v+O(1)\mathbf1_{v\mid\infty}$.

Take $L_v$ to be the maximum of one and the finitely many coefficient norms. The weighted sum of $\log L_v$ is at most the sum of the heights of those expressions. Each time a denominator is needed, its inverse has the same height. Thus for the common list the cost is $O(1+h(\text{centre}))$ by fixed-degree height inequalities. Use trchoice 47–52 for the finite cover estimate. The input variables there are simply $\Delta$ after including its fixed inverse chart in the recursion. For the arc the centres of these fixed maps are the lifts through $T$, so the cost is fixed. The designated input polynomial satisfies $\sum_v n_v b_v=O((1+\log k)^2)$ by the finite-place bound in trperiod 940–947 and the fixed complex disks for the digit construction in trperiod 829–845. Taking maxima over a fixed finite number of chart data changes only fixed constants. The growing number of level markings never enters this coefficient recursion. Their prices come from the uniform bounds of [the marked fibre argument](Proof-MarkedFibres.md). This gives the slope orders of trchoice 42–60 used in [the row estimates](Proof-RowEstimates.md).

## 5. Specialization and the quantifiers

At $t_*=\theta$ the tail and the error bound of trperiod 999–1009 give actual errors for which the designated coordinates are those of $Q_\varpi$. Both points lie in the same inverse chart, so $Q_a(t_*,\mathbf e_*)=Q_\varpi$. Time is strictly inside the disk because $|\theta|_p<1$, and the available error precision exceeds the charged error depth. This is convergent evaluation. The formal construction in §2 did not set a formal variable to a nonzero constant.

Fix the embedding realizing the record. In the split charts of trmark 257–267 and trradius 363–390 the common and specialized arc arguments now agree on the entire remaining polydisk. Each split sheet is identified once. Continuation therefore gives a bijection of the full lifts and joint vertex markings independent of the tuple in that domain, including the displacement, the independent parameter and the chosen cusp root. Keep the window index. The bijection may change with the embedding. To quantify over a family of rounded radii, the same split charts must contain every permitted tuple. See [the passage to the generic phase](Proof-InternalSpecialization.md#6-from-the-actual-units-to-the-generic-phase).

**Remaining construction.** A formalization must exhibit the actual cover and section, the arc and its designated inverse, the chart generators and their pullback identities, the uniform disk estimates and the common root conventions. The existence of a map with prescribed constant terms or a numerical equality of two prices supplies none of these by itself.

## 6. Testing the two coordinate maps over rings

Here is a way to express the test in §2 with the objects used for the algebraic centres. It also specifies two checks that can be missed if one only looks at the values on field points.

**Fix the inverse.** The normalized generators in [Setup](../SectionConjecture/LogBound/TorusSelection/Setup.lean) have value one at the origin. Their differentials span the cotangent space there, since they generate the affine algebra. Choose $g$ of them, say $u_i$, whose differentials are a basis. Smoothness makes the map with coordinates $u_i-1$ étale near zero. These generators occur in the first summand of [Tuple.entries](../SectionConjecture/LogBound/Division/Tuple.lean). One can designate those group entries when making the choice in trperiod 981–992. If another inverse has already been fixed, use its actual parameters throughout.

For this choice the map for $\xi_A$ on the origin chart $O$ has origin residue and sends $u_i$ to $1+\Delta_i$. The map for $Q_a$ has origin residue and sends $u_i$ to the corresponding designated entry of $x^\circ_{\le k^2}(t)+\mathbf e$. The two requirements determine each map by the lifting argument of §2. In particular it is the increments $u_i-1$ whose images have zero constant term. Prescribing the residue and the derivative would still allow replacing $\Delta_1$ by $\Delta_1+\Delta_1^2$ when $g>0$. This changes the answer already modulo third powers of the maximal ideal, and translation on $A$ cannot cancel the difference.

Write $[x]$ for the group point given by a chart map $x$ into $D$. Use the image of [the chart point](../SectionConjecture/LogBound/Extension/Regular.lean) under $x$, as in *Tuple* and *Maps* in the file above. Let $q$ be the designated map for $Q_a$ or the constant extension of the map used by [sectionValue](../SectionConjecture/LogBound/PathReadings/Packet.lean). Require
$$
 [x_e]=[q]+[\xi_A].
$$
The right side factors through $O$ because its closed point does and $D$ is local. Indeed every open subset of $\operatorname{Spec}D$ containing the closed point is the whole spectrum. The factorization is unique since an open immersion is a monomorphism.

**Recover the vector coordinates.** Let $C$ be the affine chart at the projected centre in §2, $s$ its section of the extension, and $\mathcal B$ the point functor of the extension. The definitions [Chart.point](../SectionConjecture/AbelianVarieties/Points.lean) and [Section.values](../SectionConjecture/LogBound/Extension/Sections.lean) use a field as target. The following equation uses only the ring operations of *Family*. Take $P_e=T_D+\mathcal B(x_e)(l)$ and require $x_C:C.R\to D$ over the ground field and $z\in D^g$ satisfying
$$
 \mathcal B(x_C)(s)+\iota_D(z)=P_e.
$$
Use $x_C$ on the chosen generators and $z$ on the vector summand of the pullback test. Projection forces $[x_C]=\pi(P_e)$, which lies in $C$ by the same local argument. Injectivity of this chart map follows as in [Infinitesimal.injective](../SectionConjecture/LogBound/Division/Multiplication.lean). Subtracting the section gives an element of the kernel, so *Family.kernel* supplies $z$ and *Family.injective* gives uniqueness. Applying any change of algebra to the equation preserves it by *Family.comp* and *Family.vector*. At a field point *Section.read* identifies the transported $z$ with the existing coordinate function. This proves compatibility even before evaluating at a centre.

**Identify the scalar functions once.** Shrink the principal neighbourhood of zero in §2 so that the projection of the translated section lies in $C$ and its image lies in the open where $y'$ and the inverses are regular. Over the localization at its defining function use the universal chart map in place of $x_e$. The open conditions now hold by construction. Use the preceding equation to compute the pullbacks of the actual $y'$ functions, and require these units to be [Values.coord](../SectionConjecture/LogBound/TorusCharts/Values.lean). Any chart map at which the denominator is a unit then gives precisely these functions by the localization property and [Presentation.transport](../SectionConjecture/LogBound/TorusCharts/Slots.lean). At the two formal arguments the unit test reduces to the constant term, using *Values.regular* at zero and [marked_unit](../SectionConjecture/LogBound/TorusCharts/Marked.lean) at the common centre under its disk hypotheses.

Apply *Presentation.solves* to $x_e$ to compute these entries. Only the $y'$ entries are inserted from that computation. Applying the graph equations to the entire scalar tuple with independently perturbed inputs would impose an extra condition absent from trperiod 993–997. The universal equation controls the restriction to the section. It does not recover transverse jets of the independent $y'$ variables. Those still use the original chart of $B'$.

This supplies explicit conditions for the construction. The identities still have to be exhibited for the chosen cover, generators, gate inputs and convergent specializations. The homomorphisms out of the localization used here exist by the unit test. They do not provide evaluation of arbitrary formal series at nonzero constants.

## 7. Do all the marked centres lie in the open?

[Trmark 118–151](../manuscript/trmark.tex) requires all algebraic lifts before restricting to a good event at infinity. A bound on the probability of that event would give no such conclusion. The assertion follows instead from the disk at the finite place, even though the embedding witnessing it can vary with the label.

Choose the common principal open of §6. Write $a$ for its defining function on the chart of $A$, with $a(0)\ne0$. Include $a$ among the tested functions and choose disk radius less than $|a(0)|_p$. On the disk $|a(Q)-a(0)|_p<|a(0)|_p$ implies $|a(Q)|_p=|a(0)|_p$. The [disk test](../SectionConjecture/LogBound/TorusCharts/Domain.lean) gives this nonvanishing. For each marked centre the [chosen root in the completed disk](../SectionConjecture/LogBound/TorusCharts/Marked.lean) gives a field embedding witnessing it. If the algebraic value were zero its image would be zero. Hence the value is a unit in the algebraic field, and remains one under **every** subsequent embedding.

Now apply the universal identity of §6. Write $P=T+l(Q)$ as the value of the section of the chart plus the vector $z$. The [section identities](../SectionConjecture/LogBound/Extension/Sections.lean) recover the base point by projection and $z$ by *Section.read*. Thus the open test used in counting lifts is on the actual coordinates of $P$. At $Q=0$ the normalized section vanishes and this recovers $T$. For the finite étale model of fixed degree $d$, base change to either geometric point gives a product of $d$ copies of the algebraically closed field. The $d$ projections are exactly the maps of the fibre algebra into that field. To count them as ring maps from the model, fix the embedding of its field of definition and the images of the chosen generators, and impose $\sigma=0$ on the transverse model. This counts all components once. The degree assertion uses the actual finite étale model over the open. It would not follow just from the existence of a set of maps of given cardinality at one centre.

In parallel the [local tuple](../SectionConjecture/LogBound/TorusCharts/Local.lean) uses the [root of the prescribed multiple](../SectionConjecture/LogBound/SmallDivision/Roots.lean). The [nested disk identity](../SectionConjecture/LogBound/SpecializedProjection/Completion.lean) identifies its completion by injectivity of the division map on the larger disk. Keep that same tuple as the jet target at $\theta$ in the arc construction. Nonvanishing for both tuples does not equate them. The errors in §5 supply the exact correction on the matched branch.

## 8. Which column of the exponent vector does Fourier sampling read?

[Trwindow 209–222](../manuscript/trwindow.tex) rotates $\sigma$, so a term $\sigma^\ell$ must shift the sample index by $\ell$. [Arrayrot 21–41](../manuscript/arrayrot.tex) uses one sample register for the whole leaf and a common root cover for the cusp. The following checks the identity through the two maps of variables in §2.

Write $c$ for the cusp root axis and $s$ for the unramified coordinate $\sigma$. In the [original root orders](../SectionConjecture/LogBound/MovingGates/Price.lean) these are respectively *none* and *some 0*. Let $\iota$ be the renaming on kept axes of the [substitution](../SectionConjecture/LogBound/MovingGates/Substitute.lean), $\psi_M$ the embedding of its target variables into the row variables and $\psi_S$ the embedding of the seed axis. Use
$$
 j_s=\psi_M(\iota(s)),\qquad
 j_c=\psi_M(\iota(c))=\psi_S(*).
$$
Injectivity on kept axes gives $j_s\ne j_c$. The [root order condition](../SectionConjecture/LogBound/MovingGates/Substituted.lean) followed by the order condition for [the sampled operator](../SectionConjecture/LogBound/FullRows/Leaf.lean) gives order one at $j_s$ and the prescribed common cusp order $d$ at $j_c$. The displacement and arc error series are supported on the new axes, disjoint from both kept axes.

Consider one contributing moving monomial with exponents $\ell,r$ on $s,c$, and a seed term with exponent $q$ on the cusp root. Substitution leaves $\ell,r$ unchanged since every term introduced at a moved coordinate is supported away from those two axes. The [renaming formula](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/VolumeComparison/Puiseux/Rename.lean#L59-L84) pads by zeros. Multiplication in a tensor entry adds the exponent vectors. Hence the exponent at $j_s$ is $\ell$ and at $j_c$ is $r+q$. Every summand contributing to that coefficient has the same two resulting exponents. By [the Fourier coefficient identity](../SectionConjecture/LogBound/FourierPump/Pump.lean) and [the sign of the shift](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/FourierGates/FourierAction.lean#L37-L47), the action sends sample column $h$ to row $h+\ell$ modulo $N_*$ and multiplies branch $b$ by $\zeta_d^{b(r+q)}$. Negative cusp exponents are allowed. The formula uses the same sample and branch for both factors and holds before specialization.

**Failure test.** A field declaring only $j_s\ne j_c$ and the cusp identification still allows $j_s$ to name an unused variable. For the scalar coefficient $\sigma$ with $N_*=2$ this would produce the identity shift in place of the transposition. Even agreement of root orders cannot distinguish two unramified variables. To check the coordinate bookkeeping, permute the four axes for the cusp, sampling, a new variable and an unused variable. Take $N_*=2,4,8$, $d=1,2,4$, $0\le\ell\le4$, $-2\le r,q\le2$ and all column and branch indices. All 294,000 cases give the indicated shift and phase exponent modulo $d$. Reading the unused variable changes the shift in 201,600 cases. The argument above applies to all orders.

Use the two displayed identifications on both lists. The comparison of unspecialized axes at the receiver must carry each of these named axes to its counterpart. Transporting their numerical depths alone would not identify the cyclic shifts.

## 9. Which argument does the arc polynomial read?

**The paper.** In [trperiod 848–855 and 981–1009](../manuscript/trperiod.tex) the variable $t$ is a coordinate on the base. For a designated entry $j$ let $P_j(T)=\sum_{m=0}^{K^2}a_{jm}T^m$ and let $b_j$ be its value at the common point on the prescribed local sheet. The choice in the text is
$$
 t_*=\theta,\qquad c_j=b_j-P_j(\theta).
$$
Thus $P_j(t_*)+c_j=b_j$, including the constant term. The same identity applies to the other scalar slots supplied by the truncated arc and the relift. Only the designated group entries enter the inverse that defines $Q_a$. On the specified inverse chart, these equalities give $Q_a=Q_\varpi$. They precede addition of the **same** $\xi_A(\Delta)$ on the two sides. This is the reason that [trmark 127–145](../manuscript/trmark.tex) obtains an identity throughout the displacement disk.

**A failure in the proposed formalization.** The review of [the original moving substitution](https://github.com/AnabLab/section-conjecture/blob/2491e66a17a1fd9052003b542a93914992a4852c/SectionConjecture/LogBound/TorusSelection/CoveredRows.lean#L307-L314) by riccardobrasca identified an error in converting this identity to root coordinates. At [the receiver](https://github.com/AnabLab/section-conjecture/blob/2491e66a17a1fd9052003b542a93914992a4852c/SectionConjecture/LogBound/TorusSelection/CoveredRows.lean#L739-L772) the actual tuple contains $u,v_j$ with $u^{e_t}=\theta_p$ and $v_j^{e_j}=c_j$. Here $\theta_p$ and the coefficients denote the images under the specified embedding. The [computed correction](https://github.com/AnabLab/section-conjecture/blob/2491e66a17a1fd9052003b542a93914992a4852c/SectionConjecture/LogBound/TorusSelection/Covered.lean#L305-L318) uses that embedding on the ground field. In the proposed formula a linear time term evaluates to $u$. For $P_j(T)=1+T$, $e_j=1$, the discrepancy is $u-\theta_p$. It cannot vanish for $0<|\theta_p|_p<1$ and $e_t>1$, since $|u|_p=|\theta_p|_p^{1/e_t}>|\theta_p|_p$. The [ordinary time step](https://github.com/AnabLab/section-conjecture/blob/2491e66a17a1fd9052003b542a93914992a4852c/SectionConjecture/LogBound/TorusSelection/LastGates.lean#L322-L336) requires $e_t=2^b k_t$ with $k_t>0$ on the arc. Taking $e_t=1$ would therefore fail for every positive band length $b$. A constant polynomial and a nonzero error of norm less than one give the independent error-axis test when $e_j>1$. These examples refute the substitution rule as a general derivation. They do not prove that every possible choice of the other data violates the proposed existential goal.

**Correct conversion.** First construct the maps of §2 in ordinary parameters. Pull back to the root variables by $T\mapsto X_t^{e_t}$, $E_j\mapsto X_j^{e_j}$, and $\Delta_i\mapsto X_{\Delta_i}^{e_{\Delta_i}}$. This substitution on power series is well defined because the orders are positive and each replacement has zero constant term. The required entry becomes
$$
 \sum_{m=0}^{K^2} C(a_{jm}) X_t^{e_t m} + X_j^{e_j}.
$$
Use the same variable identification and local orders before and after embedding the axes into the row. By [coeff_sew](../SectionConjecture/LogBound/MarkedCharts/Sew.lean) a natural exponent is included in the integer exponents unchanged. [Renaming](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/VolumeComparison/Puiseux/Rename.lean#L59-L84) puts it on the specified axis. [Absolute convergence and evaluation of single terms](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/VolumeComparison/Puiseux/Basic.lean#L153-L180) give the value
$$
 \sum_m a_{jm}(u^{e_t})^m + v_j^{e_j}=P_j(\theta_p)+c_j=b_j.
$$
The exponents are nonnegative, so zero error is allowed. Any further ring embedding of this finite identity preserves it. For infinite series the convergence on the disk in §§3–5 is still required. The change preserves the weighted depths term by term since $e_i m/e_i=m$. The individual time root for the gate remains $u^{k_t}$, whose $2^b$-th power is $\theta_p$. Replacing that root by the base time would change the gate.

The displacement axes can instead all have order one by explicit choice. [The identifications of the axes](https://github.com/AnabLab/section-conjecture/blob/2491e66a17a1fd9052003b542a93914992a4852c/SectionConjecture/LogBound/TorusSelection/CoveredRows.lean#L359-L391) only specify where the new axes land. The [order condition on moved coordinates](../SectionConjecture/LogBound/MovingGates/Substituted.lean) concerns the **old** coordinates. It does not assign order one to new variables. On the two lists, the argument on a shared displacement axis must map to the same $\Delta_i$ and the scalar $y'$ must be read from this same displaced point. In contrast, §8 already proves that the kept $\sigma$ axis has order one. The cusp remains a root axis for the sheet and seed.

A finite check used $p=3,5,7$, $u=\pm p^d$, $v=\pm p^{2d+1}$, $1\le d\le3$, orders $e_t=1,2,4,6$ and $e_j=1,2,3,4$. The polynomial degrees tested were $0,1,2,3,7$ with constant term one, linear coefficient in $\{-2,0,1\}$ and higher coefficients $m$ or $-m$ with a common sign. All 17,280 evaluations in root coordinates gave the prescribed value. Omitting both powers changed 15,336 values. Correcting only time left 12,960 differences. This checks the conversion independently of any bound on the arc coefficients.
