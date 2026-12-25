# How early can the column counts and the band width be fixed?

[All mathematical checks](ProofChecks.md) · [Arc and flags](Proof-ArcFlags.md) · [Ten rank tests](Proof-RankTable.md) · [Prescribed rows](Proof-PrescribedRows.md)

25 December 2026 · §§12–18, 20, 23 · trperiod 388–462, 645–731, 884–939 and 1233–1260, trrank 14–118 and 249–287, pocode 121–210, 295–309 and 316–350, fxgrid 1–47 and 174–197

**Conclusion.** The choice in the manuscript works at the indicated stage. For a stronger formalization where the shape precedes an arbitrary polynomial presentation, two finite choices need explanation. One can enlarge the equation index set by zero generators, and use a single auxiliary torus coordinate for all algebraic constants. These constructions fix the shape and a sufficient width. They leave the realization of the actual moving diagram and its evaluation laws to be proved.

## 1. The paper's order

First fix the scale ranges, then $R,d$ and the finite diagram producing the relative flags. Fix the open, the torsion point, the charts and the paths. Take the fixed ground field, completion and disk parameters, then the multiple $M_0$. In this order the field for the algebraic coefficients and the list of equations are known when choosing the scalar variables. One can literally take the separate constant slots of trperiod 917–933. The degree of the later splitting field of the markings plays no role in their number.

The affine coordinates are fixed before the dyadic division degree $D$ grows. Doubling multiplies degrees by a bounded constant at each stage. It acts on the logarithmic coefficient bound by $x\mapsto O(1+x)$. The other fixed rational substitutions occur outside this iteration. The map on the Lie variables in the pullback is affine, with denominator depending only on the group point. Hence the total degree and logarithmic coefficient bounds are $O(D^{C_1})$ with $C_1$ chosen before $M_0$, and the degree in the Lie variables is bounded independently of $D$. The latter bound can depend on the fixed model.

Consequently the finite digit calculation below precedes the marker shift. The markers are set before the final enlargement of the band, the depth constants, the grid, replica and sampling. In particular an increase of a fixed depth coefficient $C$ leaves $Ck<k^2$ eventually. No later approximation accuracy changes the orders of the prescribed jets. This is the order of fxgrid 8–47.

**A check on the quantifier for the arc.** In trperiod 468, 616–626, 808–819 and 842–855 the fixed choice is an inverse chart, a place, $\theta$, and a uniform construction. Write $P=[M_0]y$ at the actual local point and $D_k=2^{\lfloor\lambda_0\log_2 k\rfloor}$. The argument of [the interpolation](Proof-ArcFlags.md#why-the-jet-has-length-2r-1) at stage $k$ is the canonical small $Q_k$ with $[D_k]Q_k=P$. The series has constant jet at $\theta$ equal to the data of $Q_k$ through degree $2R-2$. It precedes the choice of $\varpi$ at that stage.

One series for all $k$ would be too strong even at degree zero. With the same place and parameter, its designated group entries at $\theta$ would give the same point $Q$ in the inverse chart. For $D_i\ne D_j$ this forces $[D_i-D_j]Q=0$, hence $P$ is torsion. In particular this cannot implement the prescribed interpolation for a nontorsion local point. The size estimates are uniform because the division is an isometry on the small group and the alphabet of digits is fixed. The digits themselves may change. One can fix the rule assigning a series to a small input point, apply it once per division, then truncate through $\lfloor k^2\rfloor$ and introduce the independent errors. All uses in the same calculation must take the same series before varying the record, lift, order or strike. This distinction concerns the exact jet before truncation.

## 2. A stronger quantifier in the formalization

[The open theorem](../SectionConjecture/LogBound/JointInputs/Existence.lean) chooses the bands before the measurement time and tolerance. In the sufficient condition [Realizations](../SectionConjecture/LogBound/TorusSelection/Inputs.lean), the bands and the torus functions even precede **every** [polynomial presentation](../SectionConjecture/LogBound/TorusCharts/Values.lean) of those functions in the fixed generators. The subsequent [multiple](../SectionConjecture/LogBound/TorusSelection/Nearby.lean) and [model data](../SectionConjecture/LogBound/TorusSelection/Models.lean) vary as well. The distinction is between an exponent valid for every such fixed choice and a threshold valid simultaneously for all choices. Only the former is needed for the width. The threshold for large $k$ can follow the fixed model.

Use [the fixed tower exponent](../SectionConjecture/LogBound/TorusSelection/Setup.lean). In [IntegralRows.order](../SectionConjecture/LogBound/Complexity/Rows.lean) the size constant enters as $(R+C)D^e$. Adding the torus graph [changes the constant while retaining the exponent](../SectionConjecture/LogBound/RationalRows/Bound.lean). The [field for the old list](../SectionConjecture/LogBound/Specialization/Model.lean) is fixed. Once the graph presentation is given, [prepare_list](../SectionConjecture/LogBound/RationalRows/Centres.lean) bounds the coefficients of the extended equations over its compositum with the field of the graph data. An arbitrary certificate of bounds may mention a bigger field. Its extra constants need not be coded as variables.

This order by itself gives no uniform bound on the degree of the number field of an arbitrary graph formula. A separate slot for every member of a later integral basis would therefore require an additional argument.

## 3. One constant coordinate suffices

Reserve one variable $B$ on both lists, distinct from the digit variable. At the stage of the coefficient calculation take a finite number field $F$ containing the required constants, as in trperiod 768–777. Use the fixed equation field and graph formulas above. Include the fields needed for the arc **before** choosing the place and $\theta$. No extension by the later varying marking fields is required.

Choose an integral primitive element $\alpha$ of $F$ by clearing a rational denominator. Put $\beta=1+p\alpha$. This is primitive and a unit at every place over $p$. For each member $e$ of an integral basis of $F$ and an integer $N$ exceeding all required Taylor orders, solve
$$
 b_e(B)\equiv \sigma(e)\pmod{(B-\sigma(\beta))^N}
 \qquad(\sigma:F\hookrightarrow\overline{\mathbb Q}).
$$
The nodes are distinct by primitivity. The Chinese remainder theorem gives a unique solution of degree less than $N[F:\mathbb Q]$. Every automorphism permutes the conditions, so uniqueness gives $b_e\in\mathbb Q[B]$. At $B=\sigma(\beta)$ all positive derivatives of orders below $N$ vanish. The same holds in logarithmic local coordinates because $B-\sigma(\beta)$ has zero constant term there. Products and mixed derivatives of total order below $N$ therefore give the same jets as insertion of the constants. Factorials and the chosen $N$ depend on the prescribed flag orders. This is an assertion about the bounded orders in the **scalar multiplier** prescription. The subsequent Taylor transports use the full resulting functions.

First take rational components in the integral basis as in trperiod 917–920. This keeps the denominator $D_k$ of the two extra truncated series prime to $p$. Perform the insertion at $c=1/D_k$ of pocode 135–142 and then use the $b_e$. Clear their **fixed** denominators in the common multiplier through $D'_k$. Putting those denominators into $D_k$ instead could spoil the unit condition. The common terms still contain neither $c$ nor $w_0$, the added terms still have positive $w_0$-degree and nonnegative time degree, and the input polynomials on the shared slots do not use the new variable. Use the same $B$, expansion, roots and full output on both lists.

The degrees and sizes of the finitely many $b_e$ are constants after the presentation. The logarithms of the absolute values of the nonzero centres at infinity are bounded over this finite list of embeddings. Powers of $B$ add only a fixed multiple of the ramp degree to the exponent bound. Their height cost per ramp degree is fixed, and at $p$ their absolute values are one. The bounded flag orders and the number of logarithm coordinates stay fixed even if the interpolation degree is large.

## 4. An explicit set of columns

Write $h=2\dim A$, let $Y$ be the fixed finite generator set in Setup, and take
$$
 \sigma_0=\mathrm{Slots}(Y,Y,\dim A),\qquad
 \tau=\mathrm{Fin}(h),\qquad \sigma=\sigma_0\sqcup\tau .
$$
Here [Slots](../SectionConjecture/LogBound/Division/Graph.lean) is a disjoint sum. Write $M_i(U)$ for monomials of total degree less than $i$ in $U$. For $i>0$ its cardinality is $\binom{|U|+i-1}{|U|}$. The following choices give the real column types before the two real components are paired.

| Block | Indices |
|---|---|
| Moving | The original wires of $Z_0$ of trmark 7–31, including the factors used in the central maps. Fix the actual finite generating diagram here. |
| Duplicate $D_S$ | [Coeff](../SectionConjecture/LogBound/JointPlan/Centres/Source.lean), equivalently $M_{d+1}(\tau)\times M_R(\tau)$. |
| Equation inputs $I$ | $M_R(\sigma)\times((\mathrm{Fin}(\mathrm{chart.count})\sqcup\sigma_0)\sqcup\tau)$. |
| Constant $C$ | One column. |
| Each of $X,N$ | $M_R(\sigma)$ with the constant deleted, together with the $R-1$ positive powers of time. |
| Each output $O$ | $M_{2R-1}(\sigma\sqcup\{t,B,B_{\rm dig},u,c,w_0\})$. |

The [actual generator list](../SectionConjecture/LogBound/TorusSamples/Test.lean) uses the complement of the free coordinates inside $\sigma_0$. Embed this subset by inclusion, extend by the zero polynomial on missing indices and take all [monomial multiples](../SectionConjecture/LogBound/Equations/Translation.lean). Every new column is zero in the Taylor matrix, at every centre and order. Its arc multiplier and quotient by $(t-\theta)^{2R-1}$ are zero as well. Take no terms for its scalar operation. Every minor involving a new column vanishes. All old minors, their inverses when nonzero, the jet image and the bound on its codimension are unchanged. The evaluation registers still contain the extra inputs with their ordinary input flags. They occur on the long list at **both** centres. Count their lengths in $L_I$ throughout. In trrank 276–285 these change $PI,I,\mathrm{top},G$ equally and cancel in the two differences. The short list has no equation block.

The [shape](../SectionConjecture/LogBound/MarkedWires/Diagonal.lean) groups moving and duplicate into the source. The [extra columns](../SectionConjecture/LogBound/MarkedWires/Columns.lean) are the source and $I$. The shared columns are $C,X,N,O$. This agrees with the indices in [JetData and HodgeData](../SectionConjecture/LogBound/JointPlan/Centres/Hodge.lean). In particular the full set of output variables is retained on the short list, as required by pocode 365–373.

## 5. Why a common exponent works

Use $K_0=\lceil k^{4a_+}\rceil$. By the scale inequalities in trperiod 434–445 and the bounds in pocode 121–193, the shared degrees and log sizes are $O(k^{\tau_1/2})$. The truncated changes have time degree at most $\lfloor k^{1-a_-/2}\rfloor+O_R(1)$ and the denominators have log size at most $k^{1-a_-/2+o(1)}$. The fixed Lie degree in the division estimate changes the constant multiplying the logarithm of the least common multiple. The switch, fixed interpolation and fixed-degree operations preserve loose bounds $k^2$ on degrees and log sizes for sufficiently large $k$. With $v$ fixed variables there are at most $(1+k^2)^v$ collected monomials per polynomial.

By [S] 10585–10598 the digit coefficient for a given integer $a_0$ is at most $K_0^{O(1)}$, with exponent depending only on the base and maximal order. For ramp degree $l\le K_0$ the digit exponent is at most
$$
 C l\big(\log(2+|a_0|)+K_0\log K_0\big).
$$
Thus the number of terms, individual coefficients and exponents are polynomially bounded with powers independent of the later fixed model. Collecting coincident terms costs at most the number of summands. These coarse bounds serve to choose $E$ only. Keep the sharper bounds of pocode 180–205 for convergence and the arithmetic comparison.

Now [S] 8896–8957 uses fixed ranks, fixed index and differentiation ranges, these polynomial powers, endpoint logarithms $O(k^2)$ and arguments of norm at most $1/2$. The last two conditions follow at the endpoints as in fxgrid 52–75 and 174–190. The additional shear in pocode 295–309 has an input to output gap of at least $200+E$. Increasing $E$ absorbs the fixed polynomial bound. The ranks and index ranges here come from the chosen diagram and column types. Arbitrary constants depending on a later fixed model can be absorbed by increasing a power by one and taking $k$ sufficiently large.

Finally set $m_0=200R+E$, retain the moving preimage band as well as its shift by $m_0-R$, and include the bands required for the finite seed presentations. Use one common range large enough for these finitely many cuts and the required margins. If its extreme limiting endpoints are $x,y$, take width bound $b\ge y-x$ for cuts differing from those endpoints times $\log k$ by bounded amounts. Rounding contributes at most $\log 2$ to the width in logarithmic units. For every $b'>b$ this and any fixed padding are at most $(b'-b)\log k$ eventually. This is [Fits.of_cuts](../SectionConjecture/LogBound/ScalarCopy/Depth.lean). A common integer shift does not change the length. With the resulting shape $S$ one can use the same $S.\mathrm{format}(b)$ twice as in [Family.wires](../SectionConjecture/LogBound/MarkedWires/Family.lean).

**Scope.** Fixing the format does not construct the integral central maps, the compatible flags, or the two actual families of marked wires. Those need the chosen generating diagram and the same systems on all subsequent specializations. An existential choice of an arbitrary finite shape would supply none of these identifications.

## 6. A necessary width test for the central flags

The paper asks for a band containing the required fixed central interval (trperiod 1183–1186), enough room initially for the shift and its preimage (1243–1249), and the larger seed presentations (fxgrid 32–40). This allows increasing the width by any fixed amount at that stage. Here is a quantitative test for a construction using [CentralFlags](../SectionConjecture/LogBound/JointPlan/Centres/Simultaneous.lean) and [OnGrid](../SectionConjecture/LogBound/JointPlan/Centres/Grid.lean). It concerns the proof using these flags. The numerical factor comes from the sufficient margin in the pinned library. When $h>0$, include the [additional input marker in §11](#11-the-highest-input-marker-gives-a-stronger-width-test) as well.

Write $P$ in this section for the natural number in the cost field of [Labels.Full](../SectionConjecture/LogBound/ScalarCopy/Full.lean), unrelated to the number of windows. Suppose a retained grid slot uses those central flags, with fixed jet order $R\ge 1$ and scalar energy offset $E$ in the notation of §5. Then
$$
 P\ \ge\ P_{\min}:=\max\{R,\ |200R+E|,\ 200(2R-2)\}.
$$

1. In [Extension.dormant](../SectionConjecture/LogBound/JointPlan/Centres/Extension.lean) take step $R$, scalar $c=1$ and all other visible entries zero. The implication requiring $c=0$ only starts above $R$. The other conditions hold at zero. By *CentralFlags.dormant* and [Presentation.image](../SectionConjecture/LogBound/JointPlan/Centres/Source.lean) there is a lift in the raw dormant flag. Its $c$ entry is one for every value of the kernel coordinate. Thus the step is nonzero, also in the grid flag by *OnGrid.dormant*. The [filtration bound](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/FlagInterpolation/Flags.lean#L30-L35) makes every step above $P$ zero. Hence $P\ge R$.
2. For the cutoff at any real $r$, take the same visible entries. By *Presentation.vector* the existence of a lift into the cutoff is equivalent to the raw $c$ marker being at most $r$. Necessity follows by reading its $c$ coordinate. For sufficiency set the kernel coordinate to zero. By *CentralFlags.markers* and *Extension.markers* this is equivalent to $200R+E\le r$. Thus the raw marker is exactly $200R+E$. The identical argument with a single output entry $o_j=1$ gives marker $200\deg(j)$. By [HodgeData.outputCoordinates and outputColumns](../SectionConjecture/LogBound/JointPlan/Centres/Hodge.lean) there is an output variable and every monomial of degree less than $2R-1$ occurs. In particular one has degree $2R-2$. The finite set of output columns is fixed. Even if the monomial labelling varies, the maximum survives passage to the grid by the finite maximum rule and *OnGrid.marker*.
3. [Markers](../SectionConjecture/LogBound/Active/Size.lean) gives a diagonal gauge. For a marker $v_j$ the normalized logarithm of its diagonal entry is $-v_j$ by [level_lg](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Availability/Width.lean#L44-L45). Its inverse has logarithm $v_j$. The [gauge cost in both directions](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Availability/Case.lean#L49-L52) gives $|v_j|\le P$ by [lg_inv and lg_cost](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Availability/Length.lean#L43-L55) at the infinite stage size. Apply this to the two markers above.

Now *OnGrid.room* requires [both endpoints](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Band/Level.lean#L70-L73) to enclose the [margin $27P$](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Availability/Measurement/Theorem.lean#L73). Subtract the left endpoint from the right. By additivity of *level*, the resulting width is the rounded nonstandard value of
$$
 \frac{(\mathrm{hi}-\mathrm{lo})\log 2}{\log k}.
$$
The rounding here is [trim in zoom](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Rounding.lean#L122-L135), which is monotone and fixes real bounds. It retains the lower bound $54P_{\min}$.

Suppose the same labels satisfy [Wires.Fits](../SectionConjecture/LogBound/Realization/Registers.lean) with width $b$ along the filter of retained indices. If $b<54P_{\min}$, fix $b<c<54P_{\min}$. [ScalarCopy.Fits](../SectionConjecture/LogBound/ScalarCopy/Depth.lean) bounds the displayed ratio by $c$ eventually. By [Active.Stage.mem](../SectionConjecture/LogBound/Active/Indices.lean) this holds at the internal index for almost every stage of the ultrafilter inducing that filter. Intersect with the stages providing the profiles and the central flags. On each such stage with a slot we get $54P_{\min}\le c$, a contradiction. No bound on the variation of $P$ across stages was used. Thus the intended nonempty family requires
$$
 b\ge 54P_{\min}.
$$

For example the choice $b=1$ passes positivity and leaves every column count unchanged, yet already the dormant step rules it out. This identifies a missing hypothesis in a reduction that permits arbitrary positive widths while proposing to use these flags. It does not give a counterexample to the manuscript.

**Sufficient choice for the width calculation.** Fix an integer $P_*$ dominating the actual two-sided marker costs and both flag ranges required at all these slots. Use the finite lists and the uniform exponent bounds of §5. Include $[-27P_*,27P_*]$ with slack in the list of required intervals. Put every interval in the same coordinates first, translating the preimage requirements by the prescribed shift, then take the interval from the least left endpoint to the greatest right endpoint. Use §5 to round and shift the cuts together. Choose $b$ strictly greater than that span. This gives the two room inequalities and the upper bound in *Fits* for these cuts. The lower bound $54P_{\min}$ alone would leave out other columns, the shifts, and the seed margins. A formalization still has to give the uniform cost estimates and identify the actual labels with these cuts.

## 7. Which maps act on those columns?

Use the integral presentation of trmark 7–31, trperiod 1253–1260 and poread 23–37. Write $W$ for the ambient moving lattice in the chosen marking. This includes any cold target used when clearing denominators. Take the saturated restriction $L'\subset W$ and the actual quotient map
$$
 f=(f_P,f_D):L'\longrightarrow P_{\mathbb Z}\oplus D_{\mathbb Z},
 \qquad \ker f=K'.
$$
Here $P_{\mathbb Z}$ consists of polynomials of degree at most $d$ in $h$ variables, and $D_{\mathbb Z}$ is the coefficient list indexed by *Coeff* in §4. The map is onto in these coordinates. If instead using the [commensurable lattice construction](Proof-RankTable.md), make these choices on the resulting lattices. A map with finite cokernel on the original lattices would need a separate surjectivity argument at the prime two.

Set $n$ equal to the length of the digit region and $A_n=\mathbb Z/2^n$. Use the chosen wire identifications. The following conditions express the two maps of [Ingress](../SectionConjecture/LogBound/MarkedWires/Diagonal.lean) on the actual inputs. A bar denotes reduction modulo $2^n$.
$$
 \begin{aligned}
 \mathrm{allowed}&=\operatorname{im}(L'\longrightarrow W/2^nW),\\
 \mathrm{write}(\mathrm{poly}(\bar x))&=\overline{f_P(x)}
                 &&\text{in } A_n[X_1,\ldots,X_h],\\
 \mathrm{coeff}(\bar x)&=\overline{f_D(x)}
                 &&\text{in the duplicate coordinates},\qquad x\in L'.
 \end{aligned}
$$
Indeed $L'\cap 2^nW=2^nL'$ by saturation. This gives well-defined maps on the indicated image. The sequence with kernel $K'$ splits because its target is free. Reduction of a splitting proves joint surjectivity and identifies the joint kernel with the reduction of $K'$. The kernel of *poly* alone fits into the split sequence
$$
 0\longrightarrow K'/2^n K'\longrightarrow\ker(\mathrm{poly})
      \xrightarrow{\mathrm{coeff}} D_{\mathbb Z}/2^n D_{\mathbb Z}\longrightarrow0 .
$$
This explains why the kernel in poread 31–37 also contains the diagonal $D$ variables. Merely asking that *poly* kill $K'$ would admit the wrong map on this block.

**The coefficient convention matters.** [ShortTranslations.write](../SectionConjecture/LogBound/ShortTranslations/Basis.lean) synthesizes a polynomial from the products of [falling factorials](../SectionConjecture/LogBound/ShortTranslations/Evaluation.lean). Each has leading monomial $X^\mu$ with coefficient one and all other terms of smaller total degree. In degree order this gives a unitriangular integral change of basis, whose inverse is integral by back substitution. It commutes with reduction, including at two. Thus the polynomial identity determines *poly* uniquely. For example $X^2=X(X-1)+X$ shows that copying the ordinary coefficient vector directly can fail. Comparing only the values on all arguments can fail too. Over $\mathbb F_2$ the nonzero polynomial $X(X-1)$ has zero values everywhere. Use polynomial equality as in [Presentation.polynomial](../SectionConjecture/LogBound/JointPlan/Centres/Source.lean).

To obtain the matrix there, choose an integral basis of $K'$ and lifts of the ordinary monomial basis of $P_{\mathbb Z}$ and the coordinate basis of $D_{\mathbb Z}$. Map these columns to $(x,f_D(x))$ in $W\oplus D_{\mathbb Z}$. The duplicate block is literally the indicated coordinate projection. The first component already has independent columns. Reduction gives a basis of the graph by the two splittings, exactly the subgroup identified by *Ingress.mem_iff*. The conditions on cutoffs and costs still require the adapted choices of lifts. Arbitrary splittings only prove the stated algebraic claims.

Finally, *poly* reads the polynomial on the relative homology lattice in the nominated marking. The rows $c_\mu(P;Y')$ of trperiod 1061–1071 act on that polynomial when forming the flags. They depend on the centre and are not the polynomial projection. For the two nominated markings check that the actual transition induces the [affine change and unit](../SectionConjecture/LogBound/ShortTranslations/Frame.lean) on the polynomial and the same change on both copies of $D$ (trmark 348–367). The latter preserves the graph. The former gives the polynomial identity needed for [Central.digit](../SectionConjecture/LogBound/MarkedWires/Transport.lean) once the short congruence holds. These are additional transport checks on the two presentations. A shared list of column types alone cannot imply them.

## 8. Following the duplicate coordinates into the transports

The equality on $D_M,D_S$ in trperiod 1253–1260 is an equality of linear coefficient vectors. A different equality, on the **marked roots of the arguments**, makes the changes on these two lists agree in trwindow 316–335 and pojunction 119–141. Here is how to distinguish the two when forming the matrices.

Take one actual scalar variable $y'_j$. In the series ring of the row write $Y_j$ for the image of its [value on the displaced section](Proof-Displacement.md#6-testing-the-two-coordinate-maps-over-rings), with all variable inclusions made. Its constant term $a_j$ is nonzero. Use a prescribed root $c_j^N=a_j$ and form
$$
 f_j=a_j^{-1}Y_j-1,\qquad r_j=c_j(1+f_j)^{1/N},
$$
where the binomial series has constant term one. The zero constant term of $f_j$ makes the substitution well defined and $r_j^N=Y_j$. Two such roots with the same constant agree, since the other factor of their difference of $N$th powers has constant $Nc_j^{N-1}\ne0$. This argument fixes a root for a specified constant. Equal powers alone still allow distinct choices of that constant. At the receiver use the nominated roots and generator of trmark 348–367, so that the transition on the two copies is the same.

* In the pure motion of this variable, go from the identity coordinate to $Y_j$ with marked root $r_j$. The [empty sheet gate for series units](../SectionConjecture/LogBound/ScalarGates/PureVar.lean) admits this endpoint under its root and inverse estimates. A constant gate misses the displacement if $Y_j$ varies.
* In the ramp motion the moving variable is the ramp. Keep $r_j$ in the stationary tuple on **both** ends. For the marked monomial with exponents $\alpha$ the factor contributed by this coordinate is $r_j^{\alpha_j}$. This is [shapeEndpoint](../SectionConjecture/LogBound/ScalarGates/Sheets.lean) with the factorization in [pertRoots and shapeEndpoint_pert_root](../SectionConjecture/LogBound/ScalarGates/Perturbed.lean). Keep the marking even when that exponent is zero. The value $Y_j$ is neither the ramp variable nor a component of the linear map *Ingress.coeff*.
* Keep the arc time $t$ of depth $c_*k^a$ separate from the cusp, the independent parameter and the ramp. At each arc occurrence, the same time is used for the designated inverse, the scalar time and the middle endpoint $1+\theta-t$. Use distinct variables for the designated group errors among the independent errors. The displacement variables survive the specialization of time and errors. This is the order and depth convention of trperiod 935–997 and trchoice 6–10.

In the whole ordinary product keep one action on the initial labels. Suppose $B$ is the product so far on labels $L$, including the earlier modes, and the next cutoff is $D$. Construct the next [shape unit](../SectionConjecture/LogBound/ScalarGates/Stored.lean) with the current action on $L$, or use the corresponding pure unit. It acts on $L\times[D]$. Exchange factors to put the matrix $A$ in the order $[D]\times L$ and replace $B$ by
$$
 A(1_D\otimes B).
$$
Extend the action by the identity on $[D]$. The matrix on an earlier mode index is unchanged by the new label action. This is precisely [Run.pushRel](../SectionConjecture/LogBound/ScalarGates/RelativeRun.lean) after evaluation and the [conversion to the relative port](../SectionConjecture/LogBound/ScalarGates/ArcEval.lean). For the latter identification one still has to verify the scaling equation with the actual endpoints and markings. In the two products an intermediate marking change cancels since its extension is $1_D$ tensored with that change. Use the [two fresh slots for the arc correction](Proof-LastGates.md#3-how-the-two-steps-occupy-one-scalar-register) only after this common sequence. The auxiliary separated point for a single pure motion at infinity gives no additional slot.

These identities specify the data required from a geometric realization. They leave the descent to one coefficient field, convergence on the chosen disks, costs of all the roots and agreement with the actual ordered products to be verified for the constructed rows.

## 9. Which roots agree at the two arc steps?

**What the paper uses.** In [pocode 316–350](../manuscript/pocode.tex) the end of the first step and the start of the second have the same marked endpoint. The start and end of the second have the same *values* at the receiver. The two requirements are different.

Write $i$ for the moving coordinate $w_0$. Let $N$ be the common dyadic order, $p$ odd, $|\theta|_p<1$ and $\rho^N=1+\theta$. At the actual time the middle root is
$$
 b=\rho\left(1-\frac{\theta}{1+\theta}\right)^{1/N}.
$$
The fractional power uses the binomial branch with constant term one. Its argument differs from one by an element of norm less than one. Since $1/N\in\mathbb Z_p$, the binomial coefficients are integral and the series converges. The power identity gives $b^N=1$. For example take $p=3$, $N=2$, $\theta=3$, $\rho=2$. The binomial factor reduces to one modulo three. Thus $b\equiv 2\pmod 3$ and $b=-1$, although the final marked root is $+1$. This example tests the local identity alone.

**Construction at one evaluation.** Start with the full endpoint $a$ of $J$, including its generator and all stationary roots. Use its root of $2$ at $i$. Make $m$ by replacing only that root by $b$, and $q$ by replacing it by $1$. At the level of base values let $x$ be the starting tuple and $y$ the same tuple with $y_i=1$. The [three centre identities](../SectionConjecture/LogBound/ArcGates/Final.lean) apply with $z_t^{e_t}=\sigma(\theta)$ in the convergent evaluation ring. In particular the same middle series supplies $b$ to both steps.

Use [Route.arrange](../SectionConjecture/LogBound/TorusCovariance/Stationary.lean) first from $a$ to $m$, then from the *right endpoint of that route* to $q$. The second route starts literally at the endpoint of the first. The [composition](../SectionConjecture/LogBound/TerminalFrames/Aligned.lean) therefore has the prescribed initial marking and keeps all other roots, even at a coordinate absent from both monomial lists. If such a coordinate exists and $N>1$, multiplying just its stationary root on the second route by a nontrivial $N$th root of unity preserves every tested monomial but breaks equality of the full endpoints. This explains why the common choice is made before testing monomials.

For each code separately verify the marked monomials using the stationary tuple with entry $i$ replaced by one. The [tame evaluation proof](../SectionConjecture/LogBound/ArcGates/Terminal.lean) derives smallness, absolute convergence and the prescribed sheet branches from the individual bounds, strict radii and marked identities. Apply the [cancellation with two mode slots](Proof-LastGates.md#3-how-the-two-steps-occupy-one-scalar-register) using a single label action extended by the identity on earlier modes. Changing the middle root to one inserts mutually inverse label changes between the steps. The second step then has equal marked endpoints. This argument requires the actual scalar product to start the correction with $a$ and the same tuple to give both evaluations. It leaves the verification of those conditions for the constructed rows open.

## 10. Can one keep fixed projections when the nominated bases vary?

**The manuscript.** Read [trmark 321–434](../manuscript/trmark.tex) in two stages. Specify the frames at all lifts of the two algebraic centres before sampling. At the receiver identify fibres by the split continuation of the *entire* diagram. The bijection of lifts may depend on the request. At infinity return to local Betti coordinates with the point and the tests together. The last permutation is outside the calculation of the internal matrices, as in [basischange 109–131](../manuscript/basischange.tex) and [trcal 349–364](../manuscript/trcal.tex). The proof allows the bases of the output quotients to be chosen separately. It requires no symmetry of the original diagram inducing an arbitrary quotient basis change.

**A fixed finite model.** Here is an additional deduction when using the two fixed projections of §7. Use a common digit length on all the columns being mixed. On each side and each component require the actual split sequences of §7 with the same ranks. Choose a basis of the kernel, lifts of the nominated quotient basis and lifts of a basis of the free complement $W/L'$. Together they give an identification $\alpha$ of the raw module with a fixed model having the same restriction and output projections. Indeed projection to $W/L'$ first recovers the complement coefficients, then projection to $P\oplus D$ recovers the middle coefficients, and the kernel basis recovers the rest. Both splittings persist under reduction. A prescribed finite quotient basis can be lifted using the **reduced** splitting. For example the unit $3$ modulo $8$ need not lift to an integral automorphism of a rank-one lattice. Nothing requires such a lift. The torsion splitting in [trperiod 1077–1095](../manuscript/trperiod.tex) is also valid here because its denominator is odd.

Make these identifications at the nominated fibres, independently of any matching and before the internal markings are paired. If $T$ is actual continuation from a common fibre to a matched arc fibre, the moving change in the two models is
$$
 M=\alpha_{\rm a}T\alpha_{\rm b}^{-1}.
$$
This formula uses the chosen identification on the entire final moving register. Its action on characters is by inverse pullback, repeated in each position, with the other slots passive. It does not move through a prior restriction or through a choice of cyclic lifts. For corresponding words $x$ and $Mx$ in the allowed groups the two required identities are
$$
 P_{\rm a}(Mx)=\chi^R P_{\rm b}(x)(UZ+c),\qquad
 D_{{\rm a},\mu}(Mx)=\chi^R D_{{\rm b},\mu}(x)(\chi Y-v).
$$
Here $Z$ and $Y$ are the two tuples of formal variables, $U$ converts the cycle basis, $c$ is the common division minus the arc division in common coordinates and $v$ is the root change in the old generator. To see the first substitution, equate the [two points represented by the reversed paths](../SectionConjecture/LogBound/PathCoordinates/Marks.lean), each written as its root minus its cycle column. The second is [the torus substitution](../SectionConjecture/LogBound/TorusActions/Cast.lean) with the same generator change $\chi$. The scalar copy of the second list uses exactly the same roots by §8. The graph is therefore carried to the graph. If using complex frames, pull the complete diagram back before applying the flag estimates. A bound on the real norm of a lift of $M$ would require another argument.

**A test for loss of the marking.** Take $h=2,d=1$ modulo eight, with digit cuts $1,3$, $\nu=(1,0)$ and $P=2(Z_1-1)$. This polynomial is divisible by two and $P(\nu)=0$. Give both sides identical projections and take the identity on the raw module. The arc constant is then $-2$, which fails the test modulo eight. With the actual translation $c\equiv\nu\bmod 4$ the constant is zero modulo eight, even after multiplication by a unit. Thus fixed projections and a common kernel by themselves cannot justify the reference comparison. This example concerns the proposed intermediate hypotheses.

As a finite check set $R=3$. Among the $64$ linear polynomials $p+aZ_1+bZ_2$ with all coefficients in $\{0,2,4,6\}$, omitting the shift changes the decision in $24$ cases. Indeed for each of the three nonzero $a$, exactly $p=0$ and $p=-a$ give a discrepancy, independently of $b$. With the shift included, the check passed for every such polynomial, all four lifts of $\nu$ modulo eight, all four units $\chi$ and all $1{,}536$ matrices $U$ with odd determinant. This covers $1{,}572{,}864$ cases. In general the affine substitution and its inverse preserve the ideal of polynomials divisible by $2^l$, and the new constant is $\chi^R P(c)$. If $P=2^l Q$ and $c\equiv\nu\bmod 2^m$, then $Q(c)-Q(\nu)$ belongs to $(2^m)$ by substitution in the quotient ring. Hence the test is unchanged up through digit $l+m$ within the band.

**Lean interface.** At matched lifts the two [Reads](../SectionConjecture/LogBound/NominatedFrames/Readings.lean) statements must use a single evaluated diagram and its actual frame maps. Then *determined* identifies both given presentations with the views used in [transition](../SectionConjecture/LogBound/NominatedFrames/Transition.lean). Use [the assigned division](../SectionConjecture/LogBound/PathReadings/Pick.lean) and the maximum digit interval bound in [aligned](../SectionConjecture/LogBound/NominatedFrames/Digits.lean). A statement about the sampled lists must retain the witness specifying those presentations if a later argument uses their relation to the sampled matrices.

There are two offsets to check. The [original shape](../SectionConjecture/LogBound/RegisterMatch/Parameters.lean) has offset $R$ and input degree bound $R-1$. For one polynomial per $\mu$, [the enlarged model](../SectionConjecture/LogBound/PolynomialCopies/Shape.lean) has offset $R-1$ and degree bound $R$. It encodes the list by
$$
 \sum_\mu (V_\mu-Y_*)D_\mu(Y).
$$
Here $Y_*$ is one original coordinate. Each $V_\mu$ selects the same torus argument as $Y_*$. A first Hasse derivative in $V_\mu$ recovers $D_\mu$ and has level $(R-1)+1=R$. The substitution sends $V_\mu-Y_*$ to $\chi(V_\mu-Y_*)$ because the two offsets agree. This supplies the missing power of $\chi$ in [PolynomialFrames.exponent](../SectionConjecture/LogBound/PolynomialFrames/Substitution.lean). Thus the change of the stored list has the original twist. The [relative product identity](../SectionConjecture/LogBound/EndpointFlags/RelativeSquare.lean) still needs the corresponding label action of this same model.

This proves the finite coordinate calculation given the geometric sequences and their compatible continuation. Constructing that continuation on the prescribed fibres and identifying the resulting maps with the gates used in the tests remain separate obligations.

## 11. The highest input marker gives a stronger width test

**Order of choices.** In [trperiod 1243–1260](../manuscript/trperiod.tex) the two copies of $D$ have different markers. In degree $j$ these are $m_0+j$ and $m_0+200j$, where $m_0=200R+E$. On their diagonal the larger marker controls the cutoff. [trrank 108–115](../manuscript/trrank.tex) and [fxgrid 25–40](../manuscript/fxgrid.tex) allow the necessary enlargement after choosing the exponent $E$ and before fixing the depths. The following test strengthens the necessary bound of §6 for the intended central flags.

Suppose $h>0$, $R\ge 1$. Fix $\mu$ and choose [an exponent](../SectionConjecture/LogBound/Requests.lean) $\nu$ of degree $R-1$ by using one variable. Take the visible vector with $D_{\mu,\nu}=1$ and all other entries zero. Write
$$
 M=200R+E+200(R-1).
$$
By [CentralFlags.markers](../SectionConjecture/LogBound/JointPlan/Centres/Simultaneous.lean) and [Extension.markers](../SectionConjecture/LogBound/JointPlan/Centres/Extension.lean), some kernel lift of this vector belongs to the raw cutoff at $r$ if and only if $r\ge M$. This argument never requires the lift of a coefficient vector to be supported on its duplicate alone.

**An exact jump.** Some raw marker is exactly $M$. Otherwise choose $r<M$ above all raw markers strictly below $M$, possible because there are finitely many. The raw cutoff at $r$ is then identical to that at $M$. The existence of a lift would be identical too, a contradiction. At the internal index this is a disjunction over the same finite set of columns. One of the raw entries is precisely the embedded real $M$ and its standard part is $M$. No boundedness of the other entries is needed for this deduction. The same reasoning works for every visible coordinate threshold.

In fact multiplicities can be retained. In the raw complex vector space let $U$ be the image of [Presentation.vector](../SectionConjecture/LogBound/JointPlan/Centres/Source.lean) on all arguments. The presentation matrix is injective over $\mathbb C$ and the other coordinates are separate. Thus projection from $U$ to the visible arguments is well defined. At every cutoff the kernel is the prescribed kernel cutoff by *CentralFlags.kernel*, and the image is the visible cutoff by *CentralFlags.markers*. Subtract the dimension identities immediately below and at a threshold. The sum of the kernel and visible multiplicities is the jump on $U$. This jump is at most the raw multiplicity, since for nested raw cutoffs $C_-\subset C$ the map
$$
 (U\cap C)/(U\cap C_-)\longrightarrow C/C_-
$$
is injective. The inequality can be strict if some raw columns are unused.

Consequently the two-sided gauge estimate and room condition of §6 give
$$
 P\ge\max(P_{\min},|M|),\qquad
 b\ge54\max(P_{\min},|M|).
$$
For example take $R=2,d=1,E=1000$. Then $P_{\min}=1400$, but $M=1600$. A list consisting only of the interval $[-27\cdot1400-1,27\cdot1400+1]$ would pass the strict span test with $b=75{,}603$. The same flags at this energy require $b\ge86{,}400$. These numbers test a proposed implication about the band. They make no assertion about which $E$ suffices for energy transport.

For a sufficient choice keep a bound for **all** actual costs and both flag ranges, including the kernel. With that bound, use the enclosure in §6 for the actual intervals of the two lists and the larger seed presentations. When the raw label is $w$ and the arithmetic scale is $k=w^2$, the endpoints multiply $\log(w^2)$. The [upper width estimate](../SectionConjecture/LogBound/ScalarCopy/Depth.lean) follows from the real cuts up to bounded padding. This estimate alone cannot supply the lower margin, the energy choice or the relation of the bands to the selected registers.

## 12. Which division point determines the arc?

**The three points.** In [trperiod 413–462, 616–639, 808–855 and 981–1017](../manuscript/trperiod.tex) the input of the interpolation is the canonical small division of the original local point. At a receiver the algebraic sample supplies a nearby small division. A further division of the latter occurs in the marked comparison. Confusing any two of these points changes either the quantifier on the arc or its prescribed jet.

Write $k=k_i$ for the arithmetic size, $b_i=\lfloor\lambda_0\log_2 k\rfloor$, $D_i=2^{b_i}$ and $P=[M_0]y$. The [scale window](../SectionConjecture/LogBound/Scales/Stages.lean) takes the allowed choice $\epsilon=\lambda_0$, with $h(2\lambda_0)<a_+$ and $(1+C_1)\lambda_0<\tau_1/4$. Hence the [long and short levels](../SectionConjecture/LogBound/SpecializedProjection/Selection.lean) both have order $D_i$. They have different uses.

| Point | Lean construction | Equation |
|---|---|---|
| $Q_i$ at the original point | [LocalData.root](../SectionConjecture/LogBound/SmallDivision/Roots.lean) at *r.level i* | $[D_i]Q_i=P$ |
| $Q_\varpi$ at the sample | [Selected.middle](../SectionConjecture/LogBound/SpecializedProjection/Readings.lean) at the chosen representative | $[D_i]Q_\varpi=P_\varpi$ |
| Small part of the marked comparison | *Selected.comparison* at that same representative, after projection | Applying $[D_i]$ gives the projection of $Q_\varpi$ |

The last identity is *Selected.image*. The full marked comparison also has the prescribed torsion offset. [Packet.realizes](../SectionConjecture/LogBound/MarkedDraws/Readings.lean) gives one representative for all three of the sampled input, the basis and the two division equations for the request. Here *s.M* in [Multiple.eq](../SectionConjecture/LogBound/Extension/Choice.lean) plays the role of $M_0$. The integer killing the auxiliary torsion point $T$ has a different role.

**Choice of coefficients.** Suppose the local entries are given over the finite extension $\mathbb Q_p(J)$. As in trperiod 768–777, take a primitive element, approximate its separable minimal polynomial by a monic polynomial over $\mathbb Q$, and take a root closer to this element than any of its distinct conjugates. Hensel's lemma gives such a root for sufficiently close coefficients. Krasner's lemma puts the original local extension inside the completion of the number field it generates at this embedding. Take the compositum with the finite fields of the fixed geometric data. This does not assert that the original entries are algebraic over $\mathbb Q$.

Choose $\theta$ and the digit scale over this fixed field before the smallness condition on $[M_0]y$. The choice can follow $J$ if $J$ is quantified after the geometric chart. The inclusion in a later [ground field](Proof-GroundFields.md) must respect the designated place at every receiver. The fixed field of the earlier chart alone need not have this property. The smallness condition is uniform in $i$ by [isometry of dyadic division](../SectionConjecture/LogBound/SmallDivision/Variation.lean). Thus one can choose the arc at each $i$ before observing the sample, using the same field, $\theta$ and digit alphabet.

**Exact jet.** The full target is [TorusCharts.input](../SectionConjecture/LogBound/TorusCharts/Equations.lean) at *r.level i*. [Tuple.entries](../SectionConjecture/LogBound/Division/Tuple.lean) uses group coordinates, $1+z$ and $1+v$. *LocalData.logged* identifies the latter two sets of entries via the logarithm. The remaining entries are the values of $y'$ at $T+l(Q_i)$. The [normalized generators](../SectionConjecture/LogBound/TorusSelection/Setup.lean) have differentials spanning the cotangent space at zero because they generate the affine algebra. Select a basis among them. Smoothness makes the resulting coordinates étale near zero. Include them in the finite list monitored by the small disk before fixing that disk.

For one such coordinate $v$, write $x_i(t)=\sum_{m\ge0}a_m t^m$ for its full arc series, including $a_0=v(0)$. In the selected completion the [digit construction](Proof-ArcFlags.md#why-the-jet-has-length-2r-1) gives, for $0\le\ell<2R-1$,
$$
 \sum_{r\ge0}\binom{r+\ell}{\ell}a_{r+\ell}\theta^r
 =
 \begin{cases}
 v(Q_i)&\ell=0,\\
 0&\ell>0.
 \end{cases}
$$
Indeed these are the coefficients of $\varepsilon^\ell$ in the finite jet algebra at $\theta+\varepsilon$. They converge because the binomial factors are integral, the coefficients are bounded at this place and $|\theta|_p<1$. This is an analytic sum identity. A substitution with nonzero constant term into an arbitrary formal series would require justification.

**Exact correction.** Let $\alpha_i=k^{1+\gamma/8}$ as in [accuracy](../SectionConjecture/LogBound/SpecializedProjection/Admissible.lean). At the representative above, *Selected.near* bounds $|v(Q_\varpi)-v(Q_i)|_p$ by $\exp(-\alpha_i/2)$ whenever $v$ belongs to the disk's finite test set. The nonconstant coefficients can be made integral at this place. Set
$$
 e_v^*=v(Q_\varpi)-\sum_{m=0}^{k^2} a_m\theta^m .
$$
The bound is
$$
 |e_v^*|_p\le\max\big(\exp(-\alpha_i/2),|\theta|_p^{k^2+1}\big).
$$
No further subtraction of $v(0)$ occurs. A root variable of order $e_t$ represents time by its $e_t$-th power. At the selected embedding it is this power that must equal the image of $\theta$. The same convention applies to root variables representing nonzero errors. Zero errors can be represented by zero when there is no pole.

**Other scalar entries.** [Plan.entry_eq](../SectionConjecture/LogBound/MarkedAgreement/Matches.lean) identifies the ordinary tuple on this representative under its inclusion and open conditions. [graphAt](../SectionConjecture/LogBound/TorusLevels/Point.lean) extends the identification to the torus graph under the coefficient inclusion. To check the size of the correction in the logarithm slots, use [precise](../SectionConjecture/LogBound/SpecializedProjection/Uniform.lean) and [Lifted.close](../SectionConjecture/LogBound/SpecializedProjection/Lifted.lean) on the fixed finite list of undivided horizontal and vertical entries of [Ring.evaluate](../SectionConjecture/LogBound/Division/Common.lean). This gives the same $\exp(-\alpha_i/2)$ bound eventually. It does not require a bound uniform in the degrees of the iterated division formulas.

In [Tuple.divide](../SectionConjecture/LogBound/Division/Relift.lean) the horizontal entries are divided by $D_i$ and the vertical entries have a section discrepancy added before division. In the vector kernel the discrepancy is
$$
 [D_i]l(Q)-l(P)=D_i\log l(Q)-\log l(P)
 \qquad ([D_i]Q=P),
$$
where the right side uses the Lie identification of the kernel. Apply this to the two pairs of group points. Both lie in the same fixed small charts. On a smaller closed disk each component of $\log l$ is Lipschitz with a fixed constant, by bounding each monomial difference by its degree-one difference times the corresponding power of the disk radius. Since $|D_i|_p=1$, both the discrepancy difference and the divided vertical errors are bounded by a fixed multiple of $\exp(-\alpha_i/2)$. This calculation uses the logarithm of the section on the sample, without assuming the independent sampled Lie entries equal that logarithm. The same truncation argument therefore works for the remaining ordinary scalar slots. Fixed losses are absorbed for every $0<c''<\min(1,\gamma/8)$.

Finally the corrected designated coordinates give $Q_a(\theta,\mathbf e^*)=Q_\varpi$ on the specified inverse branch. With the same displacement the two endpoints agree throughout the common disk and the scalar $y'$ entries are evaluated there, as in [the displacement check](Proof-Displacement.md). The identities of formal series at the origin do not alone give the common convergence disk, its continuation on every lift, or the specialization of the assembled rows. Those are still obligations for the formalization.

## 13. At which index are the two nominated charts needed?

The $k$ of [fxgrid 31–40](../manuscript/fxgrid.tex) counts the arithmetic scale. Write $K$ for it here. The manuscript takes $O(\log K)$ digits. The implementation uses an additional index $w$ for the registers. On the retained packet, use
$$
 w=\sqrt K,\qquad
 \text{region}=\mathrm{band}(w),\qquad
 \text{width unit}=\log K=\log(w^2).
$$
This distinction affects the finite abelian groups in the comparison, even when the upper bounds would tolerate a factor of two.

* [Register.label and Register.square](../SectionConjecture/LogBound/Register/Labels.lean) drop two initial positions. Each remaining exponent is divisible by two by the factorial condition, so the natural square root is exact. [The retention identity](../SectionConjecture/LogBound/RowAssembly/Retain.lean) identifies the original packet's scale with the square of this label even after lookup through the retained list. The new schedule keeps the same experiment and result.
* [Family.labels](../SectionConjecture/LogBound/MarkedWires/Family.lean) sets the region at position $j$ equal to the band of the raw family at $w_j$. Both [central presentations](../SectionConjecture/LogBound/JointPlan/Centres/Pair.lean) use the views at $w_j$. Thus the common and arc [charts](../SectionConjecture/LogBound/NominatedFrames/Chart.lean) of §10 must supply the [two readings](../SectionConjecture/LogBound/NominatedFrames/Readings.lean) on this region. Their path and torus marks are at level $2^{\mathrm{len}(\mathrm{band}(w_j))}$.
* [Wires.Fits and Wires.Short](../SectionConjecture/LogBound/Realization/Registers.lean) use $K_j=w_j^2$ for their logarithmic bounds. In particular one can prescribe unrounded cuts at raw index $r$ with $y_r-x_r\le b\log(r^2)+B$. At $r=w_j$, rounding gives length times $\log 2$ at most $b\log K_j+B+\log 2$. This proves the required [width bound](../SectionConjecture/LogBound/ScalarCopy/Depth.lean) for every $c>b$ eventually. The [test signal](../SectionConjecture/LogBound/PriceRows/Block.lean), the arc truncation through degree $K_j^2$ and the arithmetic depth estimates keep $K_j$.

For a concrete check take the digit interval with endpoints $0$ and $\lfloor\log_2(r^2)\rfloor$. At $K=16$ the selected raw index is $4$, giving four digits. Evaluating the same family at raw index $16$ gives eight digits. Even a single column now has order $256$ in place of $16$. The two groups admit no bijection. The same discrepancy persists at unbounded powers of four. The example tests the indexing rule alone. Multiplying all widths by an integer to accommodate a larger margin preserves the discrepancy.

Consequently a catalogue condition imposed before retention can use the natural square root of the packet scale for the raw family. Alternatively one would need a compatible reduction of the higher-level data including both raw actions and the two charts. An existential compatibility witness at the larger index gives no such reduction by itself. The link to the actual continuations on the selected lifts in §10 is a further condition at the correct level.

## 14. Does the correction depend on the representative?

Fix a successful draw, its common label $a$, a request $\nu$ and the corresponding embedding $w$ into $\mathbb C_p$. In [trperiod 999–1013](../manuscript/trperiod.tex) the equality after specialization uses the actual sample on its prescribed sheet. The root in the formula of §12 must refer to that sample. Two separate compatibility checks are involved.

**Representative of the marked event.** [Success](../SectionConjecture/LogBound/MarkedCatalogue/Display.lean) includes [Good](../SectionConjecture/LogBound/RowLaws/Conditions.lean), whose first clause gives validity for the underlying labelled draw. Apply [Packet.record](../SectionConjecture/LogBound/MarkedDraws/Readings.lean) and [MarkedAgreement.reading](../SectionConjecture/LogBound/MarkedAgreement/Actual.lean). They give a representative $j$ satisfying the predicate *Actual* for $a$, the exponent vector of $\nu$ and this $w$. The predicate includes the input, the basis, the alternative with its offset and the division equation. One can also start with the representative of the [retained branch](../SectionConjecture/LogBound/MarkedLimits/Branch.lean).

Suppose $j,j'$ both realize this record. With the prescribed ground inclusion and neighbourhood guard, apply [Plan.entry_eq](../SectionConjecture/LogBound/MarkedAgreement/Matches.lean) twice, using the same algebraic centre $C_a$. In each case the input and division equations come from *Actual*. The full tuple satisfies
$$
 \operatorname{localEntries}(j)
 = (w\circ C_a.\mathrm{ext}.\mathrm{toQ})\circ
   \operatorname{entries}(C_a.g,\mathrm{level})
 = \operatorname{localEntries}(j').
$$
The middle expression is the [algebraic tuple](../SectionConjecture/LogBound/MarkedJets/Matrix.lean) evaluated entry by entry. In particular projection to the group slot of any designated generator $v$ gives
$$
 v(\operatorname{middle}(j))=v(\operatorname{middle}(j')).
$$
In fact [Tuple.injective](../SectionConjecture/LogBound/Division/Tuple.lean) applies to the two local tuples because the [setup generators](../SectionConjecture/LogBound/TorusSelection/Setup.lean) generate the affine algebra. Thus the two [divided tuples](../SectionConjecture/LogBound/Division/Relift.lean) agree, including the vertical entries after the section correction. This argument compares two maps over the same original local field structure. It does not require $w\circ C_a.\mathrm{ext}.\mathrm{toQ}$ to fix every element of the algebraic closure.

It follows that the corrections in §12 agree for all representatives **realizing the record**, at all occurrences with this same draw and request. No assertion of uniqueness of the representative, of the torsion marking or of a chosen root of a correction is needed. Use a common choice of the roots for repeated accesses. Mere proximity to the original point does not establish the displayed equality. If the representative is supplied existentially, retain its *Actual* witness.

**Field of the arc.** The proof of the arc lemma in trperiod 779–846 uses a fixed chart and a finite alphabet in a fixed number field $F$, even though the digit sequence can vary. All arc coefficients lie in $F$. Include the image of $F$ for the designated embedding in the ground data for the packet. This is one finite extension, independent of the truncation. For every coefficient $a_m$ and for $\theta$, [Centre.on_ground](../SectionConjecture/LogBound/MarkedCentres/Receivers.lean) now gives equality of the receiver image of the algebraic coefficient and its original image in $\mathbb C_p$. Applying a ring homomorphism to the finite sum in §12 is then legitimate with exactly those values. In a reduction quantified over an arbitrary time and arbitrary series, retain this inclusion or the resulting equalities where the correction is used. An inclusion available only inside the proof of existence of the first set of choices cannot be inferred for an arbitrary later witness.

To test the need for agreement of values, take $\theta=3$, $\alpha^2=2$ in $\mathbb C_3$, integers $b\ge1$ and $L\ge0$, and the polynomial
$$
 f(X)=3^L\alpha\big(3^b-(3-X)^b\big).
$$
It vanishes at zero and has constant jet $3^{L+b}\alpha$ modulo $(X-3)^b$. The two embeddings of $\mathbb Q(\alpha)$ taking $\alpha$ to the two roots preserve the same norm. Indeed $2$ is nonsquare modulo $3$, so for rational $r,s$ one has $|r+s\alpha|_3=\max(|r|_3,|s|_3)$ by reduction after scaling. The two jets have opposite nonzero values, even with arbitrarily small coefficients. A zero correction at one embedding would fail at the other for the same target. This example tests a weakened hypothesis. Fixing the coefficient field with its embedding as in §12 prevents the failure.

## 15. Uniform error in the vertical coordinates

[Trperiod 616–638 and 999–1006](../manuscript/trperiod.tex) uses multiplication in the extension on a small subgroup and division by a unit. On such a subgroup the logarithm gives the estimate in §12. There is also a proof using only the group disk already needed for the two division towers. It gives a constant independent of the division level and checks the sign when using the polynomial formulas.

**The fixed data.** Use a representative from §14 and work in $\mathbb C_p$ at the specified embedding. Set $r=b_i$, $D=2^r$, $\alpha_i=k_i^{1+\gamma/8}$ and $\delta_i=\exp(-\alpha_i/2)$. For $0\le q\le r$ write $Q_q$ for the small $2^q$-division of $P$ and $Q'_q$ for that of $P_\varpi$. Here the subscript counts doubling steps. Thus $Q_0=P$, $Q_r$ is the local division of §12 and $Q'_r=Q_\varpi$. [Uniqueness on the ball](../SectionConjecture/LogBound/SmallDivision/Dyadic.lean) gives $[2]Q_{q+1}=Q_q$ and the same identity for the primed tower.

Let $O$ be the affine origin chart. The finite set $s$ of [Disk.spans](../SectionConjecture/LogBound/SmallDivision/Disk.lean) generates its coordinate ring. [Selected.near](../SectionConjecture/LogBound/SpecializedProjection/Readings.lean) bounds the differences of the values of $s$ by $\delta_i$ for **every** $q$. All values have norm at most a fixed $M\ge1$ by the radius bound and the finitely many origin values. The undivided horizontal and vertical entries $z_0,v_0$ and $z'_0,v'_0$ differ by at most $\delta_i$ eventually, by [precise](../SectionConjecture/LogBound/SpecializedProjection/Uniform.lean) on the two fixed finite lists in [Ring.evaluate](../SectionConjecture/LogBound/Division/Common.lean). Only the local tuple uses the formula for the actual logarithm.

**A polynomial on the graph of doubling.** The locus
$$
 \Gamma=\{(x,y)\in O\times O:[2]x=y\}
$$
is closed, by pulling back the diagonal of the separated variety $A$. In particular it is affine, even if $[2]$ does not preserve $O$. In its coordinate algebra use the universal pair $x,y$ and put
$$
 \iota C(x,y)=[2]l(x)-l(y).
$$
The right side projects to zero. [Family.kernel, injective and vector](../SectionConjecture/LogBound/Extension/Sections.lean) give a unique vector over this algebra whose value at every pair is the required discrepancy. Since the algebra is a quotient of the tensor product of the two chart algebras, each component of $C$ lifts to a fixed polynomial in the two copies of $s$. This avoids estimates for denominators of iterated division formulas.

For those polynomials take $L$ to be the maximum of $1$ and $|c_a|_p M^{|a|-1}$ over all nonconstant monomials $c_a X^a$. Replacing one factor at a time and using the ultrametric inequality shows that the difference on two pairs at coordinate distance at most $\delta_i$ is bounded by $L\delta_i$. This argument uses no compactness of a ball in $\mathbb C_p$.

**Propagation and sign.** Set $\iota E_q=[2^q]l(Q_q)-l(P)$ and similarly for $E'_q$. In the vector kernel,
$$
 E_0=0,\qquad E_{q+1}=E_q+2^q C(Q_{q+1},Q_q).
$$
Indeed insert and subtract $[2^q]l(Q_q)$ in the discrepancy at $q+1$. As $p$ is odd, $|2^q|_p=1$. Induction gives $\|E'_r-E_r\|_p\le L\delta_i$, with no factor of $r$. The [divided entries](../SectionConjecture/LogBound/Division/Relift.lean) are $z_0/D$ and $(v_0+E_r)/D$, so their errors satisfy the same bound. Adding $1$ preserves the differences.

The shift $w$ of [Formula.Computes](../SectionConjecture/LogBound/Division/Formula.lean) satisfies $\iota w=l(P)-[D]l(Q_r)$ at this pair, so the vertical numerator in these variables is $v_0-w$. The [doubling formula](../SectionConjecture/LogBound/Division/Doubling.lean) computes the shift in the other direction, starting at the divided point and taking the outer shift plus twice the inner one. The two recursions agree after reversing the order and changing sign.

For a sign check take the split additive extension with $l(x)=(x,x^2)$. Then $C(x,2x)=-2x^2$ and $E_r=(1/D-1)P^2$. For $P=1$, $D=2$ this is $2$ modulo $5$, whereas $w$ is $3$. This tests the kernel identity independently of the geometry of $A$.

**One correction per ordinary entry.** For other fixed regular group coordinates use the same polynomial estimate in $s$, enlarging $L$ once. By [trperiod 808–855, 875–877 and 935–939](../manuscript/trperiod.tex) the series for the local tuple takes the required value at $\theta$ and has the stated truncation error. Thus for each ordinary slot $f$ other than $y'$ choose
$$
 e_f^*=X_{\varpi,f}-\sum_{j=0}^{k_i^2}a_{f,j}\theta^j,\qquad
 |e_f^*|_p\le\max\{L\delta_i,|\theta|_p^{k_i^2+1}\}
 \le\exp(-k_i^{1+c''})
$$
eventually for any fixed $0<c''<\min(1,\gamma/8)$. Here $X_{\varpi,f}$ is the actual divided sample entry, using the identification in §14. All these errors are fixed before varying $\Delta$.

In implementing [trperiod 981–1009](../manuscript/trperiod.tex), select the errors of the designated étale coordinates from that same tuple for the inverse chart. The remaining Lie entries are independent scalar slots. The $y'$ slots instead use the actual displaced section on both sides. A construction specifying only the errors in the inverse chart still owes the other ordinary entries and their identification with the arguments of the scalar gates.
