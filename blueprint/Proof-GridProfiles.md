# Which frame bounds hold uniformly on the grids of the selected lifts?

**The manuscript pays for division by the ramp at the exponent of the grid.** This gives the rate needed in [`OnGrid.activeCost`](../SectionConjecture/LogBound/JointPlan/Centres/Grid.lean#L34-L47). The convenient sufficient condition [`Frame.Readable.activeBound`](../SectionConjecture/LogBound/JointPlan/Centres/Profiles.lean#L58-L90) would require a strictly smaller exponent. The actual inverse fails that condition at the very first step. There is a direct construction of profiles with the stated growth, subject to an upper margin. The identification of the measured distances still has to use compatible grids.

This check concerns [Lemma 17.1](../manuscript/trrank.tex#L262-L360), the inputs to [`FromCentres` and `Frame.Samples`](../SectionConjecture/LogBound/JointPlan/Centres.lean#L41-L86) and the construction of the profiles in [#2229](https://github.com/AnabLab/section-conjecture/pull/2229). Use $k=u_i=w_i^2$ for the active size. Write $s_-=1-\delta$ and $s_+=1-\delta/2$ for the two ends of the [arithmetic interval](../manuscript/trperiod.tex#L434-L447). The upper bound for the length estimate in [§14](../manuscript/trperiod.tex#L1176-L1184) is the larger number $1-\delta/4$.

## 1. The cost of the constant jet

Write $s_i$ for the retained exponent used to make the complex display at $k$. The ramp variable $u$ is distinct from the sequence $u_i$. By [the depth convention](../manuscript/trchoice.tex#L6-L17) and [the range discussion](../manuscript/Addendum-Sections-covers-and-abelian-logarithms.tex#L119-L124), the ordinary ramp satisfies $|u|=\exp(-k^{s_i})$. This is the endpoint of the move from the deep ramp. The actual multiplier in [the extension](../manuscript/trrank.tex#L119-L143) and [the digit prescription](../manuscript/pocode.tex#L157-L172) is
$$
  A=\tau^{-R}M_k u,\qquad \tau=2\pi\mathrm i,\qquad
  1\le M_k,\quad \log M_k=O(k^{5a_+}).
$$
Here $R\ge1$ is fixed. At the first step the jet algebra is the constants. Every representative of the inverse jet has the same constant term. Therefore any bound $B$ for its coefficients satisfies
$$
  \log B\ \ge\ R\log(2\pi)+k^{s_i}-\log M_k
           \ \ge\ \tfrac12 k^{s_i}
$$
eventually, uniformly in $s_i\in[s_-,s_+]$, since $5a_+<s_-$. In particular $B\le\exp(Ck^e)$ fails for every fixed $C$ and $e<s_-$ on any unbounded sequence. Taking the phase of the ramp differently does nothing to this test.

In Lean [`PairAt.conversion`](../SectionConjecture/LogBound/JointPlan/Centres/Pair.lean#L92-L106) uses the main display's own `activeBound`. [`Conversion.ramp`](../SectionConjecture/LogBound/JointPlan/Centres/Simultaneous.lean#L50-L69) bounds the unit **and its inverse** for every `i : Fin R`. Apply the test at `i = 0` to the literal [scalar equation](../SectionConjecture/LogBound/JointPlan/Centres/Extension.lean#L85-L95). The issue concerns supplying the hypothesis for these data. The implication proved from `Readable` remains valid.

The paper explicitly allows $\exp(O(k^{s_i}))$ in [§14](../manuscript/trperiod.tex#L1192-L1209) and charges this amount in [§17.3](../manuscript/trrank.tex#L200-L227) and [the proof of the table](../manuscript/trrank.tex#L341-L359). Division by the ramp is consistent with that prescription. An upper bound proved only for the ordinary minors cannot pay for division by the ramp.

## 2. One bound for the four active retractions

There is also a quantifier issue independent of §1. The varying Hodge data $A_i$ include the selected embedding at the lift. A statement $\forall A_i\,\exists C$ gives no uniform growth estimate for the sequence of such constants. Here is the uniform choice, assuming the geometric conversions and simultaneous frames of [`PairAt`](../SectionConjecture/LogBound/JointPlan/Centres/Pair.lean).

Put $p=\alpha+10a_+$, $n=1+\#\mathrm{inputs}$, $m=\#\mathrm{equations}$, $o=\#\mathrm{output}$ and $D=(n+R)(n(2n)^R+R2^R)$. These counts are fixed by the format. At the selected lift let $B_0$ be the main display's active bound. Use
$$
  B=\max\{1,\ B_0,\ n m^2\exp(2k^p),\ D\exp(Rk^p)\}.
$$

* The [ordinary test](../SectionConjecture/LogBound/JointPlan/Centres/Minors.lean#L24-L41) gives $\|A_i.\mathrm{jets.common}\|_\infty\le\exp(k^p)$. For a nonzero coordinate use `coordinates`, and for zero the upper bound is immediate. The test on reciprocal coordinates is only needed for coordinates known to be nonzero.
* For the equations use [`exists_inverse_zero_of_ordinaryAt`](../SectionConjecture/LogBound/JointPlan/Centres/OutputInverses.lean#L270-L285). The nonconstant point monomials through the required degree inject into the input columns. Adding the constant bounds the number of jet monomials by $n$ even as the type of coordinates varies.
* For the constant line and the scalar $C$ row use [the two constant inverses](../SectionConjecture/LogBound/JointPlan/Centres/OutputInverses.lean#L129-L155), of bound one. For $CX$ use [the inverse translation of the monomials](../SectionConjecture/LogBound/JointPlan/Centres/OutputInverses.lean#L653-L662) with the coordinate bound above.
* Enlarge the conversion bound by [`Conversion.mono`](../SectionConjecture/LogBound/JointPlan/Centres/OutputInverses.lean#L48-L62). The inverse of the point and time inclusion is a coefficient projection [of norm at most one](../SectionConjecture/LogBound/JointPlan/Centres/UniformOutputs.lean#L76-L97).

These are exactly the four cases used with [`Extension.outputSections'`](../SectionConjecture/LogBound/JointPlan/Centres/UniformOutputs.lean#L101-L145). Its quantifiers give the same constants for every lift, every step, and all four cases. One may take
$$
  \max_{j,l}|\rho_{jl}|\le \big(o^2(2(o+1))^{2R}+2\big)B^{4R+3}.
$$
The sum of entry norms costs at most the square of the parameter count times this bound. By [the row estimates](../SectionConjecture/LogBound/JointPlan/Centres/RowBounds.lean#L131-L152) the resulting bound for a chart with uniformly bounded integral entries is at most $C' B^{4R+7}$, with $C'$ fixed by that bound and the format. The top row uses the identity. On the dormant side use the split zero-output projection, keeping the dormant cost separate. No right inverse of the full relative-logarithm effect enters.

For the ordinary terms choose one **rational** $r$ with $p<r<s_-$ using [the parameter inequalities](../SectionConjecture/LogBound/Scales/Range.lean#L63-L91). The logarithms of both ordinary terms are at most $k^r$ for all large $k$. The [transfer argument](Proof-RankTable.md#one-exponent-below-every-retained-grid-exponent) then works at every retained grid exponent $\beta$. For $B_0$ use `OnGrid.activeCost` at $\beta$ itself. Increasing fixed constants and taking fixed powers preserves the polynomial bound in $\exp(k^\beta)$. This establishes uniform costs conditional on those grid data.

## 3. Profiles under a fixed upper margin

Here is a sufficient replacement for the cost part of `Frame.Readable` **when constructing profiles alone**. Retain its other fields and the two room hypotheses. Suppose on the index filter that both active bounds are at most $\exp(Ck^{s_i})$ and $s_i$ tends to some $\sigma\in(s_-,s_+)$. This is the order of the choices in [§23.8](../manuscript/trsync.tex#L112-L131). Equivalently for this argument it suffices to have a fixed upper bound $s_i\le r<s_+$ eventually.

Take a rational $r\in(\sigma,s_+)$ in the limit case, and enlarge the eventual upper bound slightly to a rational below $s_+$ in the other case. Increase $C$ to a nonnegative integer. At a stage $q$, set $k={}^*u(q.i)$. On a single large set of stages all the finite slots satisfy the transferred bounds with exponent $r$. This uses [`sample_le_exp`](../SectionConjecture/LogBound/JointPlan/Centres/Profiles.lean#L153-L166), the transfer of the rational cast and [the index filter](../SectionConjecture/LogBound/Active/Indices.lean#L82-L99).

Take one engine, one sheet and one grid $m$ from `q.fuel` and `q.grid`, as in [`Ready.picks`](../SectionConjecture/LogBound/JointPlan/Centres/Profiles.lean#L436-L460). After obtaining $m$, choose
$$
  s'\in(\max\{r,s_-\},s_+)\setminus m.\mathrm{bad}.
$$
This follows from the [countability theorem for the grid itself](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Cells/Generic.lean#L18-L65). Merely asking the exponent selector in `Equipped` to avoid a countable set would not justify restricting to this subinterval. Put $\beta=\mathrm{realEmbed}(s')$. Then $m.\mathrm{Generic}(\beta)$, and [`length_mem`](../SectionConjecture/LogBound/Active/Floor.lean#L52-L66) gives $\eta\in[\delta/4,1]$. Since $r<\beta$, the cost is polynomial in $\exp(k^\beta)$.

Use [`exists_full`](../SectionConjecture/LogBound/JointPlan/Centres/Profiles.lean#L302-L328) on this same grid with the two displays in each slot. Read the lengths at the common right end and $\eta$ as in `Ready.picks`. Its proof from that point uses only the costs at this $\beta$, the marker and flag bounds, room, and the length identities. These give `Picks` and hence [`profiles_of_picks`](../SectionConjecture/LogBound/JointPlan/Centres/Profiles.lean#L533-L556). This change to the argument avoids any assertion of a cost bound at every $\beta$ above $s_-$.

## 4. Where the measurements enter

The preceding change of exponent does **not** prove that the measurements agree. The actual ramp also determines a splitting into active and dormant parts. At a larger exponent the allowed dormant error $\exp(-c k^\beta)$ can be much smaller than the error already incurred. Moreover [`Sampling.Observes`](../SectionConjecture/LogBound/FlagLimits/Observed.lean#L44-L53) asks for the specified readings on the chosen points at almost every stage. Equality only after taking a further ultralimit would be insufficient.

A more useful sufficient hypothesis for a **joint** construction is the following. For each admissible stage ultrafilter and good finite sample, on a large set of stages supply a grid $m$ and $\beta$ with

1. $m.\mathrm{Generic}(\beta)$ and $\operatorname{st}\beta\in(s_-,s_+)$,
2. the two active costs at $\beta$,
3. representatives of the resulting points realizing the prescribed readings on those same grids for the whole finite list of [`Probes`](../SectionConjecture/LogBound/MeasuredFlags/Probes.lean#L73-L85).

If $\beta={}^*s(q.i)$ for the actual sequence of retained exponents, the second assertion follows by transferring the inequality with **both sequences** in it and the fixed integer constant. This uses no identification of $\beta$ with its standard part in an exponential. The other fields give `Picks` as above, and the representatives give [`AtCentres`](../SectionConjecture/LogBound/JointPlan/Centres/Frame.lean#L133-L147). One needs probes only for the chosen profiles. The universal quantifier over arbitrary profiles in [`Frame.Probed`](../SectionConjecture/LogBound/JointPlan/Centres/Profiles.lean#L95-L106) would require additional independence of choices.

**Remaining verification.** Constructing such compatible grids and representatives for the quantified stage filters in [`Tables`](../SectionConjecture/LogBound/JointPlan/Tables.lean#L67-L78) remains a separate step. The manuscript uses one grid and the same representatives for the measurements. Its common choice does not by itself imply independence from every other profile allowed by an auxiliary Lean definition.

## 5. Genericity on a prescribed sequence of sheets

Here is a way to retain the **original exponent sequence** in §4. It addresses the countable family of discontinuity tests in [`GridSystem.Generic`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Cells/Generic.lean#L18-L55). It is an extra transfer argument for the formalization.

**Hypothesis.** Fix the ordinary ultrafilter $L$ and the actual sheets $W_i$ at sizes $k_i\to_L\infty$ before choosing the exponents. For each stage filter $U$ under consideration assume that the stage worlds tend to `World.good`, the ordinary index filter is $L$ and [`PreservesZero`](../SectionConjecture/LogBound/Active/Vanishing.lean#L110-L118) holds. Suppose on a large set of stages there is a grid system with sheet the transferred $W_i$ at the internal index and height the transferred $k_i$. The system can vary with the stage.

**Claim.** There is a choice of $s$ in any given open interval inside $(s_-,s_+)$, avoiding any previously specified countable exceptional set, such that for any ordinary sequence $s_i\to_L s$, its transfer $\beta$ is generic for those grids on a large set of stages. In particular this works for the retained rational approximations of [§23.8](../manuscript/trsync.tex#L112-L123). The choice of $s$ uses $L$ and the ordinary sheets only. The large stage set can depend on $U$.

### Reading the traces on ordinary data

For $P\in\mathbb N$ and $0\le r\le1$ let $d_{Pi}(r)$ be the following real number, clipped to $[-2P,2P]$. Use the convention of [`Roll.D` and `Roll.scale`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Pad/Measurement.lean#L30-L53), including `toReal` for the cost.
$$
  -2P+\frac{D\big(W_i(P,P).\mathrm{wire}(\exp(-k_i^r)\,1),\ W_i(-P,-P)\big)}
                  {\tfrac12\log k_i}.
$$
Use zero at sizes below two. On a stage carrying the prescribed grid $m$, for **every** ordinary $P$ and internal $r\in[0,1]$ one has
$$
   \operatorname{st}({}^*d_{Pi}(r))=m.\mathrm{trace}(P,r).
$$
Indeed the active part is the join of the lower node and the scaled upper node. Its tally is $-2P$ plus their gap, by [`ht_active`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Pad/Active.lean#L112-L114) and [the node heights](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Cells/System.lean#L37-L50). Apply [`Sound.scale`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Pad/Calculus.lean#L271-L273) and [`Sound.gap`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Pad/Calculus.lean#L223-L231). The denominator is [the cap width](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Refine/Start.lean#L20-L26) times $\log k_i$. The [rounding](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Rounding.lean#L68-L76) in `zoom` changes the quotient by an infinitesimal. The join is between the two nodes, so clipping preserves the standard part.

Use $f_{Pi}(r)=\sup_{r\le y\le1}d_{Pi}(y)$. This is nonincreasing. Its transfer has the same standard part as the transfer of $d_{Pi}(r)$: choose an internal $y\ge r$ within $1/k_i$ of the supremum in value, and use [antitonicity of the active image](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Pad/Split.lean#L111-L115) at that $y$. The opposite inequality follows by taking $y=r$. All formulas about the ordinary arrays used here can be transferred with $P$ quantified as a variable, then evaluated at the internal numeral for each standard $P$.

### Selecting one exponent and one error

Set
$$
 T_i(r)=\sum_{P\ge0}2^{-P-1}\frac{f_{Pi}(r)+2P}{1+4P},\qquad
 T(r)=\lim_L T_i(r)\quad(r\text{ rational in }[0,1]).
$$
Each $T_i$ is nonincreasing with values in $[0,1]$. There is a point $s$ as in the claim and a positive integer $K$ such that for all rational $x<s<y$ in $[0,1]$,
$$
 T(x)-T(y)\le K(y-x).
$$
To see this, choose a nondegenerate closed subinterval $J$ of the given interval and $K>6/|J|$. The open rational intervals violating the inequality have union of length at most $3/K$. For a finite family, take a longest remaining interval and discard those it meets, then repeat. Each discarded interval lies in the concentric triple of the interval that removed it. The chosen disjoint intervals have total length at most $1/K$ by the total drop of $T$. Pass to the countable union by increasing finite unions. This leaves positive length in $J$ even after the countable exclusions.

For $s_i\to_L s$, eventually $0<s_i<1$. Define
$$
  e_i=\sup_{0\le x\le s_i\le y\le1}
       \big[T_i(x)-T_i(y)-K(y-x)\big]_+
$$
there and use zero elsewhere. Then $e_i\to_L0$. Otherwise on an $L$-large set take $x_i,y_i$ with a fixed positive excess. Their ultralimits $x,y$ satisfy $x\le s\le y$. Enclose $[x,y]$ by rational endpoints $a<s<b$ arbitrarily close to the ends, using $0$ or $1$ themselves at the boundary. Eventually $a\le x_i\le y_i\le b$. The limiting excess is at most $K(b-a)-K(y-x)$ by monotonicity, a contradiction.

### The single transfer

For all $P$ and $x\le s_i\le y$ in the unit interval one now has
$$
 0\le f_{Pi}(x)-f_{Pi}(y)
    \le 2^{P+1}(1+4P)\big(K(y-x)+e_i\big).
$$
Transfer this inequality with all three variables quantified. Only this bound on the summands has to be transferred. Apply `PreservesZero` once to $e_i$. Choose fixed rational bounds strictly inside $(s_-,s_+)$ enclosing $s$ and eventually enclosing $s_i$. Their transfer gives $\operatorname{st}\beta\in(s_-,s_+)$ without having to identify $\operatorname{st}\beta$ with $s$ at every stage.

On the resulting single large event, take any standard $P$ and any limited $r$ with $\operatorname{st}r=\operatorname{st}\beta$. Apply the inequality to the ordered pair $r,\beta$. The coefficient $2^{P+1}(1+4P)$ is finite for every such numeral $P$, so the two traces agree. This rules out all cuts in `m.bad` and proves the claim. No countable intersection in $U$ was taken.

**What the hypothesis costs.** For an ordinary certificate `Ellipse` at depths tending to infinity, the [launch theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Refine/Start.lean#L49-L53) and [the construction after launch](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Grid/Cells/Construction.lean#L25-L37) preserve the given sheet at the pinned refinement rate. The depth is huge by applying `PreservesZero` to its reciprocal, after restricting to positive depths. One must still supply the certificates for the actual data, check the rate parameter of the stage, and transfer the point and distance measurements. Genericity alone gives none of these.
