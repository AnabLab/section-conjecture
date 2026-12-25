# How does one arc supply the two centres and the flags?

[All mathematical checks](ProofChecks.md) · [Errata](../manuscript/ERRATA.md)

25 December 2026 · §§13–14 and §20.1 · trperiod 766–1333, relativepaths, trmark 7–186, fxgrid

**Result.** The finite alphabet construction supplies the whole constant jet required for division. The matching at the distinguished place is exact after inserting the error variables. The comparison at infinity uses stability of the two ambient flags before any restriction. For the generated flag the important extension of [M] is from the generic point to all the lifts of one torsion point. This follows by checking the finite calculation in the proof of [M] on an open set.

## Why the jet has length $2R-1$

Keep the choices of §§10–12, including the fixed local field, the map $l$, the marked torsion point $T$ and the scale of dyadic division. Write $b=2R-1$, $\mathcal O=\mathcal O_{F_{\mathfrak p}}$. Choose $\theta$ as in §13 with principal ideal supported at $\mathfrak p$. In $\mathcal A=\mathcal O[\epsilon]/(\epsilon^b)$ set $T_0=\theta+\epsilon$. Then

$$
\mathcal A/(T_0)=\mathcal O/(\theta^b),\qquad
T_0^{-1}=\sum_{j=0}^{b-1}(-\epsilon)^j\theta^{-1-j}
\quad\text{over the fraction field}.
$$

Consequently a constant is divisible in $\mathcal A$ by $T_0$ exactly when it is divisible in $\mathcal O$ by $\theta^b$. It is the last coefficient of the inverse that imposes this condition. The argument uses Lemma arc a second time with its length parameter replaced by $b$. A jet of length $R$ would not justify division by the stated power.

Use the scaled étale parameter of trperiod 780–802. The implicit equations after scaling solve recursively over the integers, since the matrix on the new unknowns at zero is the identity. Pulling back the invariant differentials and integrating on the radial segment introduces a denominator $i$ in total degree $i>0$. A fixed factor $p^{c_1}$ on the input absorbs these losses at every place over $p$, since $i c_1-v_p(i)$ grows at least linearly for large $c_1$. Enlarge the initial multiple $M_0$ only after these choices. On a sufficiently small formal group multiplication by a power of two is an isometry at this odd prime. The divisibility condition on $q_Q/(A_1 p^{c_1})$ therefore holds uniformly for the small divisions in question.

Divide once by $T_0$. Subtract a representative from $\mathcal O_F$ of the residue modulo $T_0$, divide again, and iterate. The recursion stays in $\mathcal A$. Since $T_0^b$ lies in the maximal ideal of $\mathcal O$ times $\mathcal A$, the remainders multiplied by $T_0^n$ tend to zero. This proves

$$
q_Q(t)=A_1p^{c_1}t\sum_{j\ge0}d_jt^j,\qquad
q_Q(\theta+\epsilon)=q_Q\pmod{\epsilon^b}.
$$

Substitution in the convergent group and logarithm series preserves the equality. The alphabet is finite over a fixed number field, so one complex disk works for all choices of digits. This arc uses the actual small division and is independent of the record $\varpi$ at a given scale.

## Does the local jet work for every allowed input?

**Yes, with a smallness neighborhood chosen after the patch and the local field.** The arc itself can depend on the divided point. The field, alphabet and bounds work simultaneously at all division levels. Here is the argument for the order in [trperiod 449–462, 616–643 and 766–855](../manuscript/trperiod.tex), including the identification with the factorial limits used in the formalization.

### The field, the disk and the quantifiers

Fix the earlier geometry, including the affine chart at zero. In [Setup](../SectionConjecture/LogBound/TorusSelection/Setup.lean) the functions $Y$ generate its algebra and have value one at zero. Their differences from one generate the maximal ideal there. Choose a basis of the cotangent space from them. These give the designated étale parameters $q$ after subtracting one. Monitor the selected functions on the initial disk $B$. A [nested patch](../SectionConjecture/LogBound/SpecializedProjection/Completion.lean) $W$ monitors at least these functions. Its finite list also generates the affine algebra, so requiring closeness on this whole list can force membership in any fixed local chart neighborhood of zero.

For this $W$ fix a finite local field $L=\mathbb Q_p(J)$ in the given algebraic closure. The [rational minimal polynomial theorem](../SectionConjecture/Standard/PadicGenerator.lean) gives $\alpha\in L$ with $L=\mathbb Q_p(\alpha)$ and $\alpha$ algebraic over $\mathbb Q$. In the specified embedding of the algebraic closure of $\mathbb Q$ there is a preimage of $\alpha$, since its rational polynomial splits there. Adjoin this preimage to the number field of the finitely many geometric formulas below. Call the resulting number field $F$. Then $L\subseteq F_{\mathfrak p}$ inside the same local algebraic closure. Only containment in the completion is needed for the local inputs.

Choose $\theta$, the scale $A_1p^{c_1}$ and the alphabet as above. Put $b=2R-1$. Choose $r>0$ at most the patch radius, small enough for the inverse chart and logarithms, and satisfying
$$
 r\le |A_1p^{c_1}|_{\mathfrak p}\,|\theta|_{\mathfrak p}^{b}.
$$
For the inverse chart require the point to lie on the branch at the identity. Smallness of its selected étale coordinates alone need not distinguish branches. The condition that the group part of the [multiple tuple](../SectionConjecture/LogBound/Extension/Choice.lean) be within $r$ on the patch list contains a neighborhood of the zero tuple, since the list is finite. Intersect it with the other required neighborhoods.

Now take **any** multiple $P$ meeting those conditions and **any** [local witness](../SectionConjecture/LogBound/SmallDivision/Roots.lean) for it. Its centre equals the prescribed coordinate map for $P$. By [near_root](../SectionConjecture/LogBound/SmallDivision/Isometry.lean) all roots $Q_D$ for $D=2^j$ satisfy the same bound $r$. The designated entries of the divided tuple belong to $L$ by the witness. Thus in each coordinate
$$
 q(Q_D)/(A_1p^{c_1})\in\theta^b\mathcal O_{F_{\mathfrak p}}.
$$
This gives the initial division in the jet algebra for every $j$. The argument applies the bound to every witness, without invoking the [existence of one particularly good multiple](../SectionConjecture/LogBound/SmallDivision/Choice.lean) to infer a universal statement.

### Why the integrated logarithms are the required limits

Write a local extension point uniquely as $l(Q)+\iota v$ in the trivialization given by the normalized section. Its coordinates are $X=(q(Q),v)$. Define
$$
 \iota C(Q,Q')=l(Q)+l(Q')-l(Q+Q').
$$
This is a regular germ at the pair of origins. Indeed, localize the tensor square of the affine chart so that addition takes values in that chart. Apply exactness over this ring to the difference of the three universal sections. The [law of the extension](../SectionConjecture/LogBound/Extension/Regular.lean) gives the functions $C$ and their specialization. Thus the local addition $\mathcal F(X,X')$ has vertical part $v+v'+C(Q,Q')$. Only a finite list of coefficients of algebraic equations and regular functions is needed to define this germ over the number field. No global presentation of the extension by equations is needed here.

Let $A(X)=D_2\mathcal F(X,0)$. Then $A(0)=1$ and the invariant forms are the rows of $A(X)^{-1}dX$. To see closedness directly, the vector fields given by the columns of $A$ commute. Differentiate the equality
$$
 \mathcal F(\mathcal F(X,U),V)=\mathcal F(\mathcal F(X,V),U)
$$
once in $U$ and once in $V$ at zero. The dual forms take constant values on this commuting basis, so their exterior derivatives vanish. Integrating radially as in trperiod 798–805 gives a primitive $\mathcal L$ with zero constant and identity linear term. Indeed for a closed form $\sum f_i(X)dX_i$ homogeneous of coefficient degree $a$, differentiation of $\sum X_i f_i/(a+1)$ recovers the form by Euler's identity. Associativity gives
$$
 A(\mathcal F(X,Y))=D_2\mathcal F(X,Y)A(Y).
$$
Hence $\mathcal L(\mathcal F(X,Y))-\mathcal L(Y)$ has zero derivative in $Y$ and equals $\mathcal L(X)$ by evaluation at zero. These are identities of power series in characteristic zero. The horizontal part of $\mathcal L$ factors through the base since the horizontal part of $\mathcal F$ does. On the vector kernel the group law is addition, hence $\mathcal L(0,v)=(0,v)$. Pulling the forms back by $l$ gives precisely the radial integral used for the arc.

Shrink the local ball so it is stable under addition and
$\|\mathcal L(X)-X\|\le C_0\|X\|^2$ with $C_0\|X\|<1$. This is possible by convergence and the linear terms of the two series. In the maximum norm $\|\mathcal L(X)\|=\|X\|$. For $X_n=[n!]X$ in these coordinates,
$$
 \|X_n\|=|n!|_p\|X\|,\qquad
 \left\|X_n/n!-\mathcal L(X)\right\|
 \le C_0|n!|_p\|X\|^2\longrightarrow0.
$$
For any regular group function $a$, Taylor expansion of $a-a(0)$ gives the limit $da_0$ applied to the horizontal logarithm. Its own quadratic constant may depend on $a$. The vertical coordinate of $X_n$ is the [section value](../SectionConjecture/LogBound/Extension/Sections.lean) of the factorial multiple, so its quotient has the vertical logarithm as limit. All evaluations can take place in a finite complete extension, enlarged for the coefficients of $a$ if necessary. The resulting limits remain valid in the ambient algebraic closure with its induced topology. This proves the two predicates [HasLog](../SectionConjecture/AbelianVarieties/Logarithm.lean) and [Logged](../SectionConjecture/LogBound/Extension/Relift.lean) for the integrated series.

By uniqueness and *LocalData.logged*, these are exactly the slots at $Q_D$. Explicitly, put $\iota E_D=[D]l(Q_D)-l(P)$. In the chart the logarithm on the kernel is the identity, so the horizontal and vertical entries before adding one are $z(P)/D$ and $(v_{\log}(P)+E_D)/D$ respectively. Here $v_{\log}(P)$ denotes the vertical logarithm of $l(P)$, even though its section coordinate is zero. The plus sign agrees with [Tuple.divide](../SectionConjecture/LogBound/Division/Relift.lean). For instance in the split additive extension with $l(x)=(x,x^2)$, $P=1$ and $D=2$, $E_D=-1/2$ and $(1+E_D)/D=1/4$.

### Passing to the coefficient statements

Each digit belongs to the fixed $F$. Each coefficient of the composite arc uses only finitely many coefficients of the fixed series because the parameter has zero constant term. Consequently **all** coefficients, at every level, belong to $F$. Once the subsequent finite ground extension is allowed, require it to contain the embedded $F$ by adjoining a finite set of generators. In the order of the construction, use the compositum of the original number field and the image of $F$ in the lower bound $E_1$ for the later ground extension $E$. This can be imposed independently of the multiple. The finite local field $L$ need never embed as a subfield of $E$. [Centre.on_ground](../SectionConjecture/LogBound/MarkedCentres/Receivers.lean) then fixes $\theta$ and the coefficients at every receiver.

For a scalar series $\sum a_m t^m$ the coefficient of $\epsilon^\ell$ at $\theta+\epsilon$ is
$$
 \sum_{n\ge0}\binom{n+\ell}{\ell}a_{n+\ell}\theta^n.
$$
Beyond the constant term its summands have norm at most $|\theta|_{\mathfrak p}^n$ by the chosen scaling. This proves convergence in the finite completion as well as the equality obtained by substituting in the finite jet algebra. For $\ell=0$ the result is the corresponding [tuple entry](../SectionConjecture/LogBound/Division/Tuple.lean), including the shift by one on both logarithm blocks. The other coefficients through $\ell=b-1$ vanish. The additional torus entries follow by regular substitution at the same point, as in [the local input](../SectionConjecture/LogBound/TorusCharts/Equations.lean). This verifies the local jet requirement. The estimates at the nearby sampled division and the continuation over the whole marked fibre are further steps.

## Coefficients and receiver error

Clear the constant factors identically at both centres. Let $D_v$ bound the number of logarithm factors in a monomial, uniformly in the division parameter. For $\ell\ne p$ the product of at most $D_v$ denominators of degrees at most $i$ costs at most $D_v\lfloor\log_\ell\max(1,i)\rfloor$ in valuation. In particular the degree where a denominator first appears matters. For $f\in I_D$ divide $f(X(t))$ by $(t-\theta)^b$.

* Away from $\mathfrak p$ the inverse denominator has integral coefficients.
* At $\mathfrak p$, integral division gives a remainder of degree less than $b$. One can divide modulo a uniformizer by $t^b$ and lift successively. Substitution $t=\theta+\epsilon$ identifies the remainder uniquely, since translation is an invertible triangular change on polynomials of degree less than $b$. The remainder is $f(X_Q)=0$ by the full constant jet and the equations. The quotient is integral in every degree.
* At infinity take the complex disk smaller than all $|\sigma\theta|$. Cauchy's estimate gives $\log^+|\sigma a_i|=O(D_{\rm div}^{C_1}+i)$ for the coefficients. No analytic vanishing at the conjugates of $\theta$ is used.

After truncation at $N=\lfloor k^2\rfloor$, the sum of finite-place slopes is bounded by a constant times $\sum_{j\le N}(\log j)/j=O((1+\log k)^2)$. This follows by charging a factor $j$ only from degree $j$ onward, expanding $\log j$ by prime factors. For descent to rational coefficients use one integral basis and its fixed inverse embedding matrix. The polynomial with prescribed constant jets at the conjugates of a fixed algebraic scalar exists by the Chinese remainder theorem and is rational by uniqueness and Galois invariance.

At $t_*=\theta$ the tail is bounded by $|\theta|_{\mathfrak p}^{N+1}$. The [division-point comparison](Proof-DivisionPoints.md) supplies the estimate $\exp(-k^{1+c})$ up to fixed losses for the candidate before truncation. Small dyadic division, the relift by a unit and the chosen coordinate changes have uniform local Lipschitz bounds. For $0<c''<\min(c,1)$ the actual differences can therefore be used as the errors with norm at most $\exp(-k^{1+c''})$ eventually. Recover $Q$ by the same étale inverse. After this step both evaluations use exactly

$$
T+l\big(Q_\varpi+\xi_A(\Delta)\big).
$$

The differences in the chosen division roots remain the prescribed offsets by uniqueness of small division and the vector kernel. The scalar jet ring has independent $y'$ slots. The displacement $\Delta$ is used in their evaluation and never differentiated as another jet variable.

At infinity the unperturbed arc centre is at $|t|=\exp(-c_* k^a)$. The omitted tail is at most $\exp(-\Omega(k^{2+a}))$ after reducing the constant in the exponent. The displacement and errors are $O(\exp(-C_{\rm err}k))$. Multiplication by $\exp(o(k))$ from the scalar derivatives still beats both flag tolerances in trperiod 1190–1207 when $C_{\rm err}$ is large. Apply stability at this point. Angles of the displaced subspaces after intersection could behave quite differently.

## From relative rows to a fixed spread

The path pairing in trperiod 1037–1080 and relativepaths identifies the tuple of rows $c_\mu$ with the coefficients in $v$ of

$$
P\big(\Omega^{-1}(\log_{B'}Y'-v)\big).
$$

It is the pairing with the symmetric power of the de Rham vector $(1,-v)$. In particular the variable of the row is $P$. No algebraicity assertion about the numerical logarithm in a fixed Betti basis is required. The same calculation with period matrix $2\pi\mathrm i\,\mathrm{id}$ supplies the torus rows. The derivative rows are algebraic by the connection. At step $i-R$, the map from $D_\mu$ onto jets of order less than $i$ is onto for $i\le R$. In centred coordinates the leading linear map is the invertible logarithmic differential, so its associated graded maps are invertible in degrees below $i$. These separate blocks give constant joint rank. Differentiating the vanishing conditions through order $i-1$ leaves the conditions through $i-2$ on a covariant derivative. This proves transversality including the two endpoint steps.

The compatible presentation uses the relative pair, the torus pair pulled back by the étale chart, sums, symmetric powers and twists ([M] 3354–3390, 4399–4443). Apply generation over the generic base. There is a further point to check before specializing at torsion. The limit argument in [M] 4828–4904 works near a generic point. Its proof computes finitely many minors, leading Laurent coefficients, pivots and inverses for the lattices and flag maps. In a horizontal trivialization in the deformation variable the coefficients used in this finite calculation are algebraic on the base, by successive differentiation with the connection. Remove poles and zeros of the nonzero leading coefficients. Coefficients that vanish identically at the generic point stay zero. The same elimination now has the same orders and specializes to the same residual maps everywhere on this open. Equality with the prescribed flag extends on a common open by algebraicity. Include the induced ranks for the kernel and the finitely many cuts used below, étaleness along the zero section and disjointness of the punctures.

After making the cover finite étale, delete the image of every failure set downstairs. This keeps a nonempty open by finiteness and the dimension of the excluded loci. Choose $T$ there as in the [marked fibre check](Proof-MarkedFibres.md). Later shrinks retaining all its lifts can be made principal on an affine neighbourhood. On compact subcharts near the lifts the finitely many nonzero leading coefficients have positive lower bounds. The holomorphic germs have a common smaller radius by compactness and local existence along the zero section. This supplies uniform Laurent power bounds for matrices and inverses. The argument concerns the fixed finite diagram. The growing level covers are obtained from its local systems by reduction over the same open. Their analytic radii are a separate issue treated in the marked fibre check.

## The diagonal and the omitted dimension

Use the same grid and rounding throughout. During transport all flags in the repeated-flag rule are identical. Switch to the active and dormant flags at the endpoint. With $w=2\eta$ the length formula is

$$
2\sum_j(J_{\rm band}-m_j)+2\eta h(F_1)+2(1-\eta)h(F_2).
$$

The two coefficient spaces have the same underlying lattice, roots and twist. At degree $j$ their markers are $m_0+j$ and $m_0+200j$. On the active flag lift each $P$ by its unique matching Taylor polynomials through order $R-1$, complete by the centred monomials, then attach the same coefficients in the second copy. Completing by the second copy alone splits the diagonal. The fixed-degree Taylor change and inverse are bounded before marker changes and polynomial afterwards. On the dormant flag use the graph **from the second copy into the first**. Its blocks after rescaling are $O(k^{-199j})$, so the graph operation and its inverse stay bounded. Strictness on the weight-graded pieces supplies triangular frames including the constant line, normalized by their leading weights. These give the two separate frame bounds required for equality of lengths.

On $P=0$ the active index falls from $R+j$ to $j$ and the dormant index is unchanged. On the quotient every active index is $R$, while the untwisted dormant sum is $W_d/2$ by Hodge symmetry. Thus for $q=\dim P$ and $L=2(J_{\rm band}-m_0)+2R$,

$$
|O_D|=|D_S|-2\eta R\dim D,\quad
|J|=qL-\eta W_d,\quad |M_2|=|O_D|+|J|.
$$

For $P(0)=0$ in the torsion splitting the omitted line is hit by the constant, has input weight zero and has untwisted Hodge index in $[0,d]$. Its contribution is at most $L+2(1-\eta)d$. This lower bound on the remaining length uses only the induced assignment.

**Optional uniform index for formalization.** The text allows any digit representatives. Choose $\theta^b$ for the zero class. Since $\dim A>0$, the initial digit vector is nonzero, uniformly bounded away from zero under all embeddings by finiteness. For small nonzero complex $t$ the linear term dominates the uniformly bounded tail. Then $Q(t)\ne0$ and some invariant holomorphic differential pairs nontrivially with $\log_A Q(t)$ by local invertibility. In the transported torsion splitting this is the constant coefficient of the corresponding Hodge-one row. Its $d$-th power hits the omitted line in index $d$. Higher indices vanish. This gives one index for every good arc slot even when the local target is zero. The displayed bound in the paper holds without making this choice.
