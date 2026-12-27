# §7 · The Zilber–Pink open and the fibre bounds for prefixes

[All mathematical checks](ProofChecks.md) · [From logarithms to points](Proof-LogToPoint.md) · [Proving the inputs](Phase2.md)

There are three dimension arguments here. The use of Zilber–Pink in [Lemma 7.3](../manuscript/layerfinite.tex#L122-L143) needs only non-density. The deduction of non-density from the pinned sequence theorem uses generic fibre dimensions. The pushdown in Theorem 7.5 uses finiteness. This note checks their different quantifiers.

## 1. The precise open used in Part I

In the manuscript $V\subset G$ is irreducible of dimension $e$ over $\overline{\mathbb Q}$, contained in no proper torsion coset. Hence its special closure is $G$. For an algebraic point $b$ let $G_b$ be the identity component of the closure of its cyclic group. Some multiple $mb$, $m>0$, lies in $G_b$, since the component group is finite. Dividing $mb$ inside $G_b$ shows $b\in\tau+G_b$ with $m\tau=0$. If $\dim G_b<\dim G-e$, every component of $V\cap(\tau+G_b)$ through $b$ has dimension at least zero and expected dimension strictly negative. The [maximal atypical theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Abelian-Zilber-Pink-Conjecture-September-24-2026/build/sections/01-introduction.tex#L33-L49) therefore excludes all such points on the open obtained by removing its finite list. The data of $G$ descend to a number field by finite presentation.

The [non-density theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Abelian-Zilber-Pink-Conjecture-September-24-2026/build/sections/01-introduction.tex#L59-L71) also suffices by itself. Remove the closure in $V$ of the union of intersections with torsion cosets of codimension at least $e+1$. The same cyclic argument gives the claim. For a closed abelian subvariety $A\subset G$ containing $V$, use $A$ as ambient when the torsion-coset hypothesis is given inside $A$. Cyclic closure in $G$ of a point of $A$ stays in $A$, and the closed embedding preserves dimensions and closures. This is [the relative formulation](https://github.com/AnabLab/section-conjecture/blob/bb4bd19e641fe8404516ac0bfb21614ca65e82a1/SectionConjecture/Inputs/AbelianZP.lean) and [`lem_zpopen_in`](https://github.com/AnabLab/section-conjecture/blob/bb4bd19e641fe8404516ac0bfb21614ca65e82a1/SectionConjecture/PartI/ZPOpen.lean#L47-L76). In [the slice application](https://github.com/AnabLab/section-conjecture/blob/bb4bd19e641fe8404516ac0bfb21614ca65e82a1/SectionConjecture/PartI/Omit.lean#L182-L216) the ambient is $H\times B$. The lower bound on cyclic dimensions is required only at algebraic points of the open. The logarithm theorem supplies the subsequent assertion at points over local fields.

## 2. The two affine fibre bounds

Consider the [lower](https://github.com/AnabLab/section-conjecture/blob/bb4bd19e641fe8404516ac0bfb21614ca65e82a1/SectionConjecture/Standard/FiberDimension.lean#L253-L278) and [upper](https://github.com/AnabLab/section-conjecture/blob/bb4bd19e641fe8404516ac0bfb21614ca65e82a1/SectionConjecture/Standard/FiberDimension.lean#L280-L304) statements over an arbitrary field $K$. For the algebra map $R\to S$ and $Z=V(P)$ put $B=S/P$ and $A=R/(P\cap R)$, writing contraction in this notation. Thus $A\hookrightarrow B$ are finite-type $K$-domains. The image of the generic point of $Z$ is the generic point of the image closure, and

$$
 n=\dim B-\dim A=\operatorname{trdeg}_{\operatorname{Frac} A}\operatorname{Frac} B.
$$

Outside this closure fibres are empty. At a prime $\mathfrak q$ of $A$ the fibre is homeomorphic, by the quotient and localization correspondences, to the spectrum of

$$
 B\otimes_A\kappa(\mathfrak q)
   =(A\setminus\mathfrak q)^{-1}(B/\mathfrak qB).
$$

The localization is essential. For the identity of the affine line the generic fibre has dimension zero, while quotienting by the zero ideal alone leaves the entire line.

### Every component at every prime

Let $Q$ correspond to a minimal prime of that fibre ring. It is already minimal over $\mathfrak qB$ in $B$. Any smaller prime containing $\mathfrak qB$ would contract to $\mathfrak q$ and survive localization. Thus $\operatorname{ht}_B Q\le\operatorname{ht}_A\mathfrak q$ by [`Ideal.height_le_height_add_of_liesOver`](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/RingTheory/Ideal/KrullsHeightTheorem.lean#L443-L455), whose last height is zero. Equivalently extend a system of parameters of $A_{\mathfrak q}$ to $B_Q$. Its ideal has radical $QB_Q$ by minimality, so Krull's height theorem gives the bound.

For a finite-type domain $D$ over $K$ one has $\dim D=\operatorname{ht}\mathfrak r+\dim(D/\mathfrak r)$. To see this choose a finite injective Noether normalization. Incomparability and going down over the normal polynomial ring identify the heights, and integrality identifies the quotient dimensions. In a polynomial ring in $s$ variables choose a maximal independent subset of the variable images modulo the contracted prime, say of size $r$. Localizing in those variables to their rational function field preserves every prime below the contracted prime. The latter becomes maximal since the remaining generators are algebraic in the quotient. Its height is $s-r$. Indeed the successive contractions to the first $j$ remaining variables, extended back, form a strict chain by algebraicity of each next image. The quotient had transcendence degree $r$.

Now the coordinate ring of the component is a finite-type domain over $\kappa(\mathfrak q)$ with fraction field $\operatorname{Frac}(B/Q)$. Its dimension is

$$
 \dim(B/Q)-\dim(A/\mathfrak q)
   = n+\operatorname{ht}_A\mathfrak q-\operatorname{ht}_B Q\ \ge n.
$$

This gives the bound for each component separately. For $K[x,y]\hookrightarrow K[x,z]$, $y\mapsto xz$, the fibre over the origin is a line although $n=0$.

### One open for all primes

Choose a transcendence basis $t_1,\ldots,t_n$ in $B$ from algebra generators over $A$. Each generator satisfies a monic equation over $\operatorname{Frac}(A[t])$. Invert one common nonzero denominator $h\in A[t]$ to obtain $B_h$ finite over $A[t]_h$. A lift of $h$ to $S$ defines the required open meeting $Z$. On every fibre the ring is finite over $\kappa(\mathfrak q)[T_1,\ldots,T_n]_{h(\mathfrak q,T)}$. If the polynomial becomes zero the fibre is empty. Otherwise its dimension is at most $n$ by incomparability, even if the specialized map has kernel.

**Where a stronger assertion needs care.** In [the suggested proof](https://github.com/AnabLab/section-conjecture/blob/bb4bd19e641fe8404516ac0bfb21614ca65e82a1/SectionConjecture/Standard/FiberDimension.lean#L288-L291), generic finiteness with arbitrary $t$ does not justify shrinking only $\operatorname{Spec}A$ to get finiteness over the entire affine space. For $A=K$, $B=K[x,x^{-1}]$, $t=x$ there is no base shrink and the missing origin rules out finiteness. To obtain that stronger version, choose [Noether normalization](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/RingTheory/NoetherNormalization.lean#L284-L295) of $B\otimes_A\operatorname{Frac} A$. Scale the normalization coordinates into $B$ by nonzero elements of $A$. The monic equations now have coefficients polynomial in the coordinates over $\operatorname{Frac} A$, so a single $a\in A\setminus\{0\}$ suffices. Then $B_a$ is finite over $A_a[t]$ and the spectrum map is surjective by lying over. It stays surjective after specialization, as nonempty fibres over fields remain nonempty after field extension. This produces dimension exactly $n$ over that base open.

For the scheme versions restrict to affine charts meeting the required component. An irreducible closed subset and a nonempty open part have the same dimension by the generic residue field formula. Intersecting a component with an open meeting it gives a component of the restricted fibre, by taking closures. Thus the source open of the weaker assertion already bounds every component through each of its points, including points on several components.

## 3. Prefix dimensions and a common exceptional locus

This verifies the geometric step of [the pinned prefix argument](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Abelian-Zilber-Pink-Conjecture-September-24-2026/build/sections/02-sequences.tex#L284-L311) in the coordinates of [`exists_prefix_fiber_bounds`](https://github.com/AnabLab/section-conjecture/blob/bb4bd19e641fe8404516ac0bfb21614ca65e82a1/SectionConjecture/Phase2/PrefixSequence.lean#L174-L200). Over an algebraically closed field let $e_\ell$ be endomorphisms of $G$ with

$$
 e_\ell^2=n e_\ell,\qquad e_j e_\ell=0\quad(j\ne\ell),\qquad
 \sum_\ell e_\ell=[n],\qquad n>0 .
$$

Write $P_\ell=\sum_{j\le\ell}e_j$, $Q_\ell=\sum_{j<\ell}e_j$, $Y_\ell=P_\ell X$ and $W_\ell=e_\ell G$. The images are closed by properness and the parents $Y_\ell$ are irreducible. Since $Q_\ell P_\ell=n Q_\ell$, the image $Q_\ell Y_\ell$ is $[n]$ of the previous parent, starting from a point. Multiplication is finite, so its image has the same dimension. Alternatively, for geometric points the fibres lie in finite torsion translates and the lower bound of §2 forces the dimension drop to be zero.

Put $\mu_\ell=\dim Y_\ell-\dim Q_\ell Y_\ell$. These integers are nonnegative and telescope to $\dim X$ for a nonempty list, since the final parent is $[n]X$. On a nonempty relative open of $Y_\ell$ every component through $y$ of the $Q_\ell$-fibre has dimension at most $\mu_\ell$. As $Q_\ell W_\ell=0$, this applies to every irreducible closed subset through $y$ of $Y_\ell\cap(y+W_\ell)$ by containment. Equality of these two fibres is unnecessary. In particular finite extra components of a kernel cause no problem. Each bad closed set pulls back to a proper closed subset of $X$ by $P_\ell$. A finite union stays proper by irreducibility. One generic sequence eventually avoids this union. This proves [the marked-point bound](https://github.com/AnabLab/section-conjecture/blob/bb4bd19e641fe8404516ac0bfb21614ca65e82a1/SectionConjecture/Phase2/PrefixSequence.lean#L319-L339), including at singular marked points.

## 4. Do the normalized points give precisely the pinned contradiction?

Use [the auxiliary sequence theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Abelian-Zilber-Pink-Conjecture-September-24-2026/build/sections/02-sequences.tex#L120-L178) as an input here. The two interfaces are [all high](https://github.com/AnabLab/section-conjecture/blob/bb4bd19e641fe8404516ac0bfb21614ca65e82a1/SectionConjecture/Phase2/PrefixSequence.lean#L347-L387) and [one low factor](https://github.com/AnabLab/section-conjecture/blob/bb4bd19e641fe8404516ac0bfb21614ca65e82a1/SectionConjecture/Phase2/PrefixSequenceLow.lean#L68-L118). The latter permits a list consisting solely of the low factor. In the all-high case an empty list would force $[n]=0$ and hence $\dim G=0$, excluded by the strict dimension bound.

* The field in both interfaces is an algebraic closure of $\mathbb Q$. Take an identification with $\overline{\mathbb Q}$. Endomorphisms represented on algebraic points are algebraic group maps because equality on points detects equality of morphisms on the reduced varieties and their products.
* Use $G$ as ambient for each high factor. For the low factor use $W_0$ itself. The hypothesis $Y_0\subset W_0$ puts its points and parent there and gives the same local dimensions. Every proper torsion coset in $W_0$ is a torsion coset in $G$ of smaller dimension than $W_0$. The stated avoidance therefore suffices. All the $W_\ell$ are nonzero by the nonvanishing assumptions.
* Put $H_{i\ell}=R_{i\ell}^2$. Scale separation and all high growth conditions follow. The fibre and upper norm bounds hold after discarding one finite prefix. The lower bounds for fixed homomorphisms are allowed to depend on the homomorphism. For a map $f:G\to A$ nonzero on $W_\ell$, choose $r:A\to G$ with $rf$ nonzero there. Indeed a rational retraction onto $f(G)$ and a rational section of $G\to f(G)$ exist by complete reducibility. Clear denominators. Then $(rf)e_\ell\ne0$, and boundedness of $r$ on height spaces gives the required lower bound for $f$.
* The [height norm assumptions](https://github.com/AnabLab/section-conjecture/blob/bb4bd19e641fe8404516ac0bfb21614ca65e82a1/SectionConjecture/Phase2/HighScales.lean#L27-L35) compare the square norm to the height of a projective immersion up to fixed constants and additive errors. Apply them at multiples $[m]x$ and $[-m]x$, add, and divide by $2m^2$. The additive errors disappear and the symmetrized ample height gives a canonical height up to fixed normalization. This gives two uniform norm inequalities for points. They hold for rational combinations by clearing denominators, then for real combinations by continuity on each finite list. This last step keeps the same constants even for points of unbounded degree. On $W_0$ one can use the restricted polarization. See also [the height comparison on sums](https://github.com/AnabLab/section-conjecture/blob/bb4bd19e641fe8404516ac0bfb21614ca65e82a1/SectionConjecture/Phase2/RealCalculus.lean#L122-L135).

Let $P=\sum_a z_a E_a$ for the given limit of [rational projector coefficients](https://github.com/AnabLab/section-conjecture/blob/bb4bd19e641fe8404516ac0bfb21614ca65e82a1/SectionConjecture/Phase2/ScaledProjectors.lean#L25-L41). Each rational projector, after clearing a denominator $N$, maps points into its abelian subvariety and restricts to multiplication by $N$ there. By density of points these are morphism identities, so it is idempotent over $\mathbb Q$ after division and its complex Lie rank is at most $d$. Idempotence and vanishing of all $(d+1)$-minors persist under the real coefficient limit. Linear independence of the $E_a$ is unnecessary.

In the product $\mathcal A$ of the indicated ambients use

$$
 j(x)=(e_\ell x)_\ell,\qquad
 \rho((u_\ell)_\ell)=n^{-2}\sum_\ell e_\ell u_\ell.
$$

Include the low coordinate in $G$ when applying $e_0$. Then $\rho j=1$ in the isogeny category. On the product $W=\prod W_\ell$, $j\rho=1$ as well since $e_\ell$ acts as $[n]$ on its own image and kills the other images. Thus $\dim W=\dim G$, and $jP\rho$ is idempotent with Lie image $V\subset\operatorname{Lie} W$ of codimension at least $\dim G-d>\sum\mu_\ell$.

For $q_i=(y_{i\ell}/R_{i\ell})_\ell$ the $\ell$-th coordinate of $n^2(1-jP\rho)q_i$ is exactly

$$
 \frac{n^2 y_{i\ell}}{R_{i\ell}}
   -\sum_{a,j}\frac{z_a}{R_{ij}}e_\ell E_a e_j y_{ij}
$$

in the real height space. This is the stated convergence hypothesis after the uniform norm comparison. The orthogonal projector $\Phi$ with kernel $V$ satisfies $\Phi=\Phi(1-jP\rho)$ by the [faithful Lie action and real homomorphism calculus](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Abelian-Zilber-Pink-Conjecture-September-24-2026/build/sections/02-sequences.tex#L32-L82). It is bounded on height spaces, so $\Phi q_i\to0$. This contradicts the pinned theorem. The calculation does not require the limiting $P$ to be orthogonal in the new product metric.

## 5. The pushdown in the number-field argument

For [the omission step](https://github.com/AnabLab/section-conjecture/blob/bb4bd19e641fe8404516ac0bfb21614ca65e82a1/SectionConjecture/PartI/OmissionLevel.lean#L18-L51), let $\pi$ be finite and let the base locus be irreducible with generic point $\eta$. A component of the inverse image missing the fibre at $\eta$ maps into a proper closed subset. On a component dominating the locus, its generic point is the only point in it over $\eta$ by incomparability for integral extensions. Removing any proper closed subset of this component therefore removes a set with proper closed image. There are finitely many components. This is the required simultaneous pushdown, with no use of generic fibre dimension for arbitrary maps.

The checks above assume the stated pinned results. They do not supply Lean proofs of the auxiliary sequence theorem or of either affine dimension lemma.
