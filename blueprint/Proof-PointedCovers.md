# A second route from the abelian conclusion to the full section

[Corollary 9.4](../manuscript/genapp.tex#L115-L149) uses the finite
fibre lemma. [The original route](Proof-LogToPoint.md#6-one-global-conjugator)
is useful under hypotheses restricted to a particular curve. Here
is an independent check for the **full** number-field theorem. It uses
the earlier diagonal conclusion again on each pointed cover. The
hypothesis has to be available for all those curves.

## 1. Exactly what suffices

Fix a number field $K$ and one prolongation $V$ of a place $v$
above 3. For a smooth proper geometrically connected $X/K$ of genus
at least two write
$$
 1\longrightarrow\Delta\longrightarrow\Pi
  \longrightarrow G_K\longrightarrow 1 ,
 \qquad \Delta'=\overline{[\Delta,\Delta]} .
$$
Write $D_V$ for the decomposition subgroup in $G_K$. Assume that
for every such curve and continuous full section $s$ there are
$x\in X(K)$, a point section $t=t_x$ and $a_V\in\Delta$ with
$$
 a_Vt(g)a_V^{-1}s(g)^{-1}\in\Delta'\qquad(g\in D_V).
$$
All geometric coefficients are retained in this congruence. The
place is odd. Keeping only the 3-primary part of the geometric
abelianization could miss prime-to-3 torsion.

[The intermediate diagonal conclusion](../SectionConjecture/PartI/Main.lean#L9854-L9895)
gives this for every odd $V$ before the last passage to full
conjugacy. It is available afresh on each pointed cover under the
same hypotheses on the proof. The [local theorem and abelian
Zilber–Pink input](../SectionConjecture/Inputs/OpenAI.lean#L22-L41)
are universal, as are [finiteness for abelian varieties over number
fields](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV/Statement/Finiteness.lean#L25-L35)
and [the logarithm bound under investigation](../SectionConjecture/LogBound/Statement.lean#L18-L40).
A new curve may have a new tower prime and test level. This argument
is conditional on that intermediate conclusion with its stated
arithmetic and geometric inputs. It uses no instance of the full
surjectivity assertion on any cover.

## 2. Reapply the conclusion on one cover

Let $U$ be any open normal subgroup of the **arithmetic** group $\Pi$.
Put $D=U\cap\Delta$ and $B=D\,s(G_K)$. The section normalizes $D$,
so $B$ is a subgroup, compact and hence closed. It contains $s(G_K)$,
has $B\cap\Delta=D$ and has finite index $[\Delta:D]$, so it is open.
The corresponding connected finite étale cover $f:Y\to X$ is
geometrically connected since $\Delta$ acts transitively on $\Pi/B$.
Its genus is $1+[\Delta:D]\,(g_X-1)\ge2$. The full section corestricts
to a continuous splitting $s_Y$ of $B\to G_K$.

For the [function-field convention](../SectionConjecture/Curves/Pi1.lean#L26-L88), work in a
common algebraic closure $\Omega$ of $K(X)$ and $K(Y)$. The field
$K(Y)$ is fixed by the preimage of $B$. Its constant field is $K$.
Curve places restrict to curve places across this finite extension
and each has prolongations. For a valuation of $\Omega$ above one,
the inertia group over $K(X)$ fixes $K(Y)$ since its image in $\Pi$
is trivial. Its intersection with the absolute group over $K(Y)$ is
the inertia group there by the residue-action definition. Hence these
inertia groups agree. Their union over prolongations is already
conjugation invariant over $K(X)$. Its closed generated subgroup
is therefore the same in both absolute groups, with the induced
Krull topology. This identifies $\pi_1(Y)$ with $B$ over $G_K$
and the geometric group with $D$. Restricting valuations also
shows that a point section upstairs maps to a point section of
the image point. With different choices of algebraic closure
transport along an isomorphism and use the corresponding $V$.

Apply §1 to $(Y,s_Y)$. This gives $y\in Y(K)$ and a point section
whose image $t'$ in $\Pi$ takes values in $B$. Its local congruence
is modulo the closed commutator of $D$, which maps into $\Delta'$.
Consequently $t'$ and $t$ are conjugate modulo $\Delta'$ on
**the same** $D_V$, by comparing each with $s$.

## 3. Identify the point and take the intersection

Embed $X$ in $J_X$ by the Abel map based at $x$. Pulling back
multiplication by $n$ gives an abelian geometric test for every
$n\ge1$. At $x$ its division torsor contains 0. A conjugacy on
$D_V$ modulo $\Delta'$ preserves the class of that torsor, so the
Kummer class of $[f(y)-x]$ at $v$ vanishes for every $n$.
Thus
$$
 [f(y)-x]\in\bigcap_{n\ge1} nJ_X(K_v)=0 .
$$
Indeed take an open subgroup identified by the formal logarithm
with a finite free $\mathbb Z_3$-module. Its index $m$ is finite
by compactness. The terms $n=m3^j$ lie in $3^j$ times that module.
A principal divisor $f(y)-x$ on distinct points would yield a
degree-one function on a positive-genus curve. Hence $f(y)=x$,
first locally and then over $K$.

The two **global** point sections $t'$ and $t$ now lie above the same
rational point. They are conjugate on $G_K$ by one $a\in\Delta$.
Indeed two prolongations are conjugate. Correct the conjugating
element by the source decomposition group to kill its action on
constants, possible since the point is rational. Lifts above a
given $g$ in that decomposition group differ by inertia. Compare
[the point-section comparison](../SectionConjecture/PartI/Main.lean#L292-L329).
It follows for all $g\in G_K$ that
$$
 at(g)a^{-1}s(g)^{-1}=t'(g)s(g)^{-1}\in B\cap\Delta=D\subset U .
$$

Let $C_U\subseteq\Delta$ be the set of $a$ giving the congruence
modulo $U$ for all $g$. These sets are nonempty, closed and satisfy
$C_U\cap C_{U'}=C_{U\cap U'}$. Compactness produces one element
in their intersection. Open normals separate points in $\Pi$,
so this element gives full conjugacy, as in
[the compactness lemma](../SectionConjecture/PartI/Main.lean#L10500-L10537). There is no
compatibility requirement on the points $y$ as $U$ varies.

The same local Kummer test proves injectivity for two rational
points with conjugate point sections. Existence of each point section
is the splitting by the rational point, independent of the
prolongation up to geometric conjugacy. This is the full
[bijectivity statement](../SectionConjecture/Curves/Pi1.lean#L82-L104) conditional on §1.
Nothing here extends the reduction to a section that only takes
values in a geometrically metabelian quotient. In particular the
corestriction to a full section on $Y$ was essential.

## 4. Two scope checks

The smooth completion of $y^2=x(x-1)(x-2)(x-3)(x-4)$ has genus
two. For $W_i=(i,0)$ and $Q=\infty$ the divisor of $x-i$ is
$2W_i-2Q$, and $[W_i-Q]$ is nonzero since the genus is positive.
This rational 2-torsion class has compatible $\ell$-divisions
over $\mathbb Q$ for **every odd** $\ell$, by using the class
itself at all stages. In each such pro-$\ell$ abelianization
the point sections are conjugate. Full geometric abelianization
separates them even at every odd place by §3. Moreover $dx/y$
has divisor $2Q$, so the unlifted canonical test
$[(2g-2)P-K_X]$ also gives the same value for all these points.
The extra tests on covers in the diagonal argument matter.

A fixed open subgroup and a sequence of varying opens have different
consequences. If a full section over a number field or a finite
extension of $\mathbb Q_q$ centralizes a geometric element $a\ne1$
over an open subgroup $H$ of the absolute group, choose an open
normal $U$ missing $a$. Put $D_0=U\cap\Delta$ and
$D=\langle a\rangle D_0$. This is an open subgroup of $\Delta$
stable under $s(H)$ and has a finite cyclic quotient detecting $a$.
The cover corresponding to $D\,s(H)$ over the field of $H$ has
geometric group $D$. The image of $a$ in its abelianization is
nonzero and fixed by $H$. But that abelianization is the product
of the Tate modules of its Jacobian, whose rational torsion over
that field is finite. This is impossible. One must pass to $D$
before abelianizing, since $\Delta^{\rm ab}$ might lose $a$.

Thus equality on a fixed open subgroup extends to equality on
the whole group by taking the normal core and comparing conjugations
on it. In contrast, if the open may depend on $U$, *any* two
continuous sections agree modulo $U$ on the intersection of the
kernels of their reductions. This is why §3 keeps all $g$ at
each fixed $U$.
