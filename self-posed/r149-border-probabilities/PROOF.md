# Algebraic independence of the limiting border distribution

**Research draft, 12 December 2026.** Proposed strengthening of [Kiwi Wave 44.5](../../results/enumerative-combinatorics/wave-44-5-unbordered-word-limit-transcendence/PROOF.md). No external review or formal verification.

Write $B(w)$ for the set of positive proper border lengths of a word, meaning lengths at which its prefix and suffix agree. A finite set $S$ is admissible for an alphabet of size $q$ if it is empty or, putting $b=\max S$, some word $u$ of length $b$ satisfies $B(u)\cup\{b\}=S$. These are the only possible sets, by taking the longest border. Let $W_n$ be uniform on words of length $n$.

**Theorem.** The numbers
$$
p_{q,S}=\lim_{n\to\infty}\Pr(B(W_n)=S)
\qquad(q\ge2,\ S\text{ admissible for }q)
$$
exist, are positive and are jointly algebraically independent over $\overline{\mathbb Q}$. This includes comparisons between multiplicatively dependent alphabet sizes.

In particular, with $\max\varnothing=0$, the limiting probabilities $\lambda_q(b)$ of $\max B(W_n)=b$ are jointly algebraically independent over **all** $q\ge2$ and $b\ge0$. Indeed they sum disjoint nonempty finite groups of the displayed numbers. The groups are nonempty since a constant word of length $b$ supplies a type for every $b>0$. More generally any finite list of finite algebraic linear combinations of the atoms is algebraically independent precisely when the coefficient rows are linearly independent, by invertible linear change of variables. Infinite sums such as the expected longest border are outside this conclusion.

[Holub and Shallit, §4.2](https://arxiv.org/abs/1509.05240) give iterated formulas at lengths zero and one and mention the difficulty of extending them. The formula below for all lengths uses the older autocorrelation recurrence of [Guibas and Odlyzko, *Periods in strings*, §7](https://doi.org/10.1016/0097-3165(81)90038-8), reviewed in [Rivals and Wang, Theorems 17 and 21 and equation (5)](https://arxiv.org/abs/2405.09393v3). We claim no priority for the recurrence or limits. The new proposal is the simultaneous arithmetic conclusion. Its key is that even the binary autocorrelation polynomials with a common positive zero can be distinguished under squaring.

## The scalar equations

Fix $q,S,u,b$ as above. For $S=\varnothing$ take $b=0$ and $u$ empty. Write $M$ for the number of choices of $u$. Put
$$
C(z)=\sum_{k\in S} z^{b-k},\qquad
D(z)= C(z)+\frac{z^b}{1-qz},\qquad
G(z)=\sum_{n>b} F_u(n) z^{n-b},
$$
where $F_u(n)$ counts words whose longest proper border is exactly the word $u$, with the empty case counting unbordered words. Then
$$
1+G(z)=D(z)(1-G(z^2)). \tag{1}
$$

Indeed $D-1$ counts words of length $n>b$ with $u$ at both ends, weighted by $z^{n-b}$. Overlap by $k>0$ is possible exactly for $k\in S$ with $k<b$. For $b=0$ this simply counts all nonempty words. If a larger proper border exists, choose the shortest one of length $t>b$, say $v$. Its own longest proper border is $u$, since all shorter borders of the full word are precisely the proper borders of $v$. Conversely two copies of such a $v$ at opposite ends give this shortest larger border whenever they fit. In the disjoint case they contribute $z^{2(t-b)}z^b/(1-qz)$ per $v$. In the overlapping case $2t-n$ is a proper border of $v$, hence in $S$, and each such overlap determines a unique word. Their contribution is $z^{2(t-b)}C(z)$. This proves (1), which uniquely determines $G$ with $G(0)=0$, independently of the chosen $u$.

We have $F_u(n)\le q^{n-b}$ by fixing the prefix, with strict inequality for some $n$ (at $n=2$ if $b=0$, or at $n=2b$ otherwise). Hence $G(q^{-2})<1/(q-1)\le1$. Equation (1) gives a genuine simple pole at $1/q$, with no other singularities for $|z|<1/\sqrt q$. Extracting coefficients after subtracting the pole gives
$$
p_{q,S}=M q^{-2b}(1-G(q^{-2})).
$$
For an explicit series set $x_j=q^{-2^{j+1}}$. Then
$$
G(q^{-2})=\sum_{j\ge0}(-1)^j(D(x_j)-1)\prod_{i<j}D(x_i).
$$
This follows by iteration since $D(z)=1+O(z)$ and $G(z)=O(z)$ near zero. Summing the resulting finite collection of series over $S$ of maximum $b$ gives $\lambda_q(b)$.

## Positive zeros separate the types

Write $P(z)=(1-qz)D(z)$. For $b=0$ this is 1. For $b>0$ put $c(x)=\sum_{k\in S}x^{k-1}$. A zero $z=1/x$ of $P$ with $x>1$ satisfies
$$
(q-x)c(x)=1. \tag{2}
$$
In particular $x<q$. For $q\ge3$ we have $x\ge q-1>\sqrt q$, and at least one root exists by continuity.

For $q=2$ the types $S=\{1\},\{2\}$ give $P=1-z,(1-z)^2$ respectively. For $b=2$ and $S=\{1,2\}$, (2) gives $x=(1+\sqrt5)/2$. For $b\ge3$, (2) implies
$$
(2-x)x^{b-1}\le1,\qquad x^{b-1}\ge 1+x+\cdots+x^{b-2},
$$
where the second inequality follows by multiplying by $x-1$ and simplifying. Thus $x\ge(1+\sqrt5)/2>\sqrt 2$. A root exists since $(2-x)x^{b-1}$ exceeds 1 just to the right of 1 and vanishes at 2.

These facts show that **all** positive zeros in $(0,1)$ lie in $(1/q,1/\sqrt q)$. In particular the pole of $G$ propagates without cancellation by (1) to $q^{-1/2^j}$ for every $j\ge0$. The equation gives meromorphic continuation to the disk by repeated enlargement of the radius. Thus $G$ is nonrational.

At any solution of (2) with $b\ge2$ we have
$$
x^k>1+x+\cdots+x^{k-1}\qquad(1\le k\le b-2).
$$
For $q\ge3$ this follows from $x\ge2$, and for $q=2$ from the preceding inequality by division and dropping strictly positive terms. Thus distinct types of the same length cannot share such a root, by comparing the highest differing coefficient of $c$.

If a type of smaller length shares the root, its polynomial is at most $1+\cdots+x^{b-2}$, whereas $c(x)\ge x^{b-1}$. Equality requires $q=2$, $S=\{b\}$, and the shorter type $\{1,\ldots,b-1\}$ with $b\ge3$. At $z=1$ the first $P$ then vanishes and the second does not, since $P(1)=1-(q-1)|S|$. The three binary types with no zero in $(0,1)$, including the empty type, likewise have distinct orders at 1.

## No quotient is a rational coboundary

Take any finite list of distinct pairs $(q,S)$, and introduce one variable $z_p$ per prime dividing the alphabet sizes. Set $m_q=\prod_p z_p^{v_p(q)}$. We show that for distinct indices $i,j$,
$$
\frac{D_i(m_{q_i})}{D_j(m_{q_j})}\ne \frac{R(\mathbf z^2)}{R(\mathbf z)}
\quad\text{for every nonzero rational function } R\text{ over }\mathbb C. \tag{3}
$$
Here squaring is coordinatewise. If such an identity holds, substitute $z_p=t^{w_p}$ with positive integer weights and write $d_q=\sum_p w_p v_p(q)$. The weights can be chosen in any open cone avoiding finitely many hyperplanes to keep distinct monomials of the numerator and denominator of $R$ distinct. This gives a one-variable quotient $r(t^2)/r(t)$.

For any $0<a<1$, the sum of its orders along $a^{2^k}$ for $k\in\mathbb Z$ vanishes by telescoping. Its order at 1 also vanishes. For equal alphabet sizes, the positive zeros of $P(t^{d_q})$ in $(0,1)$ lie in an interval meeting each such orbit at most once. The preceding separation, including the order at 1, proves (3) in this case.

For distinct alphabet sizes with nonproportional prime exponent vectors, take the weights close in direction to $(\log p)_p$. The positive poles $a_q=q^{-1/d_q}$ then have nearly equal negative logarithms in ratio, while all positive numerator zeros in $(0,1)$ have negative logarithms strictly between half and all of the corresponding pole's negative logarithm. Since there are finitely many zeros, one may keep them strictly between half and all of **either** pole's negative logarithm. Avoid also the hyperplane on which the poles coincide and keep their log ratio between $1/2$ and $2$. The orbit of one pole now has nonzero order sum.

Finally suppose the vectors are proportional and the alphabet sizes distinct. The poles have a common modulus $a=q_i^{-1/d_{q_i}}=q_j^{-1/d_{q_j}}$, with different counts $d_{q_i},d_{q_j}$. No root of either $P(t^{d_q})$ can have modulus $a^{2^k}$ for any integer $k$. Indeed take a prime $p$ common to the alphabet sizes. The constant and leading coefficients of both polynomials are $p$-adic units, since the leading coefficient of $P$ for $b>0$ is either 1 or $1-q$. Thus all roots and their complex conjugates are units at every place above $p$ (by the ultrametric inequality applied also to the reciprocal polynomial). The product of a root and its conjugate cannot be a strictly negative rational power of $q_i$.

Let $N_k(r)$ sum the orders of $r$ on the circle of radius $a^{2^k}$. Then $N_k(r(t^2)/r(t))=2N_{k+1}(r)-N_k(r)$. Its sum weighted by $2^k$ is zero, since there are only finitely many nonzero terms. On the left of (3) only $k=0$ contributes, with a nonzero difference of pole counts. This proves (3) in every case.

## Independence and specialization

Write $Y_i=G_i(m_{q_i})$ and $\sigma h=h(\mathbf z^2)$. Equation (1) gives
$$
\sigma Y_i=A_iY_i+B_i,\qquad A_i=-1/D_i(m_{q_i}),\quad B_i=1+A_i.
$$
No such equation has a rational solution. Otherwise specialize to the monomial curve above. A rational solution there cannot have a pole at zero by comparing orders, and must equal $G_i(t^{d_{q_i}})$ since the difference satisfies the homogeneous equation with multiplier $-1$ at zero (compare the first nonzero coefficient). This contradicts the infinitely many positive poles.

Suppose a polynomial relation over $\mathbb C(\mathbf z)$ exists. Choose a monic one $H$ with least leading monomial in graded lexicographic order, say $X^\mu$. Applying $\sigma$ to its coefficients and substituting $A_i X_i+B_i$ produces another relation with the same leading monomial. By subtraction and minimality,
$$
H^\sigma(AX+B)=A^\mu H(X).
$$
Pick $i$ with $\mu_i>0$, and put $\nu=\mu-e_i$. No other $X^{\nu+e_j}$ can occur, since comparison of its coefficient $h\ne0$ in top degree would give $\sigma h/h=A_i/A_j$, excluded by (3). Comparing the coefficient $g$ of $X^\nu$ now gives
$$
\sigma g+\mu_i B_i=A_i g.
$$
Thus $-g/\mu_i$ is a rational solution, a contradiction.

Apply [Adamczewski and Faverjon, *Mahler’s method in several variables and finite automata*, Corollary 3.5](https://faverjon.perso.math.cnrs.fr/AdamczewskiFaverjon_MahlerFiniteAutomata.pdf) to the vector $(1,Y_1,\ldots,Y_s)$ with transformation $2I$ and $\alpha_p=p^{-2}$. The series converge near zero with rational coefficients and converge at $\alpha$. The system matrix has first row $(1,0,\ldots,0)$ and remaining diagonal entries $A_i$, with $B_i$ in the first column and zeros elsewhere. It is defined and invertible throughout the orbit since $0<m_q(\alpha^{2^k})<1/q$.

For admissibility (Definition 5.1) take $\rho=2$. The transformation has powers $2^k I$, and $\log|\alpha_p^{2^k}|=-2^{k+1}\log p$. Every nonzero analytic germ is eventually nonzero along the orbit. Indeed the monomial of smallest weight $\sum n_p\log p$ in its support is unique by prime factorization and dominates by absolute convergence. After division by this monomial, the other terms tend individually to zero and are dominated by their absolute values at any sufficiently late fixed orbit point in the polydisk of convergence.

The corollary equates the transcendence degree of the values over $\overline{\mathbb Q}$ to that of the functions over $\overline{\mathbb Q}(\mathbf z)$, which we proved to be $s$. The invertible affine changes giving $p_{q,S}$ finish the proof.

## Checks and scope of the search

Running `python3 self-posed/r149-border-probabilities/check.py` from the repository root compares (1) with exhaustive counts for $q=2,3,4$ through lengths 14, 10 and 8 respectively (1,054 coefficients). The iterated series reproduces the six binary masses tabulated by Holub and Shallit in §5 to within one unit of the last printed decimal. These are consistency checks only.

The comparison checkout of *solved-conjectures* contains a distinct finite overlap problem about Litt's game. Searches of the Kiwi catalog, the Holub–Shallit citation list indexed by OpenAlex, and the papers above located no joint arithmetic result. Two related 2026 records concern [the distribution of longest overlaps](https://doi.org/10.5281/zenodo.25038032) and [endpoint laws](https://doi.org/10.5281/zenodo.25032312). The [Adamczewski–Faverjon addendum, Theorem A.1](https://faverjon.perso.math.cnrs.fr/AdamczewskiFaverjon_Addendum_MahlerFiniteAutomata.pdf) already treats transcendental Mahler values at pairwise multiplicatively independent arguments. Here many different types share one argument, and distinct arguments can be powers of the same number. The novelty search was limited, with some further keyword queries rate-limited. Joint independence is a proposed extension, not a separately sourced conjecture.
