# The sharp universal type threshold for unimodality

*Companion to “Unimodality of type-two pure O-sequences”. 13 December 2026.*

**Theorem.** The largest type for which all pure $O$-sequences are unimodal, independently of codimension and socle degree, is two.

This answers the first unimodality question in [Migliore, Nagel and Zanello, *Pure O-sequences: known results, applications, and open problems*](https://arxiv.org/pdf/1204.5247#page=16) ([DOI](https://doi.org/10.1007/978-1-4614-5292-8_16)). The positive result at type two is proved in the companion note. Type one is the rank sequence of a single product of chains and is covered by Lemma 3 there. For the other direction we give explicit monomials and two first differences. No search computation is required.

In the 25 variables $x,y,z_1,\ldots,z_{23}$, put $Z=z_1\cdots z_{23}$ and take the divisors of the three monomials

$$
 A=x^{812}y^{405}Z,\qquad
 B=x^{405}y^{812}Z,\qquad
 E=(z_1z_2z_3z_4z_5)^{248}.
$$

Each has degree $1240$. Let $p_M(k)$ denote the number of degree-$k$ divisors of $M$ and write $D_M(k)=p_M(k)-p_M(k+1)$. For $k=792,810$ the individual counts for $A,B$ are constant from $k$ to $k+1$: after choosing any divisor of the part away from the largest exponent (degree at most $428$), the remaining power of that variable is forced and available.

Their gcd $C=x^{405}y^{405}Z$ satisfies $D_C(k)=2^{23}$ at both indices. Indeed, for each divisor of $Z$ of degree $s$, the number of exponent pairs in $[0,405]^2$ of sum $k-s$ decreases by one when $k$ increases by one, since $405\le k-s\le810$. The gcd of $E$ with either of $A,B$ has degree only five. Thus the rank numbers $h$ of the union satisfy

$$
 h_k-h_{k+1}=D_E(k)-2^{23}.
$$

By symmetry $D_E(k)$ is the coefficient of $q^{1240-k}$ in $(1-q^{249})^5/(1-q)^4$. As $249\le1240-k<498$, only two terms contribute:

$$
D_E(k)=\binom{1240-k+3}{3}-5\binom{1240-k-249+3}{3}.
$$

In particular

$$
D_E(792)=8\,420\,425>8\,388\,608=2^{23}>8\,329\,936=D_E(810).
$$

Hence $h_{792}>h_{793}$ but $h_{810}<h_{811}$. For any higher type, add one degree-$1240$ pure power in a fresh variable for each additional maximal monomial. Each such addition increases every positive-degree entry by exactly one and preserves both inequalities. $\square$

## Formalized variant

The Lean closure uses the same construction with the smaller largest exponent $804$ and adjacent indices. Explicitly, in 25 variables put $Z=z_1\cdots z_{23}$ and

$$
A=x^{804}y^{413}Z,\qquad B=x^{413}y^{804}Z,\qquad E=(z_1z_2z_3z_4z_5)^{248}.
$$

All three have degree $1240$. Their pairwise intersection $C=x^{413}y^{413}Z$ has $D_C(k)=2^{23}$ at $k=802,803$, while $A,B$ are flat at both steps and all intersections with $E$ vanish there. The five-chain formula gives

$$
D_E(802)=8\,390\,860,\qquad D_E(803)=8\,385\,005,
$$

so the union drops are

$$
h_{802}-h_{803}=2\,252>0,\qquad h_{803}-h_{804}=-3\,603<0.
$$

Thus $h_{803}<h_{802}$ and $h_{803}<h_{804}$. This variant is proved in `KiwiLean/R229/Sharp.lean` and combined with the positive theorem as `KiwiLean/R229.r229_ranked_closure`; see the [formalization scope](../../../formalization/R229-SCOPE.md).
