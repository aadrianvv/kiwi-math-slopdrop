# The sharp constant four in Newman's inequality

Research manuscript, 14 December 2026. This is a complete argument (not independently refereed) for the conjecture of P. Borwein and T. Erdélyi stated after Theorem 2.1 in [The $L_p$ version of Newman's inequality for lacunary polynomials](https://people.tamu.edu/~terdelyi/papers-online/Lpnewman.pdf#page=2) ([Proc. Amer. Math. Soc., 1996](https://doi.org/10.1090/S0002-9939-96-03022-5)), and also in [Newman's inequality for Müntz polynomials on positive intervals](https://people.tamu.edu/~terdelyi/papers-online/positive.pdf#page=2). They cite Frappier’s earlier factor $8.29$. See [source and scope notes](SHARP-PRIOR-ART.md). The argument here replaces comparison of the two extreme levels by integration over **all** intermediate levels.

**Theorem.** For any finite set $\Lambda$ of distinct nonnegative real numbers and any real or complex polynomial of the form $P(x)=\sum_{\lambda\in\Lambda}c_\lambda x^\lambda$,
$$
\boxed{\quad
\|xP'(x)\|_{\infty,[0,1]}
\le 4\left(\sum_{\lambda\in\Lambda}\lambda\right)\|P\|_{\infty,[0,1]} .
\quad}
$$
The value of $xP'(x)$ at zero is the continuous limit. The factor $4$ is best possible uniformly in $\Lambda$; for each fixed set with positive sum the optimal factor is strictly smaller.

## 1. A zero count

For a nonzero sum of real exponential blocks $p_j(t)e^{b_jt}$, in **increasing** order of distinct real $b_j$, with $p_j$ nonzero and of degree at most one, form the following list of signs:

* a constant block gives the sign of its coefficient;
* a linear block of slope $d$ gives $(-\operatorname{sgn}d,\operatorname{sgn}d)$.

The number of real zeros, counted with multiplicities, is at most the number of sign changes in this list. Indeed divide by the first exponential and differentiate. This removes the first sign, and all later blocks retain their leading signs. For a linear first block one sign change is lost, so Rolle's theorem suffices. For a constant first block the same holds if a sign change is lost. Otherwise the divided sum and its derivative have the same sign near $-\infty$, so if the sum has a first zero there is also a derivative zero strictly before it. This pays for the absence of a lost sign change. The count follows by induction on the list length, starting with a constant times one exponential. The sums have fixed nonzero signs sufficiently far out at both ends, by the extreme terms.

## 2. The extremal exponential polynomial

Adjoin the exponent zero if necessary, put $0=\lambda_0<\lambda_1<\dots<\lambda_n$, $S=\sum_{j=1}^n\lambda_j$, and assume $n\ge1$ since constants are trivial. Write
$$
U=\operatorname{span}_{\mathbb R}\{e^{-\lambda_jt}:0\le j\le n\},
\qquad
V=\operatorname{span}_{\mathbb R}\{e^{-\lambda_jt}:1\le j\le n\}.
$$
The variable is $t=-\log x$ on the compactified half-line $[0,\infty]$, and evaluation at $\infty$ means the limit, i.e. the constant coefficient.

There is a unit-supremum-norm $T\in U$ with alternating values $(-1)^i$ at $n+1$ successive points. To see this directly, take a best uniform approximation to $e^{-\lambda_n t}$ from the span of the first $n$ terms (it exists by finite dimensionality). If the nonzero residual has fewer than $n+1$ alternating contacts with its two norm bounds, partition its contact set into at most $n$ successive constant-sign blocks. The two signs have disjoint compact contact sets, so there are only finitely many switches. Place a finite site in each switch gap and add distinct negative sites to reach $n-1$ sites. A nonzero combination of the first $n$ terms vanishing at these sites exists; by §1 its zeros there are simple and it has no others, not even a zero at $\infty$ since that would remove the constant term. Orient it to agree with the residual's sign at all contacts. Subtracting a sufficiently small positive multiple then strictly reduces the norm, by compactness. This contradiction proves alternation after normalization and choice of sign.

Both endpoints must occur: each interior contact is a zero of $T'\in V$, which has at most $n-1$ real zeros. Thus
$$
0=t_0<t_1<\cdots<t_{n-1}<t_n=\infty,\qquad T(t_i)=(-1)^i .
$$
The $n-1$ finite interior contacts exhaust the zeros of $T'$, and $T$ is strictly monotone between successive contacts. In particular $M=-T'(0)>0$. This is the maximum absolute derivative at zero among real members of $U$ of norm at most one. Otherwise a strictly subunit-norm multiple of a competitor could match $T'(0)$. Its difference from $T$ would have $n$ distinct finite zeros in the alternating intervals, so its derivative would have at least $n-1$ intervening zeros in addition to zero at $t=0$, impossible.

## 3. A level-set trace bound

Fix any $-1<y<1$. The equation $T(t)=y$ has $n$ distinct finite roots $x_1,\ldots,x_n$, one in each open alternating interval, and $T'(x_i)\ne0$. Let $h_i\in V$ be the cardinal function with $h_i(x_j)=\delta_{ij}$, well-defined by §1. Differentiation on $V$ has eigenvalues $-\lambda_1,\ldots,-\lambda_n$ and in the cardinal basis its matrix has entries $h_i'(x_j)$ in row $j$, column $i$. Thus
$$
\sum_{i=1}^n h_i'(x_i)=-S. \tag{1}
$$

For each $i$, put
$$
f_i(t)=\frac{T(t)-y}{T'(x_i)},\qquad
F_i(t)=f_i(t)-(t-x_i)h_i(t).
$$
All $n$ coefficients of $h_i$ are nonzero and alternate in sign, since $h_i$ has $n-1$ distinct real zeros. Consequently the sign list for $F_i$ has $n$ linear blocks giving one change each and **no** changes between consecutive pairs: the slopes are the negatives of the alternating coefficients of $h_i$. The last block, a constant at exponent zero, adds at most one change. Hence $F_i$ has at most $n+1$ real zeros with multiplicities. It already has the $n-1$ other sites and a double zero at $x_i$ because $f_i'(x_i)=h_i(x_i)=1$. These are therefore exact multiplicities and there are no other zeros.

The quotient $F_i/h_i$ extends through the other sites without vanishing and has only a double zero at $x_i$. As $t\to-\infty$, the quotient $f_i/h_i$ stays bounded since $h_i$ contains the fastest growing exponential there. Thus $F_i/h_i=f_i/h_i-(t-x_i)$ is positive to the far left, and positive everywhere except at $x_i$. Since $h_i(x_i)=1$, the exact double zero gives
$$
0<F_i''(x_i)=\frac{T''(x_i)}{T'(x_i)}-2h_i'(x_i).
$$
Summing and using (1),
$$
\sum_{i=1}^n \frac{T''(x_i)}{T'(x_i)}>-2S
\qquad(-1<y<1). \tag{2}
$$

Integrate (2) in $y$. On each monotone branch the change of variable contributes $|T'(t)|\,dt$, so even absolute integrability follows from $\int_0^\infty|T''(t)|\,dt<\infty$. The integral on the left is exactly
$$
\int_0^\infty \operatorname{sgn}(T'(t))T''(t)\,dt
=|T'(\infty)|-|T'(0)|=-M,
$$
where $T'(\infty)$ denotes the limit, which is zero. We conclude $M<4S$.

## 4. Transfer and sharpness

For any $s\ge0$, apply the endpoint bound to $t\mapsto P(e^{-(t+s)})$, taking the real part after rotation to make its derivative at zero real if necessary. The translated norm is no larger than $\|P\|_{\infty,[0,1]}$, and the absolute endpoint derivative is $|e^{-s}P'(e^{-s})|$. This proves the theorem.

Finally take the ordinary Chebyshev polynomial $C_n(\cos\theta)=\cos(n\theta)$ and $P(x)=C_n(2x-1)$ with the exponents $0,1,\ldots,n$. Then $\|P\|_\infty=1$, $P'(1)=2n^2$, and $P'(1)/S=4n/(n+1)\to4$.
