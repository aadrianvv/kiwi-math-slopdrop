# A six-constant Newman inequality and the sharp diffuse-spectrum limit

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

This is a partial result on the best-constant conjecture of P. Borwein and T. Erdélyi, [Newman's inequality for Müntz polynomials on positive intervals](https://people.tamu.edu/~terdelyi/papers-online/positive.pdf#page=2), [J. Approx. Theory (1996)](https://doi.org/10.1006/jath.1996.0034). They conjecture the uniform factor 4 and cite Frappier’s 8.29; see also [Erdélyi's survey, §8](https://people.tamu.edu/~terdelyi/papers-online/SP.pdf#page=18).

Let $0=\lambda_0<\lambda_1<\cdots<\lambda_n$, $n\ge1$, $S=\sum_{j=1}^n\lambda_j$. For every $P(x)=\sum_{j=0}^n c_j x^{\lambda_j}$, with real or complex coefficients,
$$
\boxed{\quad
\|xP'\|_{[0,1]}
\le (4S+2\lambda_n-4\lambda_1)\|P\|_{[0,1]}
\le 6S\|P\|_{[0,1]} .
\quad} \tag{1}
$$
A missing constant is allowed by adjoining frequency zero. The factor relative to $S$ is at most $4+o(1)$ on all sequences of spectra with $\lambda_n/S\to0$, and 4 is optimal as a universal asymptotic upper factor in this regime, by the shifted ordinary Chebyshev polynomials $T_n(2x-1)$ (ratio $4n/(n+1)$). We also get the conjectured bound whenever $\lambda_n\le2\lambda_1$. We do **not** conclude the uniform factor 4 in general.

## 1. The exponential determinant and monotonicity

Use $t=-\log x$, with ambient space
$$
U=\operatorname{span}\{e^{-\lambda_j t}:0\le j\le n\}.
$$
For $n+1$ real coordinates $X=(x_0,\ldots,x_n)$ write
$$
D(X)=\log\left|
\frac{\det(e^{-\lambda_j x_i})_{0\le i,j\le n}}{\prod_{i<j}(x_j-x_i)}
\right|,
\qquad A_i(X)=-\partial_i D(X). \tag{2}
$$
The ratio has its analytic confluent extension at coincidences, by alternation or successive divided differences. It never vanishes: the confluent numerator uses derivative rows for repeat nodes, and a nonzero sum of $n+1$ real exponentials has at most $n$ zeros with multiplicities. We prove
$$
0\le A_i(X)\le\lambda_n,\qquad
\sum_i A_i(X)=S,\qquad
A_i\ \text{is nondecreasing in each other coordinate}. \tag{3}
$$
The sum follows by translating all coordinates. We give details of the mixed derivative assertion.

**Confluent sign variation.** For distinct increasing real $b_j$ and nonzero polynomials $P_j$ of degree at most one, the real zeros of $\sum_j P_j(t)e^{b_jt}$, counted with multiplicity, are bounded by the variations in this sign list, in increasing exponent order: a constant contributes its sign, a linear polynomial of slope $d$ contributes $(-\operatorname{sgn}d,\operatorname{sgn}d)$. Indeed divide out the first exponential and differentiate. For a linear first block the first sign and one variation are lost, and all later leading signs persist. For a constant first block its sign disappears; if this loses a variation, ordinary Rolle with multiplicities suffices. If no variation is lost, the divided sum and its derivative have the same sign far to the left. Should a first zero occur, there is an extra derivative zero strictly before it. Induction gives the assertion, starting with a single block. All sums have fixed nonzero signs sufficiently far out at both ends. In particular this gives the zero bound for $U$.

**A two-dimensional quotient.** Fix $n-1$ distinct real sites $Y$ and let $W\subset U$ be the two-dimensional space vanishing there. At any $u\notin Y$ choose $f,h\in W$ with $h(u)=1$, $f(u)=0$, $f'(u)=1$, and $(f/h)''(u)=0$: the value and first derivative determine a member of $W$ by the zero bound, and the condition on $h'$ is $h'(u)=f''(u)/2$. Then
$$
F(t)=f(t)-(t-u)h(t)
$$
has at least $n+2$ real zeros counting the sites and a triple zero at $u$. It is nonzero by independence of the exponential blocks.

The coefficient list of $h$ has at least $n-1$ sign variations, so at least $n$ active frequencies. If there are $n+1$, the paired signs for $F$ have $n+1$ internal variations and at most one further variation between pairs, since a variation in $h$ gives **no** transition between the corresponding pairs. If there are $n$ active frequencies, their signs alternate, giving $n$ variations in the paired list; the one possible extra constant block from $f$ adds at most two. Thus $F$ has exactly $n+2$ zeros, and $h$ has exactly $n-1$ sign variations (in the first case $n$ variations would make the bound too small). In particular the only zeros of $h$ are the prescribed simple ones, and those are simple for $F$ as well. Consequently $F/h$ extends through them without vanishing and has just the triple zero at $u$. At at least one of the two infinite ends the extreme frequency is active in $h$, so $f/h$ stays bounded there. Hence $F/h$ is positive to the left of $u$ and negative to the right. We conclude $(f/h)'''(u)<0$.

For any fixed quotient $g=f/h$ constructed this way, $g$ extends smoothly across $Y$, is strictly increasing with $g'>0$ everywhere by the zero bound (a zero derivative at a prescribed site would give a triple zero there for $f-g(t)h$), and has nonpositive Schwarzian
$$
\mathcal Sg=g'''/g'-\tfrac32(g''/g')^2\le0 .
$$
Indeed at any point off $Y$ a normalized quotient as above differs by a fractional linear transformation, which leaves the Schwarzian unchanged. Use continuity at the sites. Thus $v=(g')^{-1/2}$ is positive and convex since $v''=-v\mathcal Sg/2$. For $p<q$, integrating the inverse square of its chord gives
$$
g(q)-g(p)=\int_p^q v(t)^{-2}dt\ge\frac{q-p}{v(p)v(q)} .
$$

Now keep the coordinates $Y$ fixed and vary the last two $p,q$. Up to a nonzero constant the determinant numerator is $h(p)h(q)(g(q)-g(p))$, using a basis adapted to $W$. Off collisions the mixed derivative of $D$ is therefore
$$
\partial_p\partial_q D
=\frac{g'(p)g'(q)}{(g(q)-g(p))^2}-\frac1{(q-p)^2}\le0 .
$$
By continuity this holds on all tuples, including arbitrary repetitions. This proves the coordinate monotonicity in (3). The sum relation then gives $\partial_i A_i\le0$. Sending the marked coordinate alone to $-\infty$ and $+\infty$ gives limits $\lambda_n$ and $0$ by expansion along its row; the extreme cofactors are nonzero even on confluence by the corresponding Chebyshev zero bounds. This finishes (3).

## 2. Endpoint reduction and the parity identity

On the compactified interval $[0,\infty]$ the space $U$ is a Chebyshev space, since a zero at infinity removes the constant coefficient. Let $T$ be its unit-norm alternating polynomial, obtained by approximating the last exponential by the others and normalizing the residual. Its $n+1$ alternating points are
$$
0=t_0<t_1<\cdots<t_{n-1}<t_n=\infty,\qquad T(t_i)=(-1)^i.
$$
Both endpoints must occur: $T'$ is a sum of $n$ exponentials and has at most $n-1$ zeros. The interior extrema are simple zeros of $T'$, and $M=-T'(0)>0$. This is the maximum absolute endpoint derivative among real unit-norm members of $U$. Otherwise subtract from $T$ a strictly subunit-norm multiple of a competitor matching its derivative at zero. The difference has a zero in each alternating interval, and its derivative has the extra zero at zero, impossible. Taking translated functions $t\mapsto P(e^{-(t+s)})$, $s\ge0$, and real parts after a phase rotation gives the full complex derivative bound once $M$ is bounded.

Give the endpoints multiplicities $m_0=m_n=1$ and the interior points $m_i=2$. For each finite index $i<n$ let $Z_i$ be the multiset of the points of **opposite parity**, with these multiplicities; it has size $n$. Write $a_i$ for the marked value in (2) at coordinate $t_i$ in the tuple consisting of $t_i$ and $Z_i$, with any $\infty$ in $Z_i$ taken as the limit $R\to\infty$.

For clarity, $F_i(t)=1+(-1)^i T(t)$ has all the prescribed zeros in $Z_i$, including a zero at infinity if present. It is proportional to the exponential determinant with those $n$ rows fixed and the last coordinate variable $t$, using derivative rows for repetitions. If $\infty$ occurs, its row is $(1,0,\ldots,0)$, and the determinant is the limit with that coordinate tending to infinity. The zero constraints have a one-dimensional solution space by the same zero bound. At $t_i$ the determinant is nonzero; the marked logarithmic derivative therefore converges, and the Vandermonde derivative from the infinite coordinate tends to zero. It follows that
$$
\frac{F_i'(t_i)}{F_i(t_i)}
=\sum_{\substack{j<n\\ j\not\equiv i\ (2)}}\frac{m_j}{t_i-t_j}-a_i .
$$
The left side is $-M/2$ for $i=0$ and zero for interior $i$. Multiply by $m_i$ and sum. The two orders of every finite opposite-parity pair cancel, leaving
$$
\frac M2=a_0+2\sum_{i=1}^{n-1}a_i . \tag{4}
$$

## 3. A common comparison grid

Use the single tuple
$$
G_R=(t_1,\ldots,t_{n-1},R,R),\qquad R>t_{n-1}.
$$
For each $1\le i<n$, mark $t_i$ in this tuple. The remaining $n$ coordinates dominate the ordered list $Z_i$ with infinity replaced by $R$, position by position. Indeed, the $k$th member of the opposite-parity list, counting from one, is at most $t_k$ with $t_n=R$: the lists start $t_1,t_1,t_3,t_3,\ldots$ or $t_0,t_2,t_2,t_4,\ldots$. The $k$th remaining coordinate in $G_R$ is at least $t_k$. By (3),
$$
\sum_{i=1}^{n-1}a_i\le\lim_{R\to\infty}\sum_{i=1}^{n-1}A_{t_i}(G_R)
=S-\lambda_1 . \tag{5}
$$
Here $A_{t_i}$ denotes the value at the indicated slot. For the equality, the sum of the two marked values at $R$ is minus the derivative of $D(G_R)$ in $R$. Its confluent determinant numerator has last rows the value and derivative at $R$. Expanding in these rows, the unique least exponential rate is $\lambda_0+\lambda_1=\lambda_1$, with nonzero coefficient by $\lambda_1>0$ and the nonvanishing complementary exponential minor (empty determinant one). The Vandermonde logarithmic derivative tends to zero. This proves the stated limit also for $n=1$.

Finally $a_0\le\lambda_n$ by (3). Substitution into (4) gives (1). The unresolved endpoint is precisely the potential excess of $a_0$ over the savings in (5): for the sharp factor one needs $a_0+2\sum_{i=1}^{n-1}a_i\le 2S$ on the actual alternation grid.
