# A convex weight criterion for quadratic Chebyshev derivative comparison

Research draft, 14 December 2026. The unweighted application concerns the **quadratic** case of the whole-interval question recorded by N. Naidenov in [Some Problems Posed by Borislav Bojanov, Problem 1, p. 407](https://www.math.bas.bg/mathmod/Proceedings_CTF/CTF-2010/files_CTF-2010/Open_problems.pdf#page=7). This is not the question about integrating on a single cell, and we do not resolve the question for general increasing convex functions.

## 1. The comparison

Let $1\le k\le n$ be integers, put $T_n(\cos\theta)=\cos(n\theta)$, and let
$$
\eta_i=\cos(i\pi/n)\quad(0\le i\le n),\qquad
Z=T_n^{(k-1)},\qquad m=n-k+1.
$$
Write $a_1,\ldots,a_m$ for the distinct zeros of $Z$ in $(-1,1)$, and set $w(x)=(1-x^2)^{k-3/2}$. All integrals below are over $(-1,1)$.

**Theorem.** Let $\phi:(-1,1)\to[0,\infty)$ be finite and convex, with $0<\int w\phi\,dx<\infty$. For every real or complex polynomial $P$ of degree at most $n$ satisfying
$$
|P(\eta_i)|\le1\qquad(0\le i\le n),
\tag{1}
$$
one has
$$
\int |P^{(k)}|^2 w\phi\,dx
\le
\int |T_n^{(k)}|^2 w\phi\,dx ,
\tag{2}
$$
with equality precisely for $P=\zeta T_n$, $|\zeta|=1$. In fact the non-strict inequality holds for every polynomial $g$ of degree at most $m-1$ in place of $P^{(k)}$ subject only to
$$
|g(a_j)|\le |Z'(a_j)| \qquad (1\le j\le m).
\tag{3}
$$

For $2\le k\le n$, take $\phi=(1-x^2)^{-(k-3/2)}$, a strictly convex function. This gives the ordinary unweighted inequality, even under (1) rather than the full bound $\|P\|_{\infty,[-1,1]}\le1$. More generally the theorem covers weights $(1-x^2)^\alpha$ whenever $-1<\alpha\le k-3/2$. Section 4 shows that the upper endpoint of this range is sharp under (3) if $m\ge2$; this sharpness assertion does **not** concern (1).

## 2. From Lobatto data to derivative data

The Chebyshev equation gives
$$
W=(x^2-1)T_n',\qquad W'=x T_n'+n^2 T_n.
$$
The polynomial $W$ has as its simple roots the $\eta_i$. Define
$$
S_i(x)=\frac{\kappa_i}{n^2}\frac{W(x)}{x-\eta_i},
\qquad
\kappa_0=\kappa_n=\tfrac12,\quad \kappa_i=1\quad(0<i<n).
$$
Thus $S_i(\eta_l)=(-1)^i\delta_{il}$, using $T_n'(1)=n^2$ and $T_n'(-1)=(-1)^{n-1}n^2$ at the two ends. In particular,
$$
\sum_i S_i=T_n,\qquad
P=\sum_i d_i S_i,\qquad d_i=(-1)^iP(\eta_i).
$$
For every root $u$ of $T_n$ we have
$$
\frac{S_i'(u)}{T_n'(u)}
=\frac{\kappa_i}{n^2}
\frac{1-u\eta_i}{(u-\eta_i)^2}>0.
\tag{4}
$$

Here is the interlacing argument including the signs after differentiation. Suppose that $B$ has distinct real roots $b_l$, $\deg A<\deg B$, and
$$
\frac{A(x)}{B(x)}=\sum_l\frac{\gamma_l}{x-b_l},
\qquad \gamma_l=\frac{A(b_l)}{B'(b_l)}>0.
$$
There is exactly one zero of this strictly decreasing sum in each gap, so $A$ strictly interlaces $B$. By Rolle's theorem the zeros $z$ of $B'$ are simple and likewise lie one per gap. At each such $z$, differentiating $A/B$ and $B'/B$ gives
$$
\frac{A'(z)}{B''(z)}
=\frac{\sum_l\gamma_l/(z-b_l)^2}{\sum_l1/(z-b_l)^2}>0.
$$
Consequently the partial fractions for $A'/B'$ again have positive residues, whenever $\deg B\ge2$. Start with $A=S_i'$, $B=T_n$, using (4), and repeat $k-1$ times. We obtain
$$
\lambda_{ij}=\frac{S_i^{(k)}(a_j)}{Z'(a_j)}>0,\qquad
\sum_i\lambda_{ij}=1.
$$
It follows that $P^{(k)}(a_j)/Z'(a_j)=\sum_i d_i\lambda_{ij}$ is in the closed unit disk. Unless all $d_i$ coincide at a single point of the unit circle, this average has modulus strictly less than one at **every** $j$. Thus we have (3) with strictness except for the claimed extremizers.

## 3. Nonnegative Gram matrix

The polynomial $Z$ is orthogonal to every polynomial of degree less than $m$ for the weight $w$. Indeed, put $r=k-1$. For a polynomial $q$ of degree $d<m$, integrate $\int T_n^{(r)} wq\,dx$ by parts $r$ times. For $0\le s\le r$,
$$
(wq)^{(s)}=(1-x^2)^{r-1/2-s}q_s,\qquad \deg q_s\le d+s,
$$
by direct differentiation. The boundary terms vanish for $s<r$, and $\deg q_r\le n-1$. The final integral is zero by Chebyshev orthogonality, which follows by substituting $x=\cos\theta$ and integrating $\cos(n\theta)$ against a combination of $\cos(j\theta)$, $0\le j<n$. This also covers $r=0$ without integration by parts.

Define $L_j=Z/(x-a_j)$. These polynomials give the interpolation formulas
$$
g=\sum_j c_j L_j,\qquad c_j=\frac{g(a_j)}{Z'(a_j)},\qquad
Z'=\sum_j L_j .
$$
Consider $G_{jl}=\int L_j L_l w\phi\,dx$. The diagonal entries are strictly positive since $w\phi$ has positive integral. For $j\ne l$, let $\ell$ be the affine function interpolating $\phi$ at $a_j,a_l$. The polynomial $Z\ell/((x-a_j)(x-a_l))$ has degree at most $m-1$. Subtracting a zero integral therefore gives
$$
G_{jl}
=\int Z^2 w\,\frac{\phi-\ell}{(x-a_j)(x-a_l)}\,dx\ge0.
$$
Indeed, convexity puts $\phi$ below the line between the two nodes and above it outside them. All these expressions are integrable: the apparent poles are canceled by $Z^2$, and $w\phi,w$ are integrable. Under (3),
$$
\int |g|^2 w\phi\,dx
=\sum_{j,l}G_{jl}\operatorname{Re}(c_j\overline{c_l})
\le \sum_{j,l}G_{jl}
=\int |Z'|^2 w\phi\,dx.
$$
If even one $|c_j|<1$ the inequality is strict by its diagonal term. This proves (2) and the equality statement using Section 2. When $k=n$, $m=1$: there is just one strictly positive diagonal entry, and no off-diagonal argument is needed.

## 4. Sharp power weights for (3)

Suppose $m\ge2$ and $\alpha>k-3/2$. Put $\phi=(1-x^2)^{\alpha-k+3/2}$, strictly decreasing in $|x|$. In the interpolation formula choose $c_j=-1$ at all positive roots and $c_j=1$ at all nonpositive roots. Both sets are nonempty by symmetry. We show $G_{jl}<0$ for every pair with opposite choices, so this $g$ satisfies (3) but strictly reverses (2).

Write the corresponding roots as $a>0$ and $-b\le0$. Since $w\phi Z^2$ is even, under the integral we may replace $1/((x-a)(x+b))$ by its even part
$$
\frac{a}{a+b}\frac{1}{x^2-a^2}
+
\frac{b}{a+b}\frac{1}{x^2-b^2},
$$
omitting the second term if $b=0$. For each occurring $s>0$ among $a,b$, the points $\pm s$ are roots of $Z$. By the same orthogonality as above,
$$
\int Z^2 w\frac{\phi(x)}{x^2-s^2}\,dx
=\int Z^2 w\frac{\phi(x)-\phi(s)}{x^2-s^2}\,dx<0.
$$
This proves the asserted negativity and the sharpness for (3).

## 5. A neighborhood of the quadratic case

For each fixed $n,k,\phi$ in the theorem there is an $\varepsilon>0$ such that for **real** $P$ subject to (1), the conclusion of (2), with strictness except at $\pm T_n$, holds with both powers $2$ replaced by any $p$ with $|p-2|<\varepsilon$. Indeed (1) is a real box in nodal coordinates, and each of its finitely many vertices except $\pm T_n$ has a strict gap at $p=2$. By continuity of the integrals in $p$ this holds simultaneously for those vertices throughout some such neighborhood, taken inside $p>1$. Convexity in the polynomial extends the bound to their convex hull together with $\pm T_n$, with strictness whenever a nonextremal vertex enters with positive coefficient. A strict convex combination of $\pm T_n$ itself is a smaller multiple of $T_n$ in absolute value. No uniformity in $n,k,\phi$ is asserted.

## 6. Relation to earlier results

The signed derivative comparison at the zeros of $Z$ is classical. See G. Nikolov, [Polynomial Inequalities of Markov and Duffin–Schaeffer Type, Theorem 5.1 and (5.6), pp. 234–236](https://www.math.bas.bg/mathmod/Proceedings_CTF/CTF-2005/files_CTF-2005/Nikolov.pdf#page=34), crediting B. Bojanov and A. Guessab–Q. I. Rahman. With Gegenbauer parameter $\lambda=0$ and $Q=T_n$, that theorem includes the weights of powers $k-3/2$ and (for $k\ge2$) $k-5/2$. Section 2 gives a direct proof of the nodal fact for use here, not a claim of priority for that fact. The same survey, Theorem 5.2, records [D. B. Hunter and G. Nikolov](https://doi.org/10.1007/978-3-0348-8685-7_8) with **Legendre** extremal nodes and a range of weight parameters. For $Q=T_n$ their sampling condition would be $|P|\le |T_n|$ at the Legendre nodes, not $|P|\le 1$ at the Chebyshev nodes. The convex-multiplier argument here keeps the Chebyshev sampling nodes fixed and compares the full interpolation Gram matrix rather than moving the abscissae of a quadrature formula.

The full 1999 Hunter–Nikolov chapter has not been inspected; the comparison above is to the statement in Nikolov’s survey and the publisher abstract. This research draft does not claim first proof of any already covered case.
