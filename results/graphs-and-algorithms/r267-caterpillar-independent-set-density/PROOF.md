# Independent-set counts of caterpillars have density zero

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Let $i(G)$ count independent vertex subsets, including the empty set. A caterpillar consists of a nonempty spine path, with any number of extra leaves at each spine vertex. Set
$$
C(N)=|\{i(G)\le N:G\text{ is a caterpillar}\}|.
$$

**Theorem.** For $\alpha=\log 2/(2\log(1+1/\sqrt2))=0.648043\ldots$,
$$
N^\alpha\ll C(N)\ll N^{1-1/56000}.
$$

In particular the density is zero, contrary to the unnumbered prediction in Chan–Heilman–Panova [1, §6.6, p. 14] that these numbers cover close to half the integers in large intervals. In fact their proportion goes to zero on every interval $[cN,N]$ for fixed $0\le c<1$. No assertion is made about all shorter intervals. The lower bound also holds for unrestricted trees, improving the exponent $0.1966\ldots$ in [1, Theorem 1.3]. We do **not** answer Linek's 1989 question [2] for unrestricted trees, nor settle whether their counts have positive lower density.

The upper bound is about the number of **distinct values**, not the proportion of graphs realizing them. Divisibility for random trees, as studied by Wagner [3], does not by itself give such a bound. Here a parity restriction brings the reciprocal-weight sum over spine words just below its convergence threshold. Violations force powers of two in the final count.

## 1. Two letters and the lower bound

Keep the last spine vertex as root and let $a,b$ count independent sets containing and avoiding it, respectively. Write $T=a+b$. Starting from $(1,1)$, either append a new spine vertex and reroot there, or attach a new leaf at the root and keep that root. The operations are
$$
P(a,b)=(b,a+b),\qquad L(a,b)=(a,2b).
$$
Every finite word gives a caterpillar and every caterpillar occurs: visit the spine vertices in order, attaching their leaves before each move to the next vertex. In either operation the new total is $T+b$ and $1\le a\le b$ persists.

For the lower bound start with $P(1,1)=(1,2)$ and apply all length-$m$ words. The ratio $r=b/a$ stays strictly above one. The two maps on it are $1+1/r<2$ and $2r>2$, both injective. Reading back the last letter therefore distinguishes all $2^m$ resulting pairs.

The average vector is
$$
\left(\frac12\begin{pmatrix}1&1\\1&3\end{pmatrix}\right)^m
\binom{1}{2}.
$$
The matrix is symmetric with largest eigenvalue $\lambda=1+1/\sqrt2$. Thus the mean of $T$ is at most $\sqrt{10}\lambda^m$, and at least half the pairs have $T\le2\sqrt{10}\lambda^m$. Both $T$ and $T+b$ are caterpillar counts and together they determine the pair. Taking $m=\lfloor\log_\lambda(N/(4\sqrt{10}))\rfloor$ for sufficiently large $N$ gives $C(N)^2\ge 2^{m-1}$, as required.

## 2. Parity and a contracting weight

For a vector $v=(a,b)$ divide out the largest power of two common to the two entries **only for computing its type**. The resulting parities are
$$
A=(1,1),\qquad B=(0,1),\qquad C=(1,0)\pmod 2.
$$
The transition table is
$$
\begin{array}{c|cc}
 &P& L\\\hline
A & C & C\\
B & A & A\text{ or }B\quad(*)\\
C & B & C
\end{array}
$$
Call the starred transition a break. At each break the common power of two gains one factor of two, since the second normalized coordinate is odd before applying $L$. All other transitions preserve the common power. Thus for a word $w$ with $j(w)$ breaks starting at $(1,1)$,
$$
2^{j(w)}\mid T(w). \tag{1}
$$

Use the actual, unnormalized vector throughout the estimates. Put $x=b/T\in[1/2,1]$ and
$$
F_A=\frac3{3a+7b},\quad
F_B=\frac3{7a+10b},\quad
F_C=\frac{35}{9(4a+11b)}.
$$
For $\gamma=1001/1000$ define
$$
W(v)=
\begin{cases}
F_A(v)& A,\ x\le2/3,\\
4F_A(v)& A,\ x>2/3,\\
\gamma F_B(v)&B,\\
\gamma F_C(v)&C,\ x\ge3/5,\\
2\gamma F_C(v)&C,\ x<3/5 .
\end{cases}
$$
In particular $W(v)\ge1/(4T)$. With $\rho=3999/4000$ we claim
$$
W(Pv)+2^{-13\,\mathbf1_{\{\mathrm{type}(v)=B\}}}W(Lv)
\le \rho W(v). \tag{2}
$$

Here is a rational certificate for the estimates used below. In each row the middle entry bounds the expression on the left on the indicated range. The last entry is the numerator of $T$ times the upper bound minus $T$ times the expression, after clearing positive denominators.
$$
\begin{array}{c|c|c|r}
\text{expression} &\text{bound}& x & \text{numerator}\\\hline
F_C(Pv)+F_C(Lv)&(399/400)F_A(v)&[1/2,2/3]&-228172x^2+270711x-77994\\
F_B(Pv)+F_C(Lv)&\rho F_C(v)&[3/5,1]&-283241x^2+459272x-172940\\
F_C(Pv)+F_C(Lv)&(3/2)F_A(v)&[2/3,1]&-164x^2+4257x+207\\
F_B(Pv)+F_C(Lv)&(3/2)F_C(v)&[1/2,3/5]&1498x^2+4790x+268
\end{array}
$$
For the first and third rows the denominator is $(4x+3)(4x+11)(9x+2)$ times $3600$ and $18$ respectively; for the second and fourth it is $(7x+4)(7x+10)(9x+2)$ times $7200$ and $18$ respectively. The first three quadratics are concave and positive at both endpoints; the fourth has positive coefficients.

The new values of $x$ are $1/(1+x)$ for $P$ and $2x/(1+x)$ for $L$.

* At type $A$ with $x\le2/3$ both successors have type $C$ and new ratio at least $3/5$. Apply row one and $\gamma(399/400)<\rho$. At type $A$ with $x>2/3$ both weights are at most $2\gamma$ times their respective $F_C$. Row three gives (2) since $3\gamma<4\rho$.
* At type $C$ the $P$ successor is of type $B$, while $L$ gives type $C$ with ratio at least $2/3$. Rows two and four apply, using $3/2<2\rho$ in the latter case.
* At type $B$ the $P$ successor has type $A$ with ratio at most $2/3$, and $F_A(Pv)=F_B(v)$. The $L$ successor has weight at most $4F_B(v)$, since $F_A(Lv)\le F_B(v)$ by $b\ge a$ and $F_B(Lv)\le F_B(v)$. This proves (2) as $1+4/8192<\rho\gamma$.

## 3. Counting values

Iterating (2) from $v_0=(1,1)$ gives
$$
\sum_{|w|=m}\frac{2^{-13j(w)}}{T(w)}
\le4\rho^m W(v_0).
$$
Since $T(w)\le2^{m+1}$ and $2\rho^{4000}<1$, multiplication by at most $2^{(m+1)/4000}$ and geometric summation show
$$
\sum_w 2^{-13j(w)} T(w)^{-1+1/4000}<\infty .
$$
Choose one word per distinct attained integer $n$. By (1), $j(w)\le\nu_2(n)$, the exponent of two in $n$. Hence
$$
\sum_{\substack{n\le N\\n\text{ attained}}} 2^{-13\nu_2(n)}
\ll N^{1-1/4000}.
$$
With $h=\lceil(\log_2N)/56000\rceil$, there are at most $N/2^h$ integers with $\nu_2(n)\ge h$. The remaining attained integers number at most $O(2^{13h}N^{1-1/4000})$. Both bounds are $O(N^{1-1/56000})$. $\square$

## Replay

The [checker](checks/verify.py) verifies the four polynomial inequalities and tests the spine model by independent finite enumeration. The proof uses only the displayed algebraic certificate, not the enumeration. See [instructions and output](checks/REPLAY.md).

## References

1. S. H. Chan, S. Heilman and G. Panova, [*Independent Sets and Continued Fractions*, §6.6](https://arxiv.org/pdf/2604.19094v1#page=14), arXiv:2604.19094v1, submitted 21 April 2026. See also [§1.1](https://arxiv.org/pdf/2604.19094v1#page=3) and [§6.1](https://arxiv.org/pdf/2604.19094v1#page=12).
2. V. Linek, [*Bipartite graphs can have any number of independent sets*](https://doi.org/10.1016/0012-365X(89)90306-3), Discrete Mathematics **76** (1989), 131–136. The tree question is restated as Problem 1.1 in [1].
3. S. G. Wagner, [*Almost All Trees have an Even Number of Independent Sets*](https://doi.org/10.37236/182), Electronic Journal of Combinatorics **16** (2009), R93.
