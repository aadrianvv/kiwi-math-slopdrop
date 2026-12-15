# Crossing below half density for spanning-tree maximizers

This companion uses [DENSE](DENSE.md) §§2–4 and the determinant and rounding identities in [ENDPOINT](ENDPOINT.md) §§3–4. Its below-half argument does **not** use the Bernstein certificates.

**Theorem.** For all sufficiently large $n$, for every integer $m$ with
$$
                         10n/21\le d:=2m/n\le n/2 ,
$$
every simple graph on $n$ vertices and $m$ edges maximizing the number of spanning trees is almost regular (maximum and minimum degrees differ by at most one). Together with ENDPOINT this gives the same conclusion uniformly for $d\ge 10n/21$.

This is still a partial result on the almost-regularity question. The proof includes the vanishing-margin regime from below, without assuming a fixed separation from half density. It gives no explicit order cutoff. Structural estimates for maximum cuts used in the proof are not assertions that the graphs must be bipartite.

The independent [sparse-band theorem](SPARSE.md) covers a second uniform range, with no claimed overlap.

## 1. Spectral comparison and triangle control

Throughout, constants are uniform on the displayed density band unless a further restriction is specified. Let $G$ be tree-optimal. Write $q_i=d_i-d$ for the deviations, $A_G$ for the original adjacency matrix, $P=A_G/d$, and $L_G$ for its Laplacian. DENSE §2 gives $q_i=O(1)$ for every vertex and a spectral gap of order $n$. Put
$$
                r=n/d-2\in[0,1/10],\qquad
                z_i=\lambda_i(L_G)/d-1,\quad 2\le i\le n.
$$
These are the eigenvalues of $W=\operatorname{diag}(q_i/d)-P$ off the constants, on which $W$ has eigenvalue $-1$. Consequently $z_i\le1+O(n^{-1})$ by the row bounds, $z_i$ are bounded away from $-1$, and
$$
 \sum z_i=1,\quad \sum z_i^2=1+r+O(n^{-1}),\quad
 \sum z_i^3=1-\mathcal T+O(n^{-1}),\qquad
                         \mathcal T=\operatorname{tr}P^3 .
 \tag{1}
$$
All sums here run from $2$ to $n$. These follow by expanding the traces using the bounded deviations; e.g. the cubic diagonal terms before adding back the constant eigenvalue are $(\sum q_i^3+3\sum q_i d_i)/d^3$. In this section $\mathcal T$ counts ordered triangles normalized by $d^3$.

For $\phi(z)=\log(1+z)-z+z^2/2$ we claim that
$$
                      \sum\phi(z_i)\ge\phi(1)-O(n^{-1}).
 \tag{2}
$$
To see this, put $a=\lfloor n/2\rfloor$, $b=n-a$, $k=\lfloor m/b\rfloor\le a$. Construct a bipartite graph using $k$ cyclic translation matchings on $a$ vertices on each side. If $b>a$ attach the extra vertex on the larger side to $k$ vertices on the other side. Add $m-bk$ edges from an unused translation matching (at most $a$ edges; if $k=a$, none are needed). The degrees are all $d+O(1)$.

The $k$ translations may be chosen so that the sum of fourth powers of all nonconstant Fourier coefficients of their indicator is $O(a^3)$. Indeed start with independent choices with probability $k/a$. Each nonconstant coefficient and the centered cardinality have fourth absolute moment $O(a^2)$ by the bounded independent summands expansion (each surviving index occurs at least twice). By averaging there is a choice with their total fourth powers $O(a^3)$ **and** centered cardinality $O(\sqrt a)$, by including the cardinality's fourth power with weight $a$. Correct the count by $O(\sqrt a)$ translations, changing each coefficient by at most this amount. The Fourier diagonalization of the cyclic biadjacency gives the stated fourth-power estimate for its singular values except the constant one.

Thus after subtracting a rank-two matrix the comparison adjacency has fourth Schatten norm to the fourth power $O(n^3)$, including the extra star and matching, whose fourth powers are $O(n^2)$ and $O(n)$ respectively. Equivalently the normalized $W$ is a rank-two matrix plus an error with fourth Schatten norm to the fourth power $O(1/n)$, also accounting for the bounded degree deviations. By the singular-value min-max principle all but the two largest singular values have fourth powers summing to $O(1/n)$. The two exceptions correspond to $-1$ and an eigenvalue $1+O(1/n)$, the latter by the cut-sign Rayleigh quotient $\lambda_{\max}(L_G)\ge 4m/n$ applied to the comparison graph. In particular it is connected for large $n$.

Write
$$
                   \psi(z)=z^3/3-\phi(z)\ge0,\qquad
                   \psi'(z)=z^3/(1+z),\quad z>-1 .
$$
The inequality follows by integrating from zero, and $\psi(z)=O(z^4)$ near zero. The comparison graph has no triangles, so (1) gives its score $\sum\phi(z_i)=1/3-\psi(1)+O(1/n)=\phi(1)+O(1/n)$. The other trace terms in the log of the matrix-tree product coincide to $O(1/n)$ by (1), proving (2).

Let $\lambda=\max z_i$ and $\epsilon=1-\lambda$; $\epsilon$ can be slightly negative. For all sufficiently large $n$, $\lambda>19/20$. Otherwise, as in CUTOFF §3, positive squares with sum at most $11/10+O(1/n)$ and individual cap $(19/20)^2$ give score at most
$$
 \phi(19/20)+\phi(\sqrt{11/10-(19/20)^2})+o(1)<\phi(1).
$$
Indeed $x\mapsto\phi(\sqrt x)$ is increasing convex on $x\ge0$ (its derivative is $\sqrt x/(2(1+\sqrt x))$), so pack squares to the cap; negative arguments contribute negatively. For the strict numerical comparison the square root is $<89/200$, and one may bound each logarithm $\log(1+x)$ by the first ten terms of $2\sum_{j\ge0}w^{2j+1}/(2j+1)$ with $w=x/(2+x)$ and tail at most $2w^{21}/(21(1-w^2))$.

By (1)–(2), using $\psi'(z)\le1/2$ on $[0,1]$ and $\lambda\le1+O(1/n)$,
$$
          \mathcal T+3\sum_{i\ne *}\psi(z_i)
                         \le \tfrac32\epsilon+O(n^{-1}) ,
 \tag{3}
$$
where one occurrence of $\lambda$ is omitted.

## 2. Near bipartiteness, with a uniform rate

Fix any maximum cut. Use normalized integrals $\int f=d^{-1}\sum_i f_i$ and the associated inner product in this section. Write $\sigma=\pm1$ for the side signs, $e_i$ for the internal degree divided by $d$, and
$$
   \eta=\int e,\qquad Z=\int e^2,\qquad
   \Delta=\text{difference of side sizes divided by }d .
$$
Choose the sign of $\Delta$ consistently with an ordering of the two sides. Maximality of the cut gives $0\le e_i\le1/2+O(1/n)$. The two internal masses $\eta_1,\eta_2$ sum to $\eta$, and $\eta_1-\eta_2=\Delta+O(1/n)$ by cancellation of the cross edges.

The cut given by a vertex neighborhood has first internal mass at most $\mathcal T/(2+r)$ for some vertex (average the internal masses of neighborhoods). That side has size $d+O(1)$, so the opposite side has internal mass larger by $r+O(1/n)$. Therefore
$$
          \eta\le r+2\mathcal T/(2+r)+O(n^{-1})\le 7/40+O(n^{-1}).
$$
We also have
$$
\begin{aligned}
  Z &\le \eta/4+(\eta^2+\Delta^2)/2+O(n^{-1}),\\
  \mathcal T &\ge 3[(1-r/2)\eta-2Z+\Delta^2/2]-O(n^{-1}).
\end{aligned}                                                       \tag{4}
$$
For the first, sum $e_i+e_j\le1/2+2e_i e_j+O(1/n)$ over ordered internal edges with normalization $d^{-2}$. The left side is $2Z$ and the product sum before its factor two is at most $\eta_1^2+\eta_2^2$. For the second, the number of common cross neighbors of an internal edge on side one, divided by $d$, is at least $2-e_i-e_j$ minus the normalized size of side two, up to $O(1/n)$. Sum over ordered internal edges on both sides and multiply by three for the position of the opposite-side vertex. This counts only triangles meeting both sides.

As $|\Delta|\le\eta+O(n^{-1})$, (4) gives
$$
              \mathcal T\ge3[(9/20)\eta-(3/2)\eta^2]-O(n^{-1}).
$$
By (3), $\mathcal T\le3/40+O(n^{-1})$. The quadratic lower bound is strictly above $3/40$ on $[1/10,7/40]$ by its endpoint values, hence $\eta<1/10$ for all sufficiently large $n$.

Now test $I+P$ on $f_i=\sigma_i(1-\frac43 e_i)$. Its smallest eigenvalue is $\epsilon+O(1/n)$ by the bounded diagonal perturbation. We have $(I+P)\sigma=2e\sigma+O(1/n)$ and
$\langle e\sigma,P(e\sigma)\rangle\le\int e^3\le Z/2+O(1/n)$ by dropping cross terms and averaging squares on internal edges. Expanding the Rayleigh quotient, whose denominator is bounded below, gives
$$
 \epsilon\le\frac{2\eta-(8/3)Z}{2+r-(8/3)\eta+(16/9)Z}+O(n^{-1})
          \le\frac{2\eta-(8/3)Z}{2+r-4/15}+O(n^{-1}).
$$
This and (4) imply
$$
                 \mathcal T-\tfrac32\epsilon
                              \ge \eta/50-O(n^{-1}).
$$
For clarity, subtract the displayed upper bound times $3/2$ from the second lower bound in (4). The coefficient of $Z$ is negative; use $Z\le(3/10)\eta+\Delta^2/2+O(n^{-1})$. The coefficient of $\Delta^2$ is then negative; use $\Delta^2\le\eta/10+O(n^{-1})$. The remaining coefficient of $\eta$ is
$3(7/20-r/2)-(8/5)/(2+r-4/15)$, decreasing on $[0,1/10]$ and at least $3/110>1/50$.

Consequently (3) forces $\eta=O(1/n)$, then $\epsilon=O(1/n)$, and $\sum_{i\ne *}\psi(z_i)=O(1/n)$. We have established:

* Every maximum cut has $O(n)$ internal edges, and its two side sizes differ by $O(1)$.
* All nonconstant eigenvalues of $W$ except $\lambda$ are $o(1)$ uniformly, since $\psi$ is positive away from zero on their range.

## 3. Excluding a degree gap when $n/2-d$ grows

Take a putative sequence of counterexamples, select a maximum-degree vertex $x$ and a minimum-degree vertex $y$ of gap at least two, and pass to subsequences whenever needed. In this section use the normalization of DENSE §§3–4, namely $t=d+1$, $\langle f,g\rangle=t^{-1}\sum f_i g_i$, $A$ complement adjacency, $T=A/t$, $H=(I+T)^{-1}$. Put
$$
     s=n/2-d,\qquad p=t/n,\qquad \chi=\sqrt p\,\sigma,\qquad
     T_0=\frac{(n/t-1)\mathbf1\mathbf1^T+\sigma\sigma^T}{n},
                         \qquad H_0=(I+T_0)^{-1}.
$$
Then $\|T-T_0\|_{\rm op}=o(1)$. Indeed $P=A_G/d$ is $o(1)$ in operator norm off the two eigendirections with eigenvalues tending to $\pm1$ by §2 and the diagonal perturbation. The normalized constant and cut-sign vectors are approximate eigenvectors for $+1,-1$ respectively: for the latter use $\int e^2=O(1/n)$ in §2. The spectral separation gives convergence of the respective rank-one projections, so $P=(\mathbf1\mathbf1^T-\sigma\sigma^T)/n+o(1)$ in operator norm. This proves the assertion and also $\|H-H_0\|_{\rm op}=o(1)$.

Use $u=u_x,v=u_y,w=v-u,R=\{w=1\}$ for the higher and lower degree vertices $x,y$, treating $R$ also as an indicator. By DENSE §4, $\alpha=|R|/t$ is bounded below along the subsequence, since otherwise the right side of DENSE (5) tends to zero. The averaged necessary inequality there is
$$
       1\le d_x-d_y-1
       \le \langle u,Hu\rangle-\langle v,Hv\rangle
                       +2\langle w,(I-H)R\rangle/\alpha+O(1/n).
 \tag{5}
$$
Write $h_x=\langle u,\chi\rangle$, $h_y=\langle v,\chi\rangle$, $h_R=\langle R,\chi\rangle/\alpha$. The first two are bounded in absolute value by $\sqrt p+O(1/n)$ because the columns are complements of sets of size $t+O(1)$ and the signs sum to $O(1)$. Also $|h_R|\le\sqrt p$. Replacing $H$ by $H_0$ changes the right side by $o(1)$. Since $\sigma,\mathbf1$ are orthogonal up to normalized error $O(1/n)$, the constant-direction contributions cancel up to $O(1/n)$ and the result is
$$
          -\tfrac12(h_x^2-h_y^2)+(h_y-h_x)h_R+O(1/n)
             =\tfrac12[(h_y+h_R)^2-(h_x+h_R)^2]+O(1/n)
             \le 2p+O(1/n).
$$
Hence $s=o(n)$, and equality in the limiting bounds requires $h_y,h_R$ to approach the same signed endpoint and $h_x$ the opposite one. In particular $u,v$ agree in normalized $L^1$ up to $o(1)$ with opposite side indicators. These indicators are those of their **own** sides: a vertex has at most half its original neighbors on its own side by the maximum cut, so its complement column cannot be almost entirely on the other side when $d/n\to1/2$. The set $R$ also differs by $o(1)$ in normalized $L^1$ from a side indicator. Moreover the degree gap is exactly two for large $n$. This reasoning applies to any such pair in a counterexample, including in the bounded-$s$ case below.

To improve the error, let $k_i$ be the actual internal degrees at the maximum cut. The $i$th row of $T-T_0$ has absolute row sum $O((s+1+k_i)/n)$ by counting internal edges and missing cross edges, using the side sizes from §2. Its **signed** sums over each side are $O((1+k_i)/n)$: on its own side the ideal matrix entry is $1/t$, and the total row sum is correct to $O(1/n)$. Since $\sum k_i=O(n)$, it follows for uniformly bounded vectors $f,g$ that
$$
        \langle f,(T-T_0)g\rangle
            =O(1/n)+o((s+1)/n)
$$
whenever $f$ differs in normalized $L^1$ by $o(1)$ from a bounded side-constant vector. Use symmetry and the signed sums for the side-constant part, and the absolute row sums for the bounded error. The same estimate holds with $H-H_0$ in place of $T-T_0$ by the resolvent identity: $H_0 f$ differs from $f$ by a bounded side-constant vector, and $Hg=g-THg$ is uniformly bounded by the row functional bounds and bounded operator norm of $H$. These estimates apply to (5). Thus $1\le 2t/n+O(1/n)+o((s+1)/n)$, impossible when $s\to\infty$.

## 4. Bounded $s$: the cost of an internal edge

We may now assume $s=n/2-d=O(1)$ along the counterexample sequence. Use the notation of ENDPOINT §3, **changing** the sign convention for $s$: here $N=n/2$, $d=N-s$. Take any maximum cut with sizes $a=N-j\le b=N+j$, $j=O(1)$, and call its sides $A,B$. Put $I_A,I_B$ for the numbers of internal edges, $I=I_A+I_B=O(n)$. Write $\ell_i$ for the missing cross degree, $k_i$ the internal degree, $K$ for the number of missing cross edges, and $Q_B=\sum_{i\in B}q_i$. Then
$$
 \ell_i=k_i+s\pm j-q_i \quad(+\text{ on }A),\qquad
 K=Ns-j^2+I,\qquad Q_B=I_B-I_A-jd.                                \tag{6}
$$
The sum of the degrees in $B$ is $m+I_B-I_A$. Write $L=\lfloor d\rfloor$, $\theta=d-L$, $h=n\theta=2m-nL$,
$$
 V=\sum q_i^2,\quad V_0=n\theta(1-\theta),\quad
                 R_0=V-V_0=\sum (d_i-L)(d_i-L-1).
$$
Thus $R_0/2$ is a nonnegative integer, positive in a counterexample. The total distance of the degrees to $\{L,L+1\}$ is at most $R_0/2$. In particular
$$
   R_0/2+I\ \ge\ \max(0,R_0/2+I_B-I_A)\ \ge\
                  T_j:=\max(0,Lb+\max(0,h-a)-m)
                  =\max(0,jd-\min(b\theta,a(1-\theta))).
 \tag{7}
$$
Indeed the lower bound on the degree sum of $B$ comes either from the minimum allowed degree there or from bounding the degree sum on $A$ above, allowing the total distance in each case.

We use a comparison at the smallest possible $j_0$ ($0$ for even and $1/2$ for odd $n$). Denote $T_{j_0}$ by $T_*$; it is zero for even $n$ and lies in $[0,d/2]$ for odd $n$.

### 4.1 Rounded star comparison

At $j_0$ one can achieve $R_0=0$, $I_A=0$, $I_B=T_*$ with the internal edges forming a single star if nonempty. Prescribe rounded degrees with the number of higher degrees in $B$ equal to $m+T_*-Lb$; this is $\max(0,h-a)$ if $T_*>0$, and lies between $\max(0,h-a)$ and $\min(b,h)$ if $T_*=0$ (use $m\ge La$ and $m\le (L+1)b$). All further edges will go across the partition.

For even $n$ a balanced bipartite almost-regular graph at the prescribed edge count is obtained from whole cyclic matchings and one partial matching. For odd $n$, $a=N-1/2$, $b=a+1$, $m\le ab$ and $L\le a$. If $L=a$, then $h\le a$, $T_*=ab-m$, all larger-side degrees are $a$, and exactly $2T_*$ vertices of $A$ have degree $a$ instead of $a+1$. Choose $T_*$ of these to miss the star center and match the other $T_*$ missing pairs to the star leaves. This works also for an empty star. If $L\le a-1$, then all types of target missing cross degrees in (6) are nonnegative and every $A$ vertex has at least one missing cross edge. Assign the star center its prescribed $T_*+O(1)$ missing neighbors, possible since $T_*\le d/2$. The remaining bipartite missing degrees have bounded maximum and equal totals $Ns-1/4+O(1)$ on the sides, tending to infinity since $d<a$. Such sequences are realizable: pair the stubs arbitrarily and for a repeated pair $uv$ exchange one copy with another edge $u'v'$ so that $uv',u'v$ are both absent, avoiding the bounded neighborhoods of $u,v$. This decreases the number of excess copies. This proves existence and will also allow bounded modifications later.

### 4.2 The determinant bound

Use the exact formula and expansion ENDPOINT (1)–(3), valid with our updated definition of $s$ since $K,I=O(n)$ and $a,b=N+O(1)$. Specifically, let
$$
 E=\operatorname{diag}(q_i)-A_{\rm int}+A_{\rm miss},
 \quad z_i=\ell_i\ \text{on }A,\quad z_i=-\ell_i\ \text{on }B,\quad
 Z=z^T(dI+E)^{-1}z .
$$
The triangle term there, now denoted $T_E$, counts triangles on the union of internal and missing cross edges. Write $\Phi(j)=-\log(ab)-(m-ab)/d^2$. Then
$$
\begin{aligned}
 d^2(\log\tau(G)-n\log d)
 ={}&d^2\Phi(j)-V/2-2K+d^2\log(1+(K+Z)/(ab))\\
    &+\frac{\sum q_i^3+3V+6jQ_B+6\sum q_i\ell_i-6T_E}{3d}\\
    &-\left(\tfrac14+o(1)\right)\frac{\operatorname{tr}E^4}{d^2}.
\end{aligned}                                                       \tag{8}
$$
Here $E$ has squared Frobenius norm $O(n)$, so the last term is nonpositive for large order. The same estimates apply to the star comparison without needing maximality of its cut.

We spell out two levels of precision in (8). At bounded $s,j$, $\|z\|^2=O(n+I^2)$, $\|E\|_{\rm op}=O(\sqrt n)$ and
$$
  Z=\frac{\sum_i \ell_i^2}{d}+O((n+I^2)/n^2)
   =\frac{\sum_i k_i^2}{d}+O(1).
 \tag{9}
$$
Indeed $|z^TEz|=O(n+I^2)$: $\ell_i\le k_i+O(1)$, the union degrees are $2k_i+O(1)$, and the products $k_i k_j$ sum over edges to at most $(\sum k_i)^2$. The remainder after the first inverse correction is at most $O(\|E\|_{\rm op}^2\|z\|^2/n^3)$. Expanding the log in the first line of (8), the combined $K,Z$ contribution is $-K+Z+O(1)$. Also $d^2(\Phi(j)-\Phi(j_0))=O(1/n)$ by bounded $s,j$ and the derivative in ENDPOINT §5. The second line is at most $O(1)$, and for the comparison its absolute value is $O(1)$ since each internal star edge lies in $O(1)$ such triangles (a leaf has bounded union degree). The comparison's fourth term is $O(1)$ even by the Frobenius estimate. Therefore optimality implies
$$
       R_0/2+I-\frac{\sum k_i^2}{d}
             \le T_*-\frac{T_*^2}{d}+O(1).
 \tag{10}
$$
By maximality of the cut, $k_i\le d/2+O(1)=:M$. For $0\le x,y\le M$ use $x+y\le M+xy/M$ on the internal edges. This gives
$$
 \sum k_i^2\le MI+2I^2/M\le dI/2+O(I).
$$
By (7) and (10) the left side of (10) is at least $T_j/2-O(1)$. For even $n$, $j\ge1$ would force $T_j\ge d/2-O(1)$ while $T_*=0$. For odd $n$, $j\ge3/2$ would force $T_j\ge d-O(1)$ while $T_*-T_*^2/d\le d/4$. Thus $j=j_0$ in either case.

We can now sharpen (10) to
$$
       R_0/2+I-\frac{\sum k_i^2}{d}
             \le T_*-\frac{T_*^2}{d}
                            +O((I+R_0+T_*+1)/n).
 \tag{11}
$$
For the details, fix the split. The signed differences between the graph and comparison of $K$ and $Q_B$ are $O(I+T_*)$. The difference of the sums of $q_i^3$ is $O(R_0)$ by affine interpolation, as in ENDPOINT (4). In $\sum q_i\ell_i$ use (6); the difference is $O(I+T_*+R_0)$. In (9), $\sum\ell_i^2-\sum k_i^2$ equals $\sum(s\pm j-q_i)^2+O(I)$, so after subtracting the comparison the corresponding error in $Z$ is $O((I+T_*+R_0+1)/n)$. Here $I,T_*=O(n)$, and the difference of the two $Z$ values is $O(I+T_*+1)$. When subtracting the log terms in (8), their derivative in $K+Z$ is $1+O(1/n)$, sufficient for (11). The comparison's triangle count is $O(T_*)$, and its fourth trace is $O(n+T_*^2)$: apart from a star of degree $O(T_*+1)$ all union degrees are bounded, so apply the fourth norm triangle inequality as in ENDPOINT §4. The optimizer's triangle and fourth terms can still be discarded in the upper bound. These estimates give (11), absorbing the comparison value $\sum k_i^2=T_*^2+T_*$.

## 5. The forced star and bounded-defect alternatives

We record consequences of (7), (10), (11). First $I+R_0=O(T_*+1)$ by (10) and the bound $\sum k_i^2\le dI/2+O(I)$. Hence the error in (11) is $O((T_*+1)/n)$. We always have $\sum k_i^2\le I^2+I$ since the difference counts ordered disjoint pairs of internal edges.

If $T_*=O(1)$, it follows by integrality that
$$
                   R_0/2+I=T_*,\qquad I_A=0.                      \tag{12}
$$
Indeed the first equality follows from (7) and (11) since the remaining errors tend to zero. If $T_*>0$, (7) then forces $I_A=0$; if $T_*=0$ both totals vanish. In particular even $n$ is excluded from any remaining counterexample.

For $T_*\to\infty$ we claim
$$
           R_0=O(1),\qquad I\to\infty,\qquad
           I\le d/2+O(1),\qquad I^2+I-\sum k_i^2=O(I).               \tag{13}
$$
If $I\le T_*$, substitute $\sum k_i^2\le I^2+I$ in (11). This bounds the sum of the two nonnegative terms
$$
 (R_0/2+I-T_*)+(T_*^2-I^2)/d
$$
by $O((T_*+1)/n)$, so $T_*-I=O(1)$, $R_0=O(1)$, and reinsertion gives the last bound in (13). If $T_*\le I\le d/2$, use monotonicity of $x-x^2/d$ on that interval in (11) in the same way. Finally if $I>d/2$, the previous maximum-degree bound and (10) give $I\le d/2+O(1)$ and $R_0=O(1)$; now $I-I^2/d\ge d/4-O(1/n)$ so (11) gives the last bound again.

It follows from (13) that all but $O(1)$ of the internal edges are incident to one vertex $c$. Indeed some edge meets all but $O(1)$ other edges. If the counts of other edges at its two endpoints are $u,v$, then at least $uv-\min(u,v)$ unordered pairs across these two groups are disjoint. Since $u+v=I-O(1)$, the smaller group has bounded size. By (7), $I_B-I_A\ge T_*-R_0/2\to\infty$, so $c$ is in $B$. Every vertex other than $c$ has bounded union degree. In the rest of the proof call such vertices ordinary.

## 6. Removing a gap when the star grows

Suppose $T_*\to\infty$; necessarily $n$ is odd, $a=N-1/2$, $b=N+1/2$. By §3 the two vertices $x,y$ with gap two are on opposite sides. We construct a new graph with degrees changed by $-1$ at $x$, $+1$ at $y$ and nowhere else, by a bounded number of edge edits. Write $\varepsilon=1$ if $x\in A$, $-1$ otherwise; the internal count at $B$ will change by $\varepsilon$ through a single edge at $c$.

Here are availability details for the construction. We have $\ell_c=I+O(1)$ and the ordinary missing cross edges, excluding those at $c$, have number $Ns-1/4+O(1)\to\infty$. Indeed if $L\le a-1$, then $s>1/2$; and if $L=a$ then $T_*=ab-m=Ns-1/4$. The following choices can be made outside any bounded forbidden set:

* There are arbitrarily many $A$ vertices with a missing cross edge but not missing the edge to $c$. If $L\le a-1$, all but $O(1)$ vertices of $A$ have degree at most $a$, hence at least one missing edge, and $\ell_c\le d/2+O(1)$. If $L=a$, the ordinary missing edges just counted suffice: outside $O(1)$ exceptions each $A$ vertex has no internal edge and degree $a$ or $a+1$, hence at most one missing edge.
* There are arbitrarily many star leaves with at least one missing cross edge. This holds when $L\le a-1$ since all but $O(1)$ leaves have degree at most $a$. If $L=a$, let $h_B$ denote the number in $B$ of degree $a+1$. Then $h_B=I_B-I_A-T_*+O(1)\le I-T_*+O(1)$ by the degree sum and $R_0=O(1)$. The number of leaves is $I-O(1)$, proving the assertion. There are also arbitrarily many ordinary vertices in $B$ not joined internally to $c$ since $I\le d/2+O(1)$.

In each of the following cases specify the new internal edge set first, then the missing neighbors of $c$. The required missing degrees at the ordinary vertices are fixed by the new degrees and (6).

* If $\varepsilon=1$, add the internal edge $cw$ at a nonleaf $w$. When $y\ne c$ and $\ell_y=0$, take $w=y$: indeed $d_y<d\le N$ implies $d_y\le a$, so $\ell_y=0$ forces zero internal degree there. Otherwise take a nonleaf distinct from $y,c$. All required ordinary missing degrees on $B$ are now nonnegative. The required missing degree at $x$ increases by one; at $c$ it increases by one unless $y=c$, when it stays fixed. When an increase at $c$ is needed, add a missing pair to any $A$ vertex from the first availability bullet.
* If $\varepsilon=-1$, delete an internal edge $cw$ at a leaf from the second availability bullet distinct from $x$. This allows the leaf's missing degree to decrease by one. If $x\ne c$ its missing degree increases by one and the center's decreases by one; if $x=c$ the latter stays fixed. Vertex $y$ in $A$ must lose a missing pair, possible since $d_y<d\le N<b$. If $y$ currently misses $c$, remove that pair from the missing set; if needed to keep the center count fixed, replace it at a vertex from the first availability bullet. If $y$ does not miss $c$ and the center count decreases, remove any one of its missing pairs.

After the center choices, the remaining required missing degrees on both sides are bounded, nonnegative and have equal sums: the internal degree sums have changed by $2\varepsilon$ in $B$, zero in $A$, and the total degree changes on the sides are $\varepsilon$ in $B$, $-\varepsilon$ in $A$. Their differences from the old ordinary missing degrees have total absolute value $O(1)$. To realize them with $O(1)$ more edits, first delete edges at surplus vertices until no surplus remains, then pair the bounded deficits arbitrarily. Remove any repeated pairs by the bounded-degree switching argument of §4.1, since the remaining ordinary edge count diverges. This completes the construction.

### Gain of the edits

Put $\tau'$ for the new count and $\Delta$ for a change of quantity in this paragraph. We have
$\Delta I=\Delta K=\varepsilon$, $\Delta V=-2$, and $\Delta\ell_c=\varepsilon-\Delta q_c$. We claim
$$
 d^2\log(\tau'/\tau)
       =1-\varepsilon+2\varepsilon I/d
                           -\Delta q_c\, I^2/d^2+o(I/n).              \tag{14}
$$
Indeed the change in the inverse contribution in (8) is
$$
 \Delta Z=2I(\varepsilon-\Delta q_c)/d
                          -\Delta q_c\,I^2/d^2+o(I/n).
$$
For the first term expand the squared norm of $z$; for the second use $\Delta(z^TEz)=\Delta q_c\,I^2+O(I+1)$ because only the center coordinate is unbounded, the edits have bounded support, and the center's incident sum involves $O(I+1)$ bounded other coordinates. For the remainder $d^{-2}(Ez)^T(dI+E)^{-1}(Ez)$ use $\|Ez\|=O(I^{3/2}+\sqrt n)$ (center, its neighbors, and the remaining bounded rows separately), $\|\Delta(Ez)\|=O(I+1)$ and inverse change $O(n^{-2})$ in operator norm. This proves the asserted error. The log correction in (8) therefore changes by $\varepsilon+\Delta Z+O(1/n)$.

In the cubic trace term all changes after division by $d$ are $O(1/n)$ except $2\Delta q_c\,I/d$ from the center. In particular $T_E$ changes by $O(1)$ since every edited pair has at least one ordinary endpoint. For the fourth and higher log terms, use the convergent trace series directly rather than subtracting two unspecified error terms. Both matrices $E$ have operator norm $O(\sqrt I+1)$ (one star plus bounded-degree entries). For each power $j\ge4$ the difference of traces is bounded by $j C(C\sqrt I+C)^{j-1}$ by telescoping, since the change has bounded rank and norm. After multiplying by $d^{2-j}/j$ the summed bound is $O((I+1)^{3/2}/n^2)=o(I/n)$. Combining gives (14). For $\varepsilon=1$ the gain is positive since $I/d\le1/2+o(1)$ and $\Delta q_c\le1$. For $\varepsilon=-1$ it is bounded away from zero by the same bound. This contradicts optimality.

## 7. Bounded star count: resolving the leading-order tie

We finish with $T_*=O(1)$ and $R_0>0$. By (12), $n$ is odd, $T_*>0$, $I_A=0$ and $I=I_B=O(1)$. Then $\theta=1/2+O(1/n)$ by (7) at $j=1/2$. The equality in (12) forces one of two configurations.

* If $h\le a$, then $\sum_{i\in B}(d_i-L)=-R_0/2$. Thus every $B$ vertex has degree $L$ or $L-1$, all vertices of degree $L-1$ lie there, and all $A$ vertices are rounded to $L,L+1$. This follows from equality in the bound by total distance to the permitted set: a negative integer $u$ has $u(u-1)/2\ge-u$ with equality only at $-1$, and all contributions on $A$ must vanish. Choose a higher vertex $x$ in $A$ of degree $L+1$, and a lower $y$ in $B$ of degree $L-1$. There is at least one of the latter by $R_0>0$, and there are many of the former since $h=a+O(1)$.
* If $h>a$, then $\sum_{i\in A}(d_i-L-1)=R_0/2$. Similarly the degrees in $A$ are $L+1,L+2$ and those in $B$ are $L,L+1$. Choose $x$ in $A$ of degree $L+2$ and $y$ in $B$ of degree $L$. Here $L+2\le b$ since $I_A=0$, hence $s\ge1+O(1/n)$ by $\theta=1/2+O(1/n)$.

Choose a vertex $z_*$ in $B$ with zero internal degree, distinct from $y$, at distance greater than two from $x,y$ in the union of internal and missing cross edges. This is possible as that union has bounded maximum degree and only $O(1)$ edges are internal. Remove the original cross edge $xz_*$ and add $yz_*$ internally. We have $\Delta V=-2$, $\Delta Q_B=1$, $\Delta K=1$, $\Delta\ell_x=\Delta\ell_{z_*}=1$, and the triangle count $T_E$ is unchanged. Here and in choosing the preceding pair we require $xy$ to be present in the original graph, to preclude a triangle using both new defect edges. In the first configuration choose $x$ outside the missing neighborhood of the fixed exceptional $y$; in the second choose $y$ outside the missing neighborhood of the fixed exceptional $x$. These refinements are possible because the choices on the nonexceptional side are numerous. With this convention there is no such triangle.

At this bounded-support move one further order of (8) is needed. The rank correction has
$$
 \Delta\!\left[d^2\log(1+(K+Z)/(ab))\right]
       =1+\frac{-3s+2(\ell_x+\ell_{z_*}+1)}d+O(n^{-2}).
$$
Indeed $K=Ns+O(1)$, $Z=O(1)$, so $d^2/(ab+K+Z)=1-3s/d+O(n^{-2})$, and
$\Delta Z=2(\ell_x+\ell_{z_*}+1)/d+O(n^{-2})$. The latter follows by the inverse series: $E$ has bounded absolute row sums and changes in bounded support, the entries of $z$ are bounded, and the difference of $z^TE^j z$ is $O((j+1)C^{j+1})$ by telescoping. The log trace terms of order four and higher change by $O(n^{-2})$ in the scale of (8), as in §6 with bounded operator norms. The change of the numerator in the second line of (8), divided by three, is
$$
 -2(q_y+1)-2+1+2(-\ell_x+\ell_y+q_x-1+q_{z_*})
                    =-1+2(-\ell_x+\ell_y+q_{z_*}),
$$
using $q_x=q_y+2$. Thus (6) and (8) give
$$
           d^3\log(\tau'/\tau)
                = s-1-2q_y+2k_y+o(1).
$$
In the first configuration $q_y=-1-\theta$, so this is at least $2+o(1)$. In the second $q_y=-\theta$ and $s\ge1+O(1/n)$, again strictly positive for large order.

This final contradiction exhausts all subsequences and proves the theorem.
