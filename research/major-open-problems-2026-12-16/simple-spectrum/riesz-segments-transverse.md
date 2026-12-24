# Exponential Riesz bases on finite unions of line segments with no distinct parallel supporting lines

**Theorem.** Let $S$ be a finite union of nondegenerate line segments in $\mathbb R^d$ and let $\sigma$ be length measure on $S$. Assume that after merging collinear pieces there are no two distinct parallel supporting lines, or that all lines are parallel. There exists a set of real frequencies $\Xi\subset\mathbb R^d$ for which
\[
     \{x\longmapsto e(\xi\cdot x):\xi\in\Xi\},\qquad e(t)=\exp(2\pi i t),
\]
is a Riesz basis of $L^2(\sigma)$. The same conclusion holds with any density bounded above and below by positive constants relative to $\sigma$.

This answers [Kolountzakis–Lai, §6.3, Question 3](https://arxiv.org/pdf/2507.00581#page=25) for polygonal boundaries subject to the stated direction hypothesis, but does not cover arbitrary polygons. The separate [square construction](riesz-square-boundary.md) covers [(Qu) of Lai–Sheynis](https://arxiv.org/pdf/2309.14625#page=3). No orthogonality is claimed. The measure here is one-dimensional, not area measure on a polygon.

We use [Kozma–Nitzan, *Combining Riesz bases*, Corollary 2](https://arxiv.org/pdf/1210.6383#page=12), stated also as [Theorem 1 of *Combining Riesz bases in $\mathbb R^d$*](https://arxiv.org/pdf/1501.05257#page=1): any finite union of intervals in $[0,1]$ of positive measure admits an exponential Riesz basis with frequencies contained in $\mathbb Z$. We do not need their nesting assertion.

## 1. Reduction and the parallel case

The density assertion follows by equivalence of norms. In dimension one the interval result applies directly. In dimensions above two take a generic linear projection into the plane. It is nonconstant on every supporting line, takes nonparallel direction pairs to independent directions, and takes distinct parallel lines to distinct parallel lines: these are finitely many nonvanishing polynomial conditions, for the last condition applied to a direction and an independent displacement. Thus the map is injective up to finitely many crossings after merging collinear segments, and the projected measure differs from length measure by constant positive factors on the lines. Frequencies pull back by the transpose. It suffices to work in the plane.

Merge the pieces on each affine line into a finite union of intervals; crossings of distinct lines are null. If all lines are parallel, use coordinates $(x,y)$ in which they are $y=y_j$ with horizontal sections $E_j\subset[0,1]$, $1\le j\le r$. Let $m(x)=\#\{j:x\in E_j\}$ and $F_k=\{m\ge k\}$. Discard null $F_k$. Choose distinct phases $z_j=e(\epsilon y_j)$ by taking $\epsilon>0$ sufficiently small. At each $k$ take frequencies $(n,(k-1)\epsilon)$ for $n$ in an integer Riesz spectrum of $F_k$. The scalar sums $f_k(x)$ with those integer frequencies are boundedly synthesized on all of $[0,1]$. The output at $x$ has entries
\[
       \sum_k z_j^{k-1} f_k(x)\quad (j:x\in E_j).
\]
Regard columns $1,\ldots,m(x)$ as a square Vandermonde matrix. Its inverse is uniformly bounded by the finitely many possible active sets. Applying the inverse identifies the output space with $\bigoplus_k L^2(F_k)$; in row $k$ the result is $f_k|_{F_k}$ plus bounded terms from columns with indices $>m(x)\ge k$. The resulting finite block upper triangular map has invertible diagonal, proving the assertion.

Henceforth there are at least two directions. A **class** $D$ is all the supporting lines of one direction. For each line $l$ fix an affine parametrization $p_l(t)=p_l(0)+tv_l$ so its part of $S$ corresponds to a finite union $E_l\subset[0,1]$ with essential endpoints 0 and 1, that is, with intervals ending there. Write $H_l=L^2(E_l,dt)$, ignoring the equivalent constant length factors. We will use a fixed reference basis on each line. Its coefficient indices are called **slots**; coordinates always refer to the inverse of that basis synthesis, not to inner products with the basis itself.


## 2. A large gain from a finite group of exponentials

Each class is now a single line. Choose an integer Riesz spectrum $\Lambda_l$ on $E_l$ and let $U_l:\ell^2(\Lambda_l)\to H_l$ be its synthesis, $U=\bigoplus_l U_l$. For each target line $l$ choose another line $a=a(l)$ as anchor, and let $p_a(\alpha)$ be the intersection of the two full lines, irrespective of membership in $S$.

Choose positive integers $M\to\infty$ along which $\Lambda_a-M\to\Gamma\subset\mathbb Z$ pointwise. The limit is again a Riesz spectrum of $E_a$ with the same bounds: finite synthesis inequalities pass by stabilization and the lower frame inequality passes by dominated convergence against the squared integer Fourier coefficients of any fixed $f\in H_a$ extended by zero to $[0,1]$. Fix $q=1/2$ and expand $e(qt)$ on $E_a$ in this integer limit basis with coefficients $c_n$. They cannot belong to $\ell^1$, since otherwise the expansion would be a continuous periodic function agreeing with $e(qt)$ at both 0 and 1 by equality almost everywhere on intervals ending there.

For any prescribed large $L$, choose a finite $F=F_l\subseteq\Gamma$ with
\[
  \left|e(q\alpha)-\sum_{n\in F}c_ne(n\alpha)\right|\ge 2L.
\]
Indeed some sector of angular width $\pi/3$ contains terms with divergent total absolute sum, and we can project onto its central ray. For every sufficiently late $M$ in our subsequence, $M+F\subseteq\Lambda_a$ and the corresponding coefficients $b_n(M)$ of $e((M+q)t)$ at slots $M+n$ in the original basis tend to $c_n$. To see this, approximate $e(qt)$ to error $\beta$ in the limit basis by a finite partial expansion containing $F$. Modulation by $e(Mt)$ gives an original partial expansion with the same error for all large $M$; the original inverse bound controls the coefficient error by $\|U_a^{-1}\|\beta$. Let $\beta\to0$. In particular
\[
 d_M=e(q\alpha)-\sum_{n\in F} b_n(M)e(n\alpha),
 \qquad |d_M|\ge L,\qquad \|b(M)\|_2\le\|U_a^{-1}\|.
 \tag{1}
\]
Here $b(M)$ denotes the restriction to $F$.

## 3. Target and reserved slots

For a target slot $(l,m)$ choose one such $M$. Write $p_l(t)=p_a(\alpha)+(t-h)v_l$. Take the $|F|+1$ unique frequencies
\[
        \xi_n\cdot v_l=m,\qquad \xi_n\cdot v_a=M+n,
                 \qquad n\in F\cup\{q\},
\]
and use columns $e(\xi_n\cdot(x-p_a(0)))$, changing only constant phases. Reserve the $|F|$ slots $(a,M+n)$, $n\in F$. We use one scalar datum $u$ for the target and $w\in\mathbb C^F$ for the reserved slots. Set
\[
 z_q=\frac{u\,e(m h-M\alpha)-\sum_{n\in F}w_n e(n\alpha)}{d_M},
 \qquad z_n=w_n-b_n(M)z_q \quad(n\in F).
 \tag{2}
\]
The corresponding column sum restricted to $l$ is exactly $u e(mt)$. On $a$ its reference coordinates at the reserved slots are exactly $w_n$ by (1). This is a square invertible coefficient transformation with both norms uniformly bounded once $L,F_l$ are fixed: the inverse is precisely the two displayed output-coordinate readings and (1) gives a uniform forward bound. For $w=0$, $\|z\|_2\le C|u|/L$ where $C$ is independent of the size of $F$ and of $L$.

Enumerate all line slots. At step $k$ take the first slot neither targeted nor reserved earlier, and choose $M$ so late that all its reserved slots are fresh. Only finitely many slots have been used at a finite stage. Each slot is eventually either a target or reserved, exactly once. We impose two further conditions as follows.

* For each line $b$ collect all scalar slopes $\xi_n\cdot v_b$ of columns whose target line is not $b$. Within one block the differences are a fixed nonzero multiple of $n-n'$ since $v_b$ is not parallel to $v_l$. They are thus uniformly separated independently of $L,F,M$. For the fixed current target, every such slope goes to infinity in modulus as $M\to\infty$. Require separation of at least one from all previously collected slopes on that line. Consequently the off-target synthesis (on all lines except each column's own target line) has norm at most $C_0$ into reference coordinates, independently of $L,F$: on each line separated exponentials have a uniform Bessel bound, and there are finitely many bounded $U_b^{-1}$. The Bessel estimate follows by a smooth nonnegative compactly supported majorant of the unit interval and Schur's test on the rapidly decreasing Fourier kernel. All frequencies are distinct: between blocks with distinct targets, additionally avoid the finite list of old vectors by taking $M$ large.
* Make the matrix of all off-target interactions with reserved slots **of other blocks** have Hilbert–Schmidt norm at most a prescribed $\gamma>0$, in raw column coordinates before (2). New columns tested on old reserved slots tend to zero on each off-target line by the Riemann–Lebesgue lemma applied to the dual basis functions of those fixed slots. Old off-target columns tested on new reserved slots tend to zero because each fixed column's reference coefficients belong to $\ell^2$ and the reserved indices escape to infinity. The finitely many entries between the new block and all old ones in both directions can therefore have total squared modulus at most $\gamma^2 2^{-k}$, simultaneously with every previous condition. Interactions on the target line itself are excluded since (2) already gives the exact full output there.

## 4. Invertibility

Order reference coordinates as reserved slots followed by targets, and likewise order the artificial inputs as $(w,u)$. The direct sum of (2) is an isomorphism onto the full raw coefficient space, of norm at most some $C_1$ independent of the particular late centers. The actual synthesis in reference coordinates after this change has the form
\[
         (w,u)\ \longmapsto\ (w+R(w,u),\ u+Bw+Au).
\]
Indeed the target line of each block contributes exactly its target slot, and its own reserved outputs are precisely $w$. All other reserved interactions are as in the second condition, giving $\|R\|\le\gamma C_1$. The off-target synthesis bound gives $\|B\|\le C_0 C_1$ and $\|A\|\le C_0 C/L$. First choose $L$ sufficiently large that $\|A\|\le1/2$, then fix the finite sets and bounds, then take $\gamma$ so small that the displayed map is invertible by perturbation of the lower triangular map with $R=0$ (its inverse norm is bounded in terms of $1+C_0 C_1$). All identities first hold on finite data and extend by boundedness. Composing with $U$ and undoing (2) proves the Riesz basis assertion.


The proof was independently checked. The novelty of the construction under these direction hypotheses is provisional; configurations mixing parallel supporting lines with other directions are not covered by this argument.
