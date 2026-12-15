# A larger lower constant for Aldous–Brightwell coincidence

Research manuscript. Consider two independent labelled random two-dimensional orders on \([n]\), each formed by intersecting two independent uniform total orders. Let \(Z_n\) be the largest subset of labels that is an antichain in *both* orders, and let \(X_n\ge Z_n\) be the largest subset on which the two induced orders coincide.

**Theorem.** For every \(c<4^{1/3}\), \(\Pr(Z_n\ge c n^{1/3})\to1\). In particular
\[
      \liminf_{n\to\infty}n^{-1/3}\mathbb EZ_n
          \ \ge\ 4^{1/3}=1.587401\ldots .
 \tag{1}
\]

This is a lower bound toward [Aldous–Brightwell's May 2001 Conjecture 1 and Subproblem 3](https://www.stat.berkeley.edu/~aldous/Research/OP/substructures_posets.pdf#page=5). Their §0.4 proposes a greedy simultaneous-antichain calculation without evaluating its constant; §§0.2–0.3 give numerical lower-bound approaches for coincidence and report \(0.728\) from the second one. The present proof counts overlaps exactly, and the result is for simultaneous antichains themselves. It does not claim existence of the limiting constant for \(Z_n\) or \(X_n\). The [separate collision result](COLLISION.md) is not used.

## 1. Two witnesses in one coordinate pair

For a single random order on labels let \(S,T\) be two \(m\)-subsets with \(r\) common labels, \(d=m-r\). Let \(q_{m,r}\) be the probability that both subsets are antichains in this single order. Reversing one of the two defining total orders turns antichain on \(S\) or \(T\) into equality of its two restricted rankings. Read the independent total orders on \(S\cup T\). To give identical restrictions on both \(S\) and \(T\), their rankings must agree on the sequence of the \(r\) common labels and on each of the two exclusive sequences of \(d\) labels. The common labels cut the order into \(r+1\) gaps. In gap \(i\), there must be the same numbers \(a_i,b_i\) from the two exclusive types in each total order; then the two fixed exclusive sequences can be interleaved there in \(\binom{a_i+b_i}{a_i}\) ways, independently for each order. Thus
\[
 q_{m,r}=\frac{r!\,(d!)^2}{((2m-r)!)^2}
            [x^d y^d]\big((1-x-y)^2-4xy\big)^{-(r+1)/2}.
 \tag{2}
\]
The single-gap series is
\[
 \sum_{a,b\ge0}\binom{a+b}{a}^2x^a y^b
   ={\rm CT}_z(1-(x+y)-y z-x/z)^{-1}
   =\big((1-x-y)^2-4xy\big)^{-1/2};
\]
the constant-term geometric series gives the middle identity by expanding
\((x+yz)^\ell(1+z^{-1})^\ell\), and the last identity by pairing equal powers of \(z,z^{-1}\).

Let \(s=(r+1)/2\). Expand in \(4xy/(1-x-y)^2\) in (2). The diagonal coefficient is
\[
 \begin{split}
 [x^d y^d]\big((1-x-y)^2-4xy\big)^{-s}
 &= \sum_{\ell=0}^{d}
   \frac{4^\ell(s)_\ell}{\ell!}\,
   \frac{(2s+2\ell)_{2d-2\ell}}{((d-\ell)!)^2}\\
 &=\frac{(r+2d)!}{r!}
   \sum_{\ell=0}^{d}\frac{1}{\ell!\,(1+r/2)_\ell\,((d-\ell)!)^2}.
 \end{split}
\]
Here \((x)_\ell=x(x+1)\cdots(x+\ell-1)\); the simplification uses \((2s)_{2\ell}=4^\ell(s)_\ell(s+1/2)_\ell\). Chu–Vandermonde,
\(\sum_{\ell=0}^d (-d)_\ell^2/(\ell!(z)_\ell)=(z+d)_d/(z)_d\), now gives
\[
         q_{m,r}=
       \frac{\Gamma(1+r/2+2d)\,\Gamma(1+r/2)}
       {\Gamma(1+r/2+d)^2\,(2m-r)!}.
 \tag{3}
\]
At \(r=0\) this is \(1/(m!)^2\), and at \(r=m\) it is \(1/m!\), as required.

## 2. Uniform second moment up to \(4^{1/3}\)

Let \(Y\) count the common antichains of size \(m=\lfloor c n^{1/3}\rfloor\), with fixed \(0<c<4^{1/3}\). The two coordinate-pair models are independent; therefore
\[
     \mathbb EY=\frac{\binom nm}{(m!)^2},\qquad
     \frac{\mathbb EY^2}{(\mathbb EY)^2}
       =\sum_{r=0}^m p_{n,m}(r) Q_{m,r}^{\,2},
 \tag{4}
\]
where \(p_{n,m}(r)\) is the intersection-size distribution of two independent uniform \(m\)-sets and \(Q_{m,r}=(m!)^2 q_{m,r}\). Write \(n^{\underline r}\) for the falling factorial. By the union bound on the event of containing a specified \(r\)-subset,
\[
   p_{n,m}(r)\le \frac{(m^{\underline r})^2}{r!\,n^{\underline r}},\qquad
   Q_{m,r}=\Gamma(1+r/2)
       \left(\frac{\Gamma(m+1)}{\Gamma(m-r/2+1)}\right)^2
       \frac{\Gamma(2m-3r/2+1)}{\Gamma(2m-r+1)}.
 \tag{5}
\]
The following uniform envelope is central:
\[
     p_{n,m}(r)Q_{m,r}^{\,2}
        \le C\sqrt{r+1}\left(\frac{m^3}{4n}\right)^r
                  \qquad(0\le r\le m).
 \tag{6}
\]
Here are the details throughout the full overlap range. The falling factorial in (5) contributes the bound
\[
          m^{\underline r}\le m^r e^{-r(r-1)/(2m)} .
\]
For \(h=r/2\), the small-argument gamma factor satisfies
\[
   \frac{\Gamma(m+1)}{\Gamma(m-h+1)}
        \le m^h\exp\!\left(-\frac{h(h-1)}{2m}+\frac{1}{8m}\right).
\]
For integer \(h\) this is the same product bound. For \(h=j+1/2\), log convexity of \(\Gamma\) bounds the extra factor by \(\sqrt{m-j+1/2}\); apply \(\log(1-u)\le-u\) to this factor and the \(j\) integer factors. The large-argument reciprocal factor satisfies
\[
    \frac{\Gamma(2m-3r/2+1)}{\Gamma(2m-r+1)}
                         \ \le\ (2m-3r/2)^{-r/2}.
\]
For a half step this follows from \(\Gamma(x+1/2)/\Gamma(x)\ge\sqrt{x-1/2}\) by log convexity, and the integer steps are directly bounded. Combine these bounds with \(n^{\underline r}\ge n^r e^{-O(m^2/n)}\). Relative to the displayed powers of \(m\) and \(2m\) in the product in (5), the residual exponential is bounded by
\[
       \exp\left(-\frac{3r^2}{2m}+\frac{2r}{m}+\frac{1}{2m}
                    -r\log(1-3r/(4m))+O(m^2/n)\right).
\]
Convexity of \(-\log(1-3u/4)\) on \(0\le u\le1\) bounds it from above by \(u\log4\). Since \(\log4<3/2\), this exponential is uniformly bounded. The resulting power factor, including \(r!\) and \(\Gamma(1+r/2)^2\), is
\[
                \frac{\Gamma(1+r/2)^2}{r!}
                        \left(\frac{m^3}{2n}\right)^r .
\]
Finally \(\Gamma(1+r/2)^2/r!\le C\sqrt{r+1}\,2^{-r}\) by Stirling (with small \(r\) absorbed). This proves (6) without assuming \(r\) fixed.

For completeness the second moment ratio itself converges. At each fixed \(r\), the upper bound for \(p_{n,m}(r)\) in (5) is asymptotically an equality, since conditional on containing a specified \(r\)-subset, the additional intersection has probability \(O(m^2/n)\). Formula (3) and the fixed-shift gamma asymptotic then yield
\[
     p_{n,m}(r)Q_{m,r}^{\,2}
              \longrightarrow\frac{\Gamma(1+r/2)^2}{r!}
                                   \left(\frac{c^3}{2}\right)^r .
\]
Bound (6) permits summation, so the limit of (4) is the corresponding finite positive series. In particular Paley–Zygmund gives a positive lower bound (depending on \(c\)) for \(\Pr(Y>0)\) for all sufficiently large \(n\).

## 3. Positive probability implies the lower asymptotic scale

Use the i.i.d. continuous-coordinate construction of the four rankings, so the \(n\) label-vectors are independent. If \(Z_n^{(-i)}\) is the optimum after deleting label \(i\), then \(0\le Z_n-Z_n^{(-i)}\le1\) and \(\sum_i(Z_n-Z_n^{(-i)})\le Z_n\): a label whose deletion loses a unit belongs to every optimum, hence to one fixed witnessing optimum. Tensorization of variance and the conditional-variance bound using the deletion value, measurable off label \(i\), show
\[
                {\rm Var}(Z_n)\le
                 \sum_i\mathbb E[(Z_n-Z_n^{(-i)})^2]\le \mathbb EZ_n .
\]
A direct first moment gives \(\mathbb EZ_n=O(n^{1/3})\), because
\(\Pr(Z_n\ge m)\le\binom nm/(m!)^2\) is exponentially small for \(m\ge c' n^{1/3}\) with any fixed \(c'>e\), by Stirling, and \(Z_n\le n\). Thus \(n^{-1/3}(Z_n-\mathbb EZ_n)\to0\) in probability. For each \(c<4^{1/3}\), positive probability of \(Z_n\ge\lfloor c n^{1/3}\rfloor\) from §2 forces \(\liminf n^{-1/3}\mathbb EZ_n\ge c\), or variance concentration would give a contradiction along a subsequence. Let \(c\) increase to the threshold to give (1). Applying the same concentration with slack below the threshold yields the stated probability tending to one.
