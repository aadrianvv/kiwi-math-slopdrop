# The left Hammersley stationary density, and why every earlier particle matters

Research manuscript, 18 December 2026. Companion to the fixed-pile joint functional CLT.

**Primary question and priority.** [Aldous's February 2018 question](https://www.stat.berkeley.edu/~aldous/Research/OP/left_Hamm.html) asks for a fairly explicit stationary law for the drift-jump particles with speed \(x\) and unit Poisson rain. The [Aldous–Diaconis 1993 notes, (42) and (45)–(48), printed pp. 36 and 38](https://www.stat.berkeley.edu/~aldous/Research/OP/patience.pdf#page=39), already identify the joint law as Poisson arrival locations at random first-row indices and give the \(k=2\) density. The same §4.2 asks whether locations are Markov in pile index, guessing not. [Borodin–Olshanski, 2004/2006, §§1–2](https://arxiv.org/abs/math-ph/0402064) give the full diagram process along deterministic space-like paths; [Nica, 2017, Theorem 3.2 and Remark 3.3](https://arxiv.org/pdf/1404.4015#page=5) give explicit joint shape laws in skew Schur functions for the decorated Poissonized Robinson–Schensted process. Those general frameworks already encode the stationary law via first-row jump times. Formula (1) directly extracts its actual joint *density* at every fixed \(k\), in determinants of order at most \(k\), with a certified finite-tail approximation. The distinct structural conclusion is that the next-particle law genuinely depends on each individual earlier position, so the stronger failure of every finite Markov order (even after anchoring at the first position) has a proof. Targeted searches found no prior statement of these history-dependence conclusions. No novelty is claimed for the underlying Poissonized Plancherel process.

## 1. Explicit stationary joint density

Use the unit Poisson process in the original quadrant. At physical time zero the configuration is given by the \(k\) minimal last cards of increasing subsequences of lengths \(1,\ldots,k\) in the strip \(0<s<1\), read in increasing \(s\); hence the \(j\)-th position \(X_j\) is the first \(x\) where the LIS of the points in \([0,x]\times(0,1)\) reaches \(j\). Indeed the existence of an increasing chain does not depend on which coordinate is used as the reading direction. This is the stationary law: the usual change \(x=sy,\ t=\log s\) turns the quadrant rain into a unit-intensity rain in physical coordinates and scaling \((y,s)\mapsto(e^{-u}y,e^us)\) preserves its law, giving exactly the stated drift and nearest-right jumps. The stationary law is unique as in the original setup. Equivalently, one can couple any initial first \(k\) state at time zero to this version with the same future rain: in undrifted coordinates, for large integer physical \(t\), \([0,e^{-t/2}]\times(1,e^t]\) lies below both initial first particles and contains a \(k\)-chain eventually almost surely by the diagonal-box bound and Borel–Cantelli. All first \(k\) tops are then determined by those smaller-coordinate points alone and agree.

For \(0<x_1<\cdots<x_k\) put \(a_j=x_{j+1}-x_j\) for \(1\le j<k\). Let \(\mu^0=\varnothing\) and sum over nested partitions \(\mu^0\subseteq\mu^1\subseteq\cdots\subseteq\mu^{k-1}\) with \(\mu^j_1\le j\) (empty partition of width zero allowed). Set \(r_j=|\mu^j|-|\mu^{j-1}|\), \(R=\sum_j r_j\), and let \(f^{\lambda/\eta}\) count standard tableaux of skew shape \(\lambda/\eta\), so \(f^\lambda=f^{\lambda/\varnothing}\). Then the density is
\[
 p_k(x_1,\ldots,x_k)
 =e^{-x_k}\!
 \sum_{\mu^0\subseteq\cdots\subseteq\mu^{k-1},\ \mu^j_1\le j}
 \frac{f^{(k,\mu^{k-1})}}{(k+R)!}
 \prod_{j=1}^{k-1}\frac{a_j^{r_j} f^{\mu^j/\mu^{j-1}}}{r_j!}.
\tag{1}
\]
In particular \(p_k\ge e^{-x_k}/k!>0\). Every coefficient is explicit: the [Aitken–Feit determinant, as presented in Adin–Roichman Theorem 5.6](https://arxiv.org/pdf/1408.4497#page=18), is
\[
 f^{\lambda/\eta}/|\lambda/\eta|!
  =\det[1/(\lambda_\alpha-\eta_\beta-\alpha+\beta)!]_{\alpha,\beta=1}^{\ell(\lambda)}
\]
where negative factorial reciprocals are zero. Transposing the diagrams first keeps the orders \(\le j\) for the factors and \(\le k\) for the terminal determinant, irrespective of \(R\). The conditional counts for given \(r_1,\ldots,r_{k-1}\) have coefficient in \([0,1]\) after the sum over shapes and before multiplying by \(\prod a_j^{r_j}/r_j!\). It follows that cutting at \(R\le M\) incurs absolute error at most
\[
 e^{-x_1}\Pr\{\operatorname{Pois}(x_k-x_1)>M\}.
\tag{2}
\]
There are only polynomially many diagram chains in a cutoff \(M\) for fixed \(k\), since each lower partition is specified by at most \(j\) column lengths with sum at most \(M\).

To prove (1), read the Poisson points instead in increasing \(y\) (the growing coordinate \(x\)). Their \(y\)-locations are the rate-one Poisson times and their other coordinates are independent uniform marks. Let \(b_j\) be the index at which the marks first attain LIS length \(j\). Then \(b_1=1\), \(b_{j+1}=b_j+1+r_j\), and the joint density of the times with those indices is \(e^{-x_k}\prod a_j^{r_j}/r_j!\) by the independent grouped exponential spacings. The mark permutation up to \(b_k=k+R\) is independent of those times and is uniform. In RSK's recording tableau, the first row receives precisely the labels \(b_j\), with all other labels recording insertions below the first row. At the end of each gap \(j\) those lower rows form \(\mu^j\), with width \(\le j\) because the top row has length \(j\) until the next \(b_{j+1}\). A block of \(r_j\) lower insertions is exactly a standard tableau of the indicated skew shape: every intermediate shape stays within the width cap because the end does. The number of compatible recording tableaux for each nested sequence is the product of the skew counts. Each has \(f^{(k,\mu^{k-1})}\) insertion tableaux, giving the factor divided by \((k+R)!\). This proves (1) and the probability bound used in (2). For \(k=2\), the shapes \(\mu^1=(1^{r_1})\) give \(f^{(2,1^{r_1})}=r_1+1\); (1) reduces exactly to the old two-particle formula.

## 2. The next-particle law cannot forget any preceding position

For every \(i\ge2\) and every \(h\in\{1,\ldots,i-1\}\), the conditional law of \(X_{i+1}\) given \(X_1,\ldots,X_i\) is not measurable with respect to the list omitting \(X_h\). In particular the position process in pile index is not Markov of any fixed finite order, even with nonhomogeneous transition kernels. The anchored process \(Z_j=X_j-X_1\), \(j\ge2\), is also not Markov of any fixed finite order: for every \(i\ge3\) its next-position law with the full anchored past is not measurable after deletion of any \(Z_h\), \(2\le h<i\).

**Boundary hazard.** Define, using the continuous density extension,
\[
 H_i(x_1,\ldots,x_i)=
 \lim_{\varepsilon\downarrow0}
 \frac{\Pr(X_{i+1}\le x_i+\varepsilon\mid X_1=x_1,\ldots,X_i=x_i)}{\varepsilon}
 =\frac{p_{i+1}(x_1,\ldots,x_i,x_i)}{p_i(x_1,\ldots,x_i)}.
\]
This conditional version is legitimate since the denominator is positive on the open ordered domain. By (1), its numerator and denominator are \(e^{-x_i}N_i(a)\) and \(e^{-x_i}D_i(a)\), respectively, where \(a=(a_1,\ldots,a_{i-1})\). Both functions are analytic near \(a=0\) by absolute domination of (1) by the multivariate exponential series. In \(N_i\) the new final gap is zero, so exactly the same lower shape chains occur as in \(D_i\), with \(f^{(i+1,\mu)}/(i+1+R)!\) replacing \(f^{(i,\mu)}/(i+R)!\). In particular \(N_i(0)=1/(i+1)!\), \(D_i(0)=1/i!\). Write \(S=\sum a_j=x_i-x_1\).

At degree one there is one off-row box and its only lower path is permitted in every gap. Thus the linear coefficients of \(N_i,D_i\) are \((i+1)S/(i+2)!\) and \(iS/(i+1)!\). Taking the ratio gives
\[
 H_i=\frac1{i+1}+\frac{S}{(i+1)^2(i+2)}+O_i(S^2).
\tag{3}
\]
Termwise differentiated analyticity implies a strictly negative \(\partial_{x_1}H_i\) for sufficiently small \(S\), keeping other \(x\)'s fixed.

**Every interior history position.** Fix \(2\le h<i\) and change \(x_h\) alone, which changes the two gaps \(a_{h-1},a_h\) in opposite directions. For a term of total degree \(d<h\), any lower tableau uses at most \(d\) lower boxes, so neither of the two width bounds \(h-1,h\) restricts how the block of additions across the union of those gaps is split between them. For a fixed lower chain through the other gaps and fixed total in these two, the number is independent of the split. Summing over it by the binomial identity makes the term depend on \(a_{h-1},a_h\) only through their sum. At degree \(h\) the same holds for every terminal lower shape except \((h)\): all the others have width \(\le h-1\).

For each gap-count vector, the shape \((h)\) has just one lower chain, with current lower width the accumulated number of lower boxes. If the restrictions in gaps \(1,\ldots,h-2\) are satisfied, there is just one additional possible obstruction at gap \(h-1\): all \(h\) boxes have already been inserted by then. Later width bounds are at least \(h\). Without this last obstruction summing the two gaps again makes the polynomial invariant under the split; the subtracted homogeneous term is
\[
 F_h(a)=
 \sum_{\substack{r_1+\cdots+r_{h-1}=h\\r_\ell\ge0,\ \sum_{\ell\le j}r_\ell\le j\ (j\le h-2)}}
       \prod_{\ell=1}^{h-1}\frac{a_\ell^{r_\ell}}{r_\ell!}.
\]
All its coefficients are nonnegative, and \(\partial_{a_{h-1}}F_h\ge a_{h-1}^{h-1}/(h-1)!\) because the summand with all \(h\) boxes in gap \(h-1\) occurs. The relevant terminal dimension weights at degree \(h\) are
\[
 b_{m,h}=\frac{f^{(m,h)}}{(m+h)!}
        =\frac{m-h+1}{(m+1)!\,h!}
 \quad(m=i,i+1),
\]
from the two-row hook formula. Consequently, differentiating \(H_i=N_i/D_i\) gives
\[
 \partial_{x_h}H_i
 =-\frac{h}{h!(i+1)^2(i+2)}\,\partial_{a_{h-1}}F_h(a)
   +O_i(S^h).
\tag{4}
\]
Indeed lower-degree derivative terms vanish; the leading coefficient is \(i![b_{i+1,h}-b_{i,h}/(i+1)]\), and the homogeneous analytic remainder after differentiation is \(O_i(S^h)\) on the positive orthant. If the gaps are all comparable and sufficiently small, (4) is strictly negative, since its leading term has order \(S^{h-1}\). In particular the dependence on \(x_h\) cannot be erased almost everywhere: the joint density is strictly positive on every small open ordered box around such a point, and the derivative is nonzero there, so Fubini and continuity rule out dependence on only the other variables. If the conditional law were measurable without \(X_h\), so would its boundary hazard be, by taking the limits of the conditional probabilities at a sequence of positive \(\varepsilon\).

Finally by (1) the variables \((X_1,Z_2,\ldots,Z_i)\) have density \(e^{-x_1}\) times a function of the anchored gaps alone, since \(x_i=x_1+\sum a_j\). Thus \(X_1\) is independent of the entire anchored sequence, and \(H_i\) also depends only on these gaps. The same derivative calculation and positive anchored density therefore rule out forgetting any \(Z_h\) before the current location. This proves the two claimed finite-memory obstructions, while the full Young diagram remains a Markov hidden state.
