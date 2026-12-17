# Matroid independence h-vectors: equalities only inside the top plateau

Research candidate, 17 December 2026. Independent proof audit passed; final priority checking remains separate. Ordinary nonstrict log-concavity was already proved by Ardila–Denham–Huh and independently Berget–Spink–Tseng. This is a refinement using ADH's actual intersection formula.

**Theorem.** Let \(M\) be a finite matroid of rank \(r\), with independence h-vector \((h_0,\ldots,h_r)\). At every index \(1\le i<r\) where \(h_{i-1},h_i,h_{i+1}\) are positive,
\[
 h_i^2=h_{i-1}h_{i+1}\quad\Longleftrightarrow\quad
 h_{i-1}=h_i=h_{i+1}.                                                     \tag{1}
\]
Thus all log-concavity comparisons are strict except the interior of a flat maximal plateau and the uninteresting trailing zero equalities from coloops. In the case of equality, for every nonloop \(e\), \(h_{i-1}(M/e)=h_i(M/e)\).

Moreover, if \(F\) is a cyclic flat of \(M\) of rank \(i\) with \(1\le i<r\), and \(M\) has no coloops, then
\[
 h_i(M)^2-h_{i-1}(M)h_{i+1}(M)
 \ \ge\ h_{i-1}(M)\,
       \frac{h_i(M|F)^2}{h_{i-1}(M|F)}\ >0.                            \tag{2}
\]
Here cyclic means the restriction is coloopless. More generally the same certificate holds for a broken-circuit h-vector in positive internal indices, with a connected flat of rank \(i+1\) on the original matroid in place of \(F\), and the broken-circuit h-vector of its restriction on the right. Equations (1)–(2) are not a structural classification of which matroids have maximal plateaux, and do not claim all simple cosimple matroids have no plateau.

## 1. Indexing and the intersection input

Remove all loops of \(M\), which are absent from its independence complex. If a cyclic flat is specified, deleting its loops preserves its rank, cyclicity and restriction h-vector. Also remove all coloops for (1), which are cone vertices and add only trailing zeros to the h-vector. For a nonloop \(e\) after removing coloops, its contraction h entries on the positive range are unchanged by putting the coloops and loops back. A coloop \(e\) in the original \(M\) has \(h(M/e)=h(M)\) with one fewer trailing zero, so the claimed contraction equality also holds for it. We may assume \(M\) is loopless and coloopless. For \(r<2\) there is no claim. Write \(m=|E(M)|\) and use \(N=(M^*+p)^*\), the free coextension at \(p\). It has rank \(r+1\) on \(m+1\) elements, is simple and coloopless, and
\[
 r_N(S)=r_M(S)+\mathbf 1_{\{|S|>r_M(S)\}},
 \qquad r_N(S\cup\{p\})=r_M(S)+1
             \quad(S\subseteq E(M)).                                    \tag{3}
\]
These identities follow by duality from \(r_{M^*+p}(U+p)=\min(r_{M^*}(U)+1,m-r)\). In particular every old singleton, old pair, and pair containing \(p\) has full rank in \(N\); its dual has no loops since \(M^*\) is loopless and \(m-r\ge1\). Brylawski's free-coextension theorem identifies the independence h-vector of \(M\) with the reduced broken-circuit h-vector of \(N\). For any old element \(e\), \(N/e\) is also loopless/coloopless, and is the free coextension of \(M/e\): delete \(e\) in \(M^*+p\) and note it does not lower \(r(M^*)\), since \(e\) is not a loop of \(M\). This allows loops in \(M/e\); the free-coextension identity is still valid. That rank-one-to-rank-two boundary causes no problems below.

Use [Ardila–Denham–Huh, *Lagrangian geometry of matroids*](https://arxiv.org/abs/2004.13116), Theorems 1.1–1.2, Proposition 4.19 and Theorems 5.28–5.29 (numbering in arXiv PDF). The conormal ring of \(N\) has top degree \(D=m-1\). Write \(\pi\) for projection to the Bergman fan, \(\alpha\) for its usual first Chow class, \(\gamma=\pi^*\alpha\), and \(\delta\) for ADH's other nef class. With \(k=r-i\) we have \(1\le k\le r-1\) and \(D-k-1\ge0\), including \(r=2,\ i=k=1\). Put
\[
 \langle u,v\rangle=\deg\bigl(u v\,\gamma^{k-1}\delta^{D-k-1}\bigr).
\]
Then \(\langle\gamma,\gamma\rangle=h_{i-1}(M)\), \(\langle\gamma,\delta\rangle=h_i(M)\), \(\langle\delta,\delta\rangle=h_{i+1}(M)\). For a nef \(v\), ADH Theorem 5.29 gives \(\langle u,v\rangle^2\ge\langle u,u\rangle\langle v,v\rangle\) for any \(u\). In particular the form is negative semidefinite on \(\gamma^\perp\), since \(h_{i-1}(M)>0\). If its Gram determinant on \(\gamma,\delta\) vanishes, then \(\delta-\rho\gamma\), \(\rho=h_i/h_{i-1}\), has square zero on \(\gamma^\perp\) and so is orthogonal to that entire subspace (apply the negative semidefinite form to that vector plus a scalar multiple of any other vector). Hence it is in the radical of the whole form. This argument uses no strict Hodge–Riemann assertion on the nef boundary.

For a nonempty proper flat \(A\) in a loopless/coloopless matroid \(N\), let \(x_A\) denote its ray class in the Bergman fan. For a proper nonempty flag \(\mathcal F\) of \(j\) flats, the identity we use is
\[
 \deg\bigl(\pi^*x_{\mathcal F}\,\delta^{D-j}\bigr)
     = \prod_{[G,H]\text{ consecutive in }\varnothing,\mathcal F,E(N)}
                   \beta(N|H/G).                                        \tag{4}
\]
This is ADH Proposition 4.19, equivalently Theorem 1.1 with the sign canceled by the signed CSM weight. All rank-one loopless intervals have \(\beta=1\), even with parallel elements.

We will use the upper-flat module identity: multiplying by \(x_A\) identifies expressions in flats strictly above \(A\) with those in the Chow ring of \(N/A\), as a linear map **from** that ring, not an asserted isomorphism. Indeed the assignments \(x_H\mapsto x_{H\cup A}\), followed by multiplication by \(x_A\), kill nonchains and the defining linear differences of sums over \(b\) and \(b'\) outside \(A\). All flats incomparable with \(A\) are killed and none below \(A\) contains either \(b\) or \(b'\). The class \(\alpha\) can be represented by \(\sum_{G\ni b}x_G\) with \(b\notin A\), and therefore acts in this module as the contraction's \(\alpha\). For subsequent use one can express \(\alpha^s\) as a sum of square-free monomials of length \(s\) in the contraction ring: extend each current flag using the representative \(\sum_{G\ni b}x_G\) with \(b\) outside its current largest proper flat. Only strictly larger compatible flats survive. If \(s=\operatorname{rk}(N/A)-1\), \(\alpha^s\) equals the monomial of any maximal chain in that contraction: the top Chow group is one-dimensional and both have degree one by the ordinary Bergman degree map.

## 2. Singleton rays and the global equality test

Put \(\xi_e=\pi^*x_{\{e\}}\), a valid ray because \(N\) is simple. By the upper-flat module identity, (4), and \(\beta(N|e)=1\), 
\[
 \begin{split}
 \langle\gamma,\xi_e\rangle
   &= \deg(\pi^*(x_e\alpha^{k})\,\delta^{D-k-1})
      = h_{i-1}(M/e),\\
 \langle\delta,\xi_e\rangle
   &= \deg(\pi^*(x_e\alpha^{k-1})\,\delta^{D-k})
      = h_i(M/e).                                                     \tag{5}
 \end{split}
\]
In each case expand the indicated \(\alpha\) power in the upper module by flags and read (4): after the initial rank-one interval, the product over the remaining intervals is exactly the conormal degree formula in \(N/e\). Its top conormal degree is \(D-1\), so the powers of \(\delta\) are exactly the ones in that formula. The reduced broken-circuit ranks in \(N/e\) give coefficient indices \(r-1-k=i-1\) and \(r-1-(k-1)=i\). This remains valid at \(i=r-1\), where the second entry can be the top coefficient of \(M/e\).

If \(h_i^2=h_{i-1}h_{i+1}\), the radical property and (5) give
\[
                      h_i(M/e)=\rho h_{i-1}(M/e)
              \quad\text{for every }e\in E(M).                        \tag{6}
\]
For \(f_M(x)=\sum_j f_j(M)x^j=(1+x)^r h_M(x/(1+x))\), counting an independent set with a marked element gives \(\sum_e f_{M/e}(x)=f'_M(x)\). Change variables to \(t=x/(1+x)\), factor \((1+x)^{r-1}\), and compare \(t^j\) to obtain the exact contraction sum
\[
                   \sum_e h_j(M/e)=(r-j)h_j(M)+(j+1)h_{j+1}(M).
                                                                          \tag{7}
\]
Sum (6), insert (7) for \(j=i,i-1\), and use \(h_{i+1}=\rho h_i\), \(h_i=\rho h_{i-1}\). The difference left minus right is \((\rho-1)h_i\); hence \(\rho=1\). This proves (1) and the contraction equality. The converse in (1) is immediate. The ADH nonstrict inequality and the absence of internal zeros imply that three consecutive equal positive coefficients are necessarily on the global maximal plateau: the successive ratios are nonincreasing.

## 3. Connected flats give a quantitative gap

For cyclic \(F\subset E(M)\) of rank \(i\), let \(A=F\cup\{p\}\). Equation (3) makes \(A\) an \(N\)-flat of rank \(i+1\); \(N|A\) is the free coextension of \(M|F\) by the same rank identity. Moreover it is connected: every \(e\in F\) lies on some \(M|F\)-circuit \(K\), and \(K+p\) is an \(N|A\)-circuit by (3), so \(e\) shares the circuit-connected component of \(p\). There are no loops or coloops in \(N|A\). Set \(\xi=\pi^*x_A\). The integers \(c=\beta(N|A)=h_i(M|F)>0\), \(b=h_{i-1}(\mathrm{BC}(N|A))=h_{i-1}(M|F)>0\) are the local h coefficients (for \(i=1,\ b=h_0=1\)). Here \(\mathrm{BC}\) denotes the reduced broken-circuit complex.

As \(N/A\) has rank \(k\), the upper module gives \(x_A\alpha^{k}=0\) and \(x_A\alpha^{k-1}=x_A x_{\mathcal L}\), with \(\mathcal L=(A_1,\ldots,A_{k-1})\) any maximal flag strictly above \(A\). Apply (4) to get
\[
                 \langle\gamma,\xi\rangle=0,\qquad
                 \langle\delta,\xi\rangle=c.                          \tag{8}
\]
For the self-pair choose \(a\in A\) and \(b'\in A_1\setminus A\) if the flag is nonempty, else any \(b'\notin A\) (then \(A\) is a hyperplane). Multiply the linear relation between sums over \(a\) and \(b'\) by \(x_A x_{\mathcal L}\). Every strictly upper flat comparable with the whole flag contains \(A_1\), and hence contributes to both sides, or there is none in the hyperplane case. All incompatible terms vanish. The sole \(x_A\) term and the strictly lower flats therefore give
\[
          x_A^2 x_{\mathcal L}
               = -\sum_{\varnothing\ne G\subsetneq A,\ a\in G}
                          x_G x_A x_{\mathcal L}.
\]
Each degree in (4) for a summand is \(\beta(N|G)\beta((N|A)/G)\), because all strictly upper intervals are rank one. The sum of those products is \(b\) by the same ADH degree formula in \(N|A\) with one \(\alpha\)-factor represented using \(a\). Hence \(\langle\xi,\xi\rangle=-b\).

Apply ADH Theorem 5.29 with nef second argument \(\gamma\) and first argument \(\delta+t\xi\), which need not be nef. Equations (8) yield
\[
 h_i^2\ge h_{i-1}\bigl(h_{i+1}+2tc-t^2 b\bigr).
\]
Taking \(t=c/b\) proves (2). The proof of this section uses only a connected flat of rank \(i+1\) inside a general loopless/coloopless \(N\) of rank \(r+1\), so gives the claimed broken-circuit companion directly with its restriction's broken-circuit coefficients. The singleton-contraction argument in §2 instead relies on \(N\) being a free coextension and is not asserted for general broken-circuit h-vectors.

## 4. Scope and priority

ADH [arXiv:2004.13116, Thm. 1.4](https://arxiv.org/abs/2004.13116) and [Berget–Spink–Tseng, Duke Math. J. 172 (2023), 3475–3520](https://doi.org/10.1215/00127094-2023-0021) already establish ordinary weak log-concavity, previously conjectured by Dawson (and Brylawski for broken circuits). Huh's characteristic-zero case is [Adv. Math. 270 (2015), 49–59](https://doi.org/10.1016/j.aim.2014.11.002), with Brylawski's free-coextension bridge in §2.2. ADH's proof uses the mixed signature and does not state (1) or (2) in its main theorem and application. The argument here probes equality through individual Bergman rays of its exact bilinear form. [Murai–Nagaoka–Yazawa, JCTA 181 (2021), 105351](https://doi.org/10.1016/j.jcta.2020.105351), and [Chan–Pak, *Log-concave poset inequalities*, Theorem 1.8](https://arxiv.org/abs/2110.10740) classify equality for independent-set counts / Mason's stronger normalized **f**-vector inequalities, not shifted h-coefficients. [*Complementary vectors of simplicial complexes*, Forum Math. Sigma 2026](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/complementary-vectors-of-simplicial-complexes/27A13C257BF97E542E21509201273176) discusses the confirmed weak h-conjecture, plus smaller Brylawski ultra-log-concavity counterexamples, not this equality criterion. A targeted exact-language and campaign-corpus screen so far did not reveal the geometric-equality exclusion or the cyclic-flat deficit. Priority is provisional, not a second resolution of Dawson.

A genuine equality example is the rank-four uniform matroid on five elements with one element duplicated in parallel: \(h=(1,2,2,2,2)\). It is connected, even representable, so strict LC in all indices was never possible. This example already occurs as an h-vector in *Complementary vectors*; this note gives the structural restriction that such equalities lie on a flat top and, in particular, cannot occur at a cyclic-flat rank.

**Sharpness of the cyclic-flat deficit, in an unbounded graphic family.** Let \(M\) be the cycle matroid of the theta graph of three internally disjoint paths of lengths \(1,b,c\), with \(2\le b<c\); \(r=b+c-1\). Its three circuits have sizes \(b+1,c+1,b+c\), and the union of any two is the ground set of size \(r+2\). Thus through rank \(r\) a dependent set is counted by exactly one of the first two circuit-containment terms (the third size is already \(r+1\)). Transforming the independent-set polynomial by \(h(t)=(1-t)^r f(t/(1-t))\) consequently gives, up to \(t^r\),
\[
 h(t)=\frac{1-t^{b+1}-t^{c+1}}{(1-t)^2},\qquad
 h_j=j+1-\max(0,j-b)-\max(0,j-c).
\]
The 1-edge and \(c\)-edge paths together form a cyclic flat of rank \(c\): they form a circuit, and the other path has length at least two with all internal vertices outside the circuit, so there is no further induced edge. This restriction is \(U_{c,c+1}\) and its h-vector is all ones. At \(i=c\), the triple is \((b+1,b+1,b)\), so (2) is exact with both sides equal to \(b+1\). Also the plateau from \(b\) through \(c\) can be arbitrarily long. This is a sharpness example for the new bound, not a discovery about theta-graph h-vectors.

Diagnostic: a deterministic random-binary replay enumerated 530 interior inequalities, found 5 equalities and verified the corresponding 31 contraction ties, and checked 1,577 cyclic-flat gap comparisons (4 were exact equalities); no exceptions. This replay is not used as a proof.
