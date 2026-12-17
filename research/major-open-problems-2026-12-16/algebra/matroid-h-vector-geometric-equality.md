# Matroid independence h-vectors: an exact structural equality criterion

Research candidate, 17 December 2026. Independent proof audit passed for the geometric and structural criteria; final priority checking remains separate. Ordinary nonstrict log-concavity was already proved by Ardila–Denham–Huh and independently Berget–Spink–Tseng. This is a refinement using ADH's actual intersection formula.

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

## 5. A series-class obstruction; all size-at-most-two series classes are strict

After discarding loops and coloops, let \(M\) have rank \(r\). A singleton counts as a series class of size one. If \(h_i^2=h_{i-1}h_{i+1}>0\) at \(1\le i<r\), then:
1. There is a series class of size at least \(r-i+2\).
2. There is **no** series class of size exactly \(r-i+1\).

In particular every matroid whose series classes have size at most two is strictly log-concave at all positive internal indices. This includes all cosimple matroids, without requiring simplicity or representability.

Indeed fix a nonloop \(e\) in a series class of size \(s\). Set \(D=M\setminus e,\ Q=M/e\), and \(d_j=h_j(D), q_j=h_j(Q)\), extended by zero out of range. Since \(M\) is coloopless, \(D\) still has rank \(r\); ordinary deletion–contraction gives \(h_j(M)=d_j+q_{j-1}\). The coloops of \(D\) are exactly the \(s-1\) remaining members of \(e\)'s series class: in the dual a contraction of the nonloop \(e\) turns precisely its other parallel mates to loops. Removing those cone vertices leaves a coloopless rank-\((r-s+1)\) matroid. Its highest h coefficient is positive (the absolute Möbius invariant of its loopless dual), and its h-vector has no internal zeros by shellability. Therefore
\[
          d_j>0 \text{ exactly for }0\le j\le r-s+1.
\]
At the assumed equality §2 gives \(h_{i-1}=h_i=h_{i+1}=P\) and \(q_{i-1}=q_i=q>0\). Ordinary LC in \(Q\), or \(q_{-1}=0\) when \(i=1\), yields \(q_{i-2}\le q\). Thus
\[
                d_i=d_{i+1}=P-q,\qquad d_{i-1}=P-q_{i-2}\ge P-q.
\]
If \(s=r-i+1\), the displayed support gives \(d_i>0\) and \(d_{i+1}=0\), impossible. If \(s\le r-i+1\), then \(d_i=d_{i+1}>0\), so LC in \(D\) forces \(d_{i-1}\le d_i\). Hence \(q_{i-2}=q_{i-1}=q_i>0\). For \(i=1\) this is impossible; otherwise it is triple equality at index \(i-1\) in \(Q\), after removing any loops. \(Q\) remains coloopless and its series classes are subsets of the old classes: in the dual this is deletion of \(e\), then contraction of any resulting coloops (which does not change any surviving circuits).

The threshold \(r-i+1\) is unchanged when passing to \(Q\) and lowering \(i\) by one. In particular a hypothetical equality propagates down along any contraction sequence on independent elements initially in series classes of size at most \(r-i+1\); independence ensures the selected elements remain nonloops. It cannot propagate through \(i\) such elements. Thus the union of those short classes must have rank \(<i\), implying in particular that a longer class exists. (In fact this last rank condition is equivalent to existence of a long class here: omitting a series class of size \(s\ge r-i+2\) loses at least \(s-1\) rank, by the dual rank formula.) This proves both obstructions.

The series length required in (1) is sharp for infinitely many \((r,i)\): in the theta example above set \(i=b+1\) and \(c\ge b+2\). There is triple equality and the maximum series-class size is exactly \(c=r-i+2\). Nothing about simplicity or cosimplicity of these theta examples is used in the proof.

## 6. Complete equality classification by a series class and its shortest circuit

**Full structural criterion.** Suppose \(M\) is loopless and coloopless, of rank \(r\), and \(1\le i<r\). For a series class \(P\), write \(s(P)=|P|\) and let \(g(P)\) be the length of the shortest circuit containing \(P\). This circuit exists: every element lies on a circuit, and circuit–cocircuit orthogonality with each series pair makes every circuit meeting \(P\) contain all of it. Then
\[
 \boxed{\quad h_i^2=h_{i-1}h_{i+1}
  \quad\Longleftrightarrow\quad
  \exists P:\ s(P)\ge r-i+2\ \text{and}\ g(P)\ge i+2.\quad}             \tag{9}
\]
As usual delete loop/coloop factors before applying this to a positive internal index in an arbitrary matroid.

### Short-class recursion and its terminal value

Write \(j=r-i\ge1\), \(N=M^*\), and for this proof call a parallel class in \(N\) short if its size is at most \(j\), long if its size is at least \(j+2\). The intermediate size \(j+1\) is excluded at equality by §5. For any short parallel class \(S\) of size \(s\) and \(e\in S\), the equality test for \((M,i)\) is equivalent to equality in **both** smaller tests
\[
 (M/e\text{ with loops removed},\, i-1),\qquad
 (M\setminus e\text{ with its }s-1\text{ coloops removed},\, i).          \tag{10}
\]
Regard the first endpoint as false when \(i-1=0\) (the putative triple then begins with zero in degree \(-1\)). The forward direction is exactly the two triple equalities in §5: that section proves \(q_{i-2}=q_{i-1}=q_i\) and \(d_{i-1}=d_i=d_{i+1}\) when \(d_i>0\). Since \(s\le j\), the deletion's positive support ends at \(r-s+1\ge i+1\); the contraction's relevant indices are in range if \(i-1\ge1\). The reverse direction follows by summing the triples in \(h_M=h_D+t h_Q\) and using (1), with loop/coloop removal changing none of the relevant coefficients. The new distance-from-top thresholds are \(j\) in the first test and \(j-s+1\ge1\) in the second.

If all parallel classes of \(N\) are long, let \(Q=\operatorname{si}(N)\) and \(q=\operatorname{rk}N\). For a support \(A\subseteq E(Q)\), an \(N\)-subset with that support spans \(N\) exactly when \(A\) spans \(Q\). Summing the powers \((y-1)^{|B|}\) over the nonempty choices in each included class gives the exact identity
\[
 T_N(1,y)=(y-1)^{-q}
        \sum_{\substack{A\subseteq E(Q)\\r_Q(A)=q}}
                     \prod_{a\in A}(y^{s_a}-1).
\]
Since \(s_a\ge j+2\), the bracketed factors are all \(-1\) modulo \(y^{j+2}\), and
\[
 T_N(1,y)\equiv T_Q(1,0)(1-y)^{-q}\pmod{y^{j+2}}.                       \tag{11}
\]
Here \(T_Q(1,0)>0\) since \(Q\) is loopless. The three target degrees \(j-1,j,j+1\) (the reverse independence h-vector) are all covered by (11). The coefficients of \((1-y)^{-q}\) are strictly increasing for \(q\ge2\), and all one for \(q=1\). Thus the equality test terminates positively exactly if \(q=1\), equivalently if \(M\) is a circuit.

At equality there is a **unique** long class in \(N\). Existence is §5. For uniqueness repeatedly take only the first branch of (10) as long as a short class is present; in the dual this deletes one short-class element and discards any new coloops (equivalently deletes them, since deletion and contraction agree on a coloop). The distance \(j\) is unchanged. Deletion never merges parallel classes, and a long class remains intact because none of its members can become a coloop while its mates remain. Sizes of surviving short classes do not increase, so the positive terminal test has only long classes and by (11) has rank one. Any two originally long distinct classes would have survived intact and distinct. This proves uniqueness.

### Flat-nullity condition

We claim equality holds exactly when \(N\) has a long parallel class \(P\) with
\[
 |F|-r_N(F)\le j-1
         \quad\text{for every flat \(F\) of \(N\) disjoint from \(P\)}.   \tag{12}
\]
A flat contains either all or none of any parallel class.

For necessity take the unique long \(P\). Suppose a flat \(F\) avoiding it has nullity at least \(j\). It is nonempty because \(j\ge1\) and \(N\) is loopless. It contains some full parallel class \(S\); this class is short by uniqueness, the exclusion of size \(j+1\), and disjointness from \(P\). Take the second branch of (10) with \(e\in S\). In the dual this is \(N/S\): contracting \(e\) makes precisely the remaining copies in \(S\) loops, and removing them equals contracting those loops. The root class \(P\) survives and may enlarge, remaining long at the new \(j'=j-s+1\). The image \(F\setminus S\) is a flat disjoint from the new root class: flats in a contraction are exactly the flats containing the contracted set, with that set removed. Its nullity drops by \(s-1\), so is still at least \(j'\), while its rank drops by one. At every such branch equality persists. Repeat until rank one, where that flat itself is a class of size at least \(j'+1\), impossible since every non-root class is short. This proves (12).

For sufficiency, any class \(S\ne P\) is a rank-one flat disjoint from \(P\); (12) gives \(|S|\le j\). If none exists then \(N\) has rank one and (11) gives equality. Otherwise take a short \(S\) and both branches in (10), and induct on ground-set size. In the first branch, in dual notation \(N'\) is a restriction of \(N\) (delete \(e\), then contracts/deletes any new coloops). \(P\) persists and \(j\) stays fixed. The closure in \(N\) of an \(N'\)-flat avoiding \(P\) also avoids \(P\), since closure in a restriction is original closure intersected with the retained ground set. Nullity does not decrease on extending a set to its closure, so (12) is inherited. In the second branch, in \(N/S\), any flat outside the surviving/enlarged root pulls back to a flat outside the original root. Its nullity and the bound in (12) both drop by \(s-1\), so (12) persists with \(j'=j-s+1\). The root length in both branches ensures \(r(M_{\rm new})\ge |P_{\rm new}|-1\ge j_{\rm new}+1\), since \(r(M_{\rm new})\) is the nullity of its whole dual and nullity bounds that of the rank-one root. Thus the original index or its lowered version always lies in the positive internal range along these hypotheses, never at the false \(i=0\) boundary. The two inductive equalities prove the parent equality by (10).

Finally the complement \(E\setminus F\) of a dual flat is a cyclic set of \(M\), and
\[
                  |F|-r_{M^*}(F)=r_M(E)-r_M(E\setminus F).
\]
Among cyclic sets containing \(P\), the minimum rank is \(g(P)-1\): every such set contains a circuit through a chosen element of \(P\), hence through all of \(P\), and a shortest such circuit is itself cyclic. Thus (12) is exactly \(g(P)-1\ge r-j+1=i+1\). This proves (9).

## 7. Plateau shape and graph reliability

For any class \(P\) (whose size and shortest circuit are at most \(r+1\)), the equality indices it supplies are exactly
\[
                  [\,r-s(P)+2,\ g(P)-2\,]\cap\mathbb Z .
\]
This interval is nonempty iff \(s(P)+g(P)\ge r+4\). At most one class has a nonempty interval: if two did, order their selected equality indices, and observe that an already long class remains long as the index increases, contradicting uniqueness at the later index. In the nonempty case the plateau runs from degree \(r-s(P)+1\) through \(g(P)-1\), of length \(s(P)+g(P)-r-1\); either adjacent coefficient outside it would otherwise extend the equality interval. If there is no qualifying class, all positive internal comparisons are strict (a plateau of two coefficients can still occur). The theta example has the interval \([b+1,c-1]\) exactly.

For a connected multigraph discard loops and contract bridges to obtain \(\bar G\), and let \(r\) be its cycle rank. With failure probability \(t\), the reliability h-polynomial of this graph is \(t^r T_{\bar G}(1,1/t)\), the independence h-polynomial of its cographic matroid. Indeed the usual Bernoulli spanning probability is \((1-t)^{|V(\bar G)|-1}t^r T_{\bar G}(1,1/t)\). Contracted original bridges only supply their separate survival factors. In the cographic matroid the series classes are precisely parallel bundles of graph edges (singletons included), and a smallest circuit through such a bundle is a smallest graph bond separating its endpoints. This size is the unit-capacity endpoint minimum cut \(\lambda_{\bar G}(u,v)\): a minimum s–t cut admits connected sides, because an extra component not meeting its designated endpoint could be moved to the opposite side and lower its capacity. Thus an internal comparison at degree \(j\) of the reliability specialization \(T_{\bar G}(1,y)\) is an equality if and only if a bundle of size \(s\) between \(u,v\) satisfies \(s\ge j+2\) and \(\lambda_{\bar G}(u,v)\ge r-j+2\). In particular the reliability h-vector is strictly log-concave at every positive internal index for simple graphs, more generally for graphs with all parallel bundles of size at most two. Contracting bridges in a simple graph creates neither loops nor parallel edges among the other edges: any such new multiplicity would have put a contracted bridge on a cycle. These translate the matroid theorem and are not separate placements.

Priority for §§5–7 remains provisional. Chari, *Two decompositions in topological combinatorics with applications to matroid complexes*, Trans. AMS 349 (1997), 3925–3943, already records that deleting a member of a series class makes the other members precisely the new coloops and applies series-class recurrences; this is a standard input, not a new identity. A targeted search for strict h-log-concavity in cosimple matroids, exact series-class equality, or strict reliability h-sequences of simple graphs turned up ordinary weak ADH/BST/Huh log-concavity and strictness results for the f-vector (or other polynomials), not the criterion (9).
