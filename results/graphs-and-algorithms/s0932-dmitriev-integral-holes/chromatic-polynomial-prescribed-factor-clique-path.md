# Prescribing a translated chromatic factor with just a path outside a clique

**Priority and scope.** The 2008 Isaac Newton Institute \(\alpha+n\) conjecture, recorded in [Cameron–Morgan, EJC 24 (2017), #P1.21](https://doi.org/10.37236/6578), asks whether every algebraic integer has a positive integer translate that is a chromatic root. The quadratic case and [Bohn’s cubic case, §3](https://dmtcs.episciences.org/3061/pdf#page=5) are old. **Qin–Zhang, [*A complete characterization of chromatic roots*, arXiv:2612.25865 (16 December 2026)](https://arxiv.org/abs/2612.25865), Theorem 6 and Corollary 9, already prove the full original conjecture**, as a consequence of their stronger characterization without translating. We do not claim that closure. What is shown here is the exact *whole-polynomial* realization after translation with exactly \(d\) vertices outside a designated clique, inducing \(P_d\); the proof neither characterizes unshifted roots nor uses the two-terminal replacement graphs of [their Lemma 10 and §§3–5](https://arxiv.org/html/2612.25865v1). Their construction attaches series/parallel network and diamond interiors and only asks that a factor vanish at the target. The exact clique-plus-path shape and sole residual polynomial below are distinct restrictions. A targeted search found no exact prior for that prescribed-factor statement.

**Theorem.** If \(f(z)\in\mathbb Z[z]\) is monic of degree \(d\ge1\), there are positive integers \(M,N\) and a simple graph \(G\) with a distinguished \(N\)-clique, whose remaining \(d\) vertices induce the path \(P_d\), such that
\[
                              P_G(x)=(x)_N f(x-M).
\tag{1}
\]
In particular no other factor remains after the indicated falling factorial, and no extra vertex beyond the path is needed outside that clique. If \(f\) is irreducible of degree \(d>1\), this number is optimal for a graph with a designated clique: its falling factorial and \(f(x-M)\) are relatively prime, so the former and the latter together require at least \(N+d\) vertices.

## 1. Conditional coloring on a path and the positive mask baseline

The case \(d=1\) is direct: a single vertex adjacent to \(M-[z^0]f\) vertices of a large enough clique realizes \(f(x-M)\), taking \(M\) positive and large enough. Assume \(d\ge2\). Index the path by \(0,\ldots,D\), \(D=d-1\). Fix colors on the \(N\)-clique; path vertex \(i\) forbids the set \(F_i\) of colors on its clique neighbors. For \(J\subseteq[0,D]\) put \(u(J)=|\bigcup_{i\in J}F_i|\), with \(u(\varnothing)=0\). Inclusion-exclusion on the \(d-1\) path edges to be properly colored gives the conditional polynomial
\[
 Q(z)=\sum_{\pi\ {\rm interval\ partition}}\prod_{J\in\pi}
                  (-1)^{|J|-1}(z-T_J),\qquad z=x-M,\quad T_J=u(J)-M .
\tag{2}
\]
Indeed contracting each chosen monochromatic edge produces consecutive interval blocks \(J\), and each block independently has \(x-u(J)\) colors available. A partition into intervals comes from exactly one set of path edges, yielding the displayed sign. The argument for large integer \(x\) proves the polynomial identity for all \(x\). Multiplying by \((x)_N\) supplies the full polynomial. For an interval \(I\) let \(Q_I\) mean (2) restricted to that interval, with \(Q_\varnothing=1\).

The baseline is a family of rational weights on the nonempty masks \(R\subseteq[0,D]\), interpreted as colors forbidden exactly by vertices in \(R\). Give every such mask weight \(2^{2-d}\). For each \(i=1,\ldots,d-1\), put \(b_i=i(d-i)\) and add weight \(b_i-1\) on each of the two complementary masks given by the cut between \(i-1\) and \(i\). All weights are strictly positive since \(b_i\ge1\). The uniform base has singleton union size \(2\) and adjacent-pair union size \(3\); the two complementary masks of each cut contribute their added weight once to a singleton and twice to a pair crossing that cut. Thus each singleton has the same union size
\[
                          M_0=2+\sum_{i=1}^{d-1}(b_i-1),
\]
and the adjacent pair \(\{i-1,i\}\) has union size \(M_0+b_i\). Denote all baseline union sizes by \(u^0(J)\). Let \(t\) tend to infinity through positive multiples of \(2^d\), so that all baseline counts multiplied by \(t^2\) are integers. Set \(M=M_0t^2\). For \(|J|\ge2\), begin with \(T_J=t^2(u^0(J)-M_0)\) on every interval; the adjacent-pair values are exactly \(b_it^2\).

For the singleton values use
\[
 T_{\{i\}}=-t(D-2i)-v_i,\qquad
 \sum_{i=0}^{D}v_i=[z^{d-1}]f(z)+(d-1),
\tag{3}
\]
with fixed integers \(v_i\). This makes the monic and next coefficients of \(Q\) already match \(f\). In fact the singleton product contributes \(\sum_i(t(D-2i)+v_i)\) to the next coefficient, and each of the \(d-1\) one-edge contractions contributes \(-1\). We will change each nonsingleton interval value by only \(O_{f,d}(t)\) from its integral baseline. Section 4 realizes all resulting integers as actual unions.

## 2. A full-rank interval Jacobian

Write \(\widetilde Q_I(w)=t^{-|I|}Q_I(tw)\) and \(\widetilde Q=\widetilde Q_{[0,D]}\). For all masks at baseline plus perturbations \(O_{f,d}(t)\) of their interval values, the normalized singleton factors tend to \(w+D-2i\). A signed length-two factor tends to \(b_i\), and every factor for a longer interval tends to zero. At the level of coefficients each convergence has error \(O_{f,d}(t^{-1})\), by direct expansion of \(t^{-|J|}(tw-T_J)\). Therefore the limit of \(\widetilde Q_I\) is the path matching recurrence with diagonal \(w+D-2i\) and positive matching weight \(b_i\).

Define \(K\) as the matrix of the operator \((X+Y)(\partial_X-\partial_Y)\) on degree-\(D\) homogeneous polynomials, in the basis \(X^{D-i}Y^i\), indexed by \(i=0,\ldots,D\). Its diagonal is \(D-2i\), and \(K_{i+1,i}=D-i,\ K_{i,i+1}=-(i+1)\). Thus the product of the opposing off-diagonal entries at \(\{i-1,i\}\) is \(-b_i\) under the indexing \(i=1,\ldots,D\), and the above recurrence is the principal interval determinant
\[
                            P_I(w)=\det((wI+K)_{I,I}).
\]
The operator’s multiplication and differentiation commute, since \((\partial_X-\partial_Y)(X+Y)=0\). Hence \(K^{D+1}=0\) and \(P_{[0,D]}(w)=w^d\). In particular the uncorrected normalized polynomial and \(t^{-d}f(tw)\) differ by \(O_{f,d}(t^{-1})\).

For each length \(\ell=2,\ldots,d\), the polynomials
\[
 B_i^{(\ell)}(w)=P_{[0,i-1]}(w)P_{[i+\ell,D]}(w),
                   \qquad 0\le i\le d-\ell ,
\tag{4}
\]
form a basis of polynomials of degree at most \(d-\ell\). Here a determinant on an empty interval is \(1\). To prove this, put \(j=\ell-1\). The entry of the inverse of \(wI+K\) in row \(i+j\), column \(i\), equals
\[
 (-1)^j (D-i)_{\underline j}\,B_i^{(\ell)}(w)/w^d .
\tag{5}
\]
The cofactor deletes row \(i\) and column \(i+j\). The minor has block upper triangular shape: the left and right blocks are the indicated principal blocks and the middle block has rows \(i+1,\ldots,i+j\), columns \(i,\ldots,i+j-1\), and triangular diagonal \(D-i,D-i-1,\ldots,D-i-j+1\). The cofactor sign is \((-1)^j\), proving (5).

The nilpotent inverse is \(\sum_{k=0}^{D}(-1)^kK^k/w^{k+1}\), with entries on this lower diagonal zero for \(k<j\). Writing \(x_{\underline a}=x(x-1)\cdots(x-a+1)\) and \(x_{\underline 0}=1\), the power formula \(K^k=(X+Y)^k(\partial_X-\partial_Y)^k\) yields
\[
 \frac{(K^k)_{i+j,i}}{(D-i)_{\underline j}}
 =p_{k,j}(i):=\sum_{h=0}^{k-j}
 (-1)^h\binom{k}{h}\binom{k}{j+h}
       (D-i-j)_{\underline{k-h-j}}\, i_{\underline h},
                         \qquad j\le k\le D .
\tag{6}
\]
Here \(h\) counts the \(Y\)-derivatives and \(j+h\) the \(Y\)-multiplications. Every summand has degree \(k-j\) as a polynomial in \(i\), with leading sign \((-1)^{k-j}\) and positive magnitude. Hence \(p_{k,j}\) has exact degree \(k-j\). Formula (5) now identifies the coefficient row \(w^{D-k}\) of (4) with evaluations of \((-1)^{k-j}p_{k,j}\) at the distinct integers \(0,\ldots,D-j\). Evaluation of a degree-graded polynomial basis on those points is an invertible Vandermonde change of basis. This proves (4).

## 3. Correcting one interval length at a time

We use the maximum absolute coefficient norm, and order coordinates of all polynomial spaces by decreasing powers. Set \(\widetilde f(w)=t^{-d}f(tw)\). Before stage \(\ell\) (\(2\le\ell\le d\)), all the interval values are integer, within \(O_{f,d}(t)\) of the baseline, and
\[
 E=\widetilde f-\widetilde Q
        \text{ has degree at most } d-\ell,\qquad
                  \|E\|=O_{f,d}(t^{-(\ell-1)}).
\tag{7}
\]
Equations (3) and the nilpotent limit prove the initial case. At this stage change the length-\(\ell\) values \(T_{[i,i+\ell-1]}\) by \(t\delta_i\), initially allowing real \(\delta_i\). Denote the polynomial after this change by \(\widetilde Q(\delta)\). The exact derivative of (2) in a block variable is especially useful:
\[
 \frac{\partial Q}{\partial T_{[i,i+\ell-1]}}
             =(-1)^\ell Q_{[0,i-1]}\, Q_{[i+\ell,D]} .
\tag{8}
\]
It follows by grouping the terms whose interval partition uses that block. The two remaining intervals partition the vertices outside the block, and their polynomials are monic, so the derivative has degree \(d-\ell\) and leading coefficient \((-1)^\ell\). In particular none of the previously fixed higher coefficients will change.

Define \(H_t(\delta)=t^{\ell-1}(\widetilde Q(\delta)-\widetilde Q(0))\), taking values in the polynomial space of degree at most \(d-\ell\). For every fixed radius \(R\), (8) and the normalized interval limits show that on \(\|\delta\|\le R\),
\[
 DH_t(\delta)\longrightarrow L_\ell,\qquad
       L_\ell(\delta)=(-1)^\ell\sum_i\delta_i B_i^{(\ell)}
\tag{9}
\]
uniformly in operator norm. Indeed the derivative of \(H_t\) in \(\delta_i\) is exactly \((-1)^\ell\widetilde Q_{\rm left}\widetilde Q_{\rm right}\); all modified \(T_J\) on the ball remain within \(O_{f,d,R}(t)\) of the baseline. By (4), \(L_\ell\) is invertible. This gives a quantitative real solve even though the bounded target \(y_t=t^{\ell-1}E\) need not converge. Fix a radius \(R>2\sup_t\|L_\ell^{-1}y_t\|+1\) over the large \(t\) in question. Since \(H_t(0)=0\), the map
\[
      \delta\longmapsto L_\ell^{-1}y_t+
                              \delta-L_\ell^{-1}H_t(\delta)
\]
has Lipschitz constant at most \(1/2\) on the closed \(R\)-ball for large \(t\), by (9), and maps that ball to itself. Its fixed point solves \(H_t(\delta)=y_t\). Thus real physical changes bounded by \(Rt\) make \(\widetilde Q=\widetilde f\) exactly.

Now round all but one of the changed length-\(\ell\) entries to nearest integers. By (8), the coefficient \([z^{d-\ell}]Q\) is affine in these entries with the same unit coefficient \((-1)^\ell\) on each. Its constant term in those entries is integer, because the as-yet-unchanged entries and the already rounded other lengths are integers. Consequently there is a unique integer choice of the last entry giving the exact target coefficient, and its displacement from its real solution is \(O_d(1)\). This rounding displaces every length-\(\ell\) value by \(O_d(1)\). Formula (8) in scaled form bounds the new normalized residual by \(O_{f,d}(t^{-\ell})\); it has degree at most \(d-\ell-1\) because the top remaining coefficient was preserved. This proves (7) for the next stage. All stages are finite, so their sufficiently-large-\(t\) bounds can be imposed simultaneously. At \(\ell=d\) the final exact coefficient is the constant; we have \(Q=f\) with all interval data integral and all perturbations \(O_{f,d}(t)\).

## 4. Realizing the exact lists

Assign \(u(J)=M+T_J\) for intervals, use \(u(J)=t^2u^0(J)\) for all other nonempty subsets, and put \(u(\varnothing)=0\). Set \(N=u([0,D])\), which is positive for large \(t\). The desired counts \(m_R\) of each mask are the unique integers given by Boolean Möbius inversion of
\[
            \sum_{R\subseteq S}m_R=N-u([0,D]\setminus S)
                               \qquad(S\subseteq[0,D]).
\tag{10}
\]
The empty mask has count zero. Every nonempty mask count differs by \(O_{f,d}(t)\) from \(t^2\) times its strictly positive baseline weight, since (10) is a fixed integral linear change of coordinates and all union data have that perturbation bound. Hence all mask counts are positive for sufficiently large \(t\). Take an \(N\)-clique having that many vertices of each mask, and join such a clique vertex to path vertex \(i\) precisely when \(i\) belongs to its mask. It realizes every \(u(J)\); (2) and \(Q=f\) prove (1). The proof also gives a terminating finite-search constructor without real arithmetic: for increasing permitted \(t\), search integer interval perturbations of size at most \(t^{3/2}\), and test (2) and (10); the proved \(O_{f,d}(t)\) solution is eventually inside every such search window. \(\square\)
