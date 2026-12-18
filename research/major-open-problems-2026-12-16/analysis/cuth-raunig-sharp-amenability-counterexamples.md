# The proposed sharp constant for canonical free p-space embeddings is false

Let \(D_{p,q}\) be the supremal norm of the inverse of the canonical inclusion \(\mathcal F_p(N)\to\mathcal F_p(M)\) on its image, over finite pointed \(q\)-metric spaces \(0\in N\subset M\). For \(0<p\le q\le1,\ p<1\), we prove
\[
 \begin{split}
 D_{p,p}&>2^{1/p} &&\text{for every }0<p<1;\\
 D_{p,q}&>2^{1/q} &&\text{whenever }p>q/(1+q).
 \end{split}
\]
In particular, \(D_{p,1}>2\) for every \(1/2<p<1\), so the proposed bound fails even on ordinary metric spaces. The witnesses are finite weighted trees with terminal subsets consisting of the root and all leaves. We also obtain
\[
 \liminf_{p\uparrow1}\ \inf_{p\le q\le1}D_{p,q}\ \ge\ \frac83 .
\]
The optimal replacement constant is not asserted.

**Source and prior.** The proposed bound is Cúth–Raunig, [*Canonical embedding of Lipschitz-free \(p\)-spaces*, 2023 preprint, §4 Question 1, p. 20](https://arxiv.org/pdf/2311.02920#page=20), published in [Banach J. Math. Anal. 18 (2024), article 33](https://doi.org/10.1007/s43037-024-00339-9). The question asks whether their \(\sup_n aa_p^q(n)\) is at most \(2^{1/q}\), and explicitly singles out \(q=p\) and \(q=1\). Finite witnesses bound that supremum from below by Definition 3.1. Proposition 3.18 already obtains \(2^{1/q}\) as a supremum when allowing only one omitted point; the present witnesses use more omitted vertices and exceed it. The separate qualitative question of whether all such inclusions are isomorphic embeddings, Albiac–Ansorena–Cúth–Doucha Question 6.2, was completely answered by [Albiac–Ansorena (March 2026), Theorem 3.5](https://arxiv.org/html/2603.28193v1#S3), with general inverse bound \(A^{1/p}\) for \(A\approx13982.564\) by their Remark 3.6. We take this as prior and make no new qualitative claim. Targeted checks of the authors’ indexed follow-ups and the exact \(2^{1/q}\) question did not locate this refutation.

## 1. Equal-cost levels in the ambient tree

Fix integers \(B\ge2\), \(L\ge1\), and set
\[
  a=p/q,\quad r=B^{-(1-p)/a},\quad m=B^L,\quad
  E_m=\frac{m^p-1}{m},\quad
  t=\frac{E_m}{m^{1-p}-1},\quad
  g_m=\frac{E_m}{1+t},\quad
  c=\frac{1-r^a}{(1-r)^a}.
\]
The main estimate, proved below, is
\[
                   D_{p,q}^{\,p}\ \ge\ 2^a c(1+g_m).
                   \tag{1}
\]

A \(q\)-metric \(d\) means that \(d^q\) is an ordinary metric. For real finitely supported zero-sum masses \(b\) on a pointed space \(X\), the Arens–Eells formula is
\[
 \|b\|_{\mathcal F_p(X)}^p
  =\inf\left\{\sum_{(x,y)} |\gamma_{xy}|^p d(x,y)^p:
         b=\sum_{(x,y)}\gamma_{xy}(\mathbf1_x-\mathbf1_y)\right\},
 \tag{2}
\]
where each candidate is a finite sum, and \(\delta(x)=\mathbf1_x-\mathbf1_0\). See [Albiac–Ansorena–Cúth–Doucha, Theorem 4.10](https://arxiv.org/pdf/1811.01265#page=14).

Take the full \(B\)-ary tree of depth \(h>L\) with root \(0\). Let \(\rho\) be its path metric with edge lengths \(r^k\) between levels \(k-1\) and \(k\). Set \(d=\rho^{1/q}\), \(M_h\) the vertex set, and \(N_h=\{0\}\cup\{\text{leaves}\}\). Put mass \(B^{-h}\) on each leaf and \(-1\) at the root. In \(M_h\) the original tree routes mass \(B^{-k}\) toward the root along each of its \(B^k\) edges at level \(k\). By the choice of \(r\),
\[
 \|b_h\|_{\mathcal F_p(M_h)}^p
 \ \le \sum_{k=1}^h B^k B^{-kp}r^{ka}
 \ =\ h.
 \tag{3}
\]
For \(q=p\) this is even equality: expand any pair in (2) along its unique ambient path, with identical cost because \(d^p=\rho\). Merge the flows on each edge by subadditivity of \(x^p\); the resulting flows are forced by the two sides’ masses.

On \(N_h\), regard any candidate in (2) as directed edges, each with a positive mass \(s_e\) flowing from its tail (the positive sign) to its head (the negative sign), reversing edges with a negative coefficient. Repeated edges may be kept. No minimizer, cycle elimination, or tree structure for these terminal edges is needed.

## 2. A weighted inequality between two partitions of the leaves

For \(1\le k\le h\), the level-\(k\) cells are the \(B^k\) sets of leaves having the same prefix of length \(k\). For a cell \(C\), let \(\operatorname{Out}(C)\) be the sum of \(s_e^p\) over directed terminal edges whose tail lies in \(C\) and head outside \(C\). Incoming edges are not counted. Outgoing mass minus incoming mass equals the prescribed total mass of \(C\), so \(\operatorname{Out}(C)\ge |b_h(C)|^p\).

For \(k+L\le h\), fix a parent cell \(C\) and its \(m=B^L\) level-\((k+L)\) descendant cells \(C_i\), each of mass \(u=B^{-(k+L)}\). Let \(u x_i\) be the sum of outgoing masses from \(C_i\) to outside \(C\). Then \(\sum_i x_i\ge m\) by conservation on \(C\). From \(C_i\) to the other descendant cells the outgoing mass is at least \(u(1-x_i)_+\), because the total net outward mass from \(C_i\) is \(u\) and all incoming masses are nonnegative. By subadditivity,
\[
 \operatorname{Out}(C)\ge u^p\sum_i x_i^p,\qquad
 \sum_i\operatorname{Out}(C_i)
 \ge \operatorname{Out}(C)+u^p\sum_i (1-x_i)_+^p .
 \tag{4}
\]
Every inter-child edge contributes once, through its tail. Consequently
\[
 t\,\frac{\operatorname{Out}(C)}{(mu)^p}
  +\frac{\sum_i\operatorname{Out}(C_i)}{m u^p}
 \ \ge\
 (t m^{-p}+m^{-1})\sum_i x_i^p + m^{-1}\sum_i(1-x_i)_+^p
 \ \ge\ 1+t+E_m.
 \tag{5}
\]

To verify the last inequality, reduce \(\sum_i x_i\) to \(m\) by decreasing only coordinates greater than 1, never below 1. This is possible because capping every coordinate at 1 gives sum at most \(m\), and the objective increases on each coordinate’s interval \([1,\infty)\). On each subpolytope of the simplex \(\sum_i x_i=m\) given by choosing \(0\le x_i\le 1\) or \(1\le x_i\le m\), the objective is concave and attains its minimum at a vertex. All but at most one coordinate of a vertex are fixed endpoints; an entry \(m\) forces all others zero. Otherwise the fixed entries are 0 or 1, and the remaining coordinate is an integer at least 1. Thus the candidates are \(j\) entries 1, one entry \(m-j\), and the remainder 0, for \(0\le j\le m-1\). Their objective values are
\[
 (t m^{-p}+m^{-1})\big(j+(m-j)^p\big) + m^{-1}(m-j-1),
\]
a concave function of \(j\). At \(j=0\) it is \(1+t+E_m\); at \(j=m-1\) it is \(1+t m^{1-p}=1+t+E_m\) by the definition of \(t\). This proves (5).

Put \(Q_k=\sum_{C\text{ at level }k}\operatorname{Out}(C)\) and \(Z_k=r^{ka}Q_k\). The single-cell conservation bound gives \(Z_k\ge1\). Averaging (5) over the \(B^k\) parent cells gives
\[
                  t Z_k+Z_{k+L}\ \ge\ 1+t+E_m
                    \qquad(1\le k\le h-L).
                  \tag{6}
\]

## 3. Terminal distance expansion and its cost

Set \(A_k=\sum_{j=k}^h r^j\), \(A_{h+1}=0\), and \(\Delta_k=A_k^a-A_{k+1}^a\). Two leaves whose first differing symbol is at level \(k_0\) are at \(\rho\)-distance \(2A_{k_0}\); each leaf is at \(\rho\)-distance \(A_1\) from the root. Let \(R\) be the sum of \(s_e^p\) over terminal edges directed into the root, and \(R_{\rm out}\) the analogous sum for edges directed out of it. The \(p\)-power cost of any candidate is exactly
\[
 \sum_{k=1}^h \Delta_k\big[2^a(Q_k-R)+R+R_{\rm out}\big].
 \tag{7}
\]
Indeed each leaf–leaf edge contributes to \(Q_k\) for \(k\ge k_0\), exactly once through its tail. Edges into the root contribute to \(Q_k\) at all levels, but their distance has no factor 2. Edges out of the root never contribute to \(Q_k\); their cost is the \(R_{\rm out}\) term.

The uniform bound
\[
                         \Delta_k\ge c\,r^{ka}
                         \tag{8}
\]
follows by writing \(\Delta_k/r^{ka}=(1-r)^{-a}[(1-v)^a-(r-v)^a]\), where \(v=r^{h-k+1}\in(0,r]\). The expression in brackets is nondecreasing in \(v\) for \(0<a\le1\), by differentiation in \(0<v<r\) and continuity at \(r\); its value at zero proves (8). Also \(\sum_{k\ge K}\Delta_k=A_K^a\le (r^K/(1-r))^a\).

Since (7) is at least \(R A_1^a\ge Rr^a\), we may restrict to \(R\le C h\) with a sufficiently large fixed \(C=C(p,q,B,L)\) when proving the asymptotic lower bound (1): \(R>C h\) already costs enough. Choose \(K_h=O_{p,q,B}(\log h)\), \(K_h\ge1\), with \(r^{aK_h}\le h^{-2}\). Over \(k\ge K_h\), the absolute sum of the negative terms \(-(2^a-1)R\Delta_k\) is \(O_{p,q,B,L}(h^{-1})\). Every actual summand in (7) is nonnegative, as \(Q_k\ge R\). Discard the early levels and all \(R_{\rm out}\) terms, and apply (8): (7) is at least
\[
             2^a c\sum_{k=K_h}^h Z_k-o(1).
\]
Upon summing (6) for \(K_h\le k\le h-L\), no \(Z_k\) has total coefficient above \(1+t\); use \(Z_k\ge0\). The cost is therefore at least
\[
            2^a c (1+g_m) h - O_{p,q,B,L}(\log h).
\]
This holds for every candidate in (2), allowing arbitrary reversals after orienting as above. Taking the infimum, using (3), and letting \(h\to\infty\) proves (1).

## 4. The two negative answers and the limiting bound

When \(q=p\), one has \(a=1,\ c=1\) and \(g_m>0\), proving strict violation for every \(0<p<1\).

For \(p>q/(1+q)\), use \(L=1\) and let \(B=m\) be large. Put \(e=m^{-(1-p)}\), so \(r=e^{1/a}\), \(E_m=e-m^{-1}\), and \(t=E_m e/(1-e)=O(e^2)\). It follows that
\[
 \begin{aligned}
 g_m &= e-m^{-1}+O(e^3),\\
 c(1+g_m)
 &=\frac{(1-e)(1+g_m)}{(1-e^{1/a})^a}
  =1+a e^{1/a}+O(e^2+m^{-1}+e^{2/a}).
 \end{aligned}
\]
Here \(a>1/(1+q)\ge 1/2\), and \(a>1-p\) by the same hypothesis. Thus \(1/a<2\) and \(1/a<1/(1-p)\); all three error terms are \(o(e^{1/a})\). For large enough finite \(B\), (1) exceeds \(2^a\), the \(p\)-th power of \(2^{1/q}\). This covers all \(p>1/2\) when \(q=1\).

Finally take \(B=2\) and as \(p\uparrow1\) choose \(L\) the nearest positive integer to \(1/(1-p)\). Then \(m^{1-p}\to2\), \(m^{-1}\to0\), \(E_m\to1/2\) and \(g_m\to1/3\). Uniformly for \(p\le q\le1\), \(a\to1\) and \(c\to1\). To see the latter put \(\delta=1-p,\ x=\delta\log2\), so \(r=e^{-x/a}\) and
\[
 \frac{1-e^{-x}}{(1-e^{-x/a})^a}
 \ge (1-x/2)a^a x^{1-a}.
\]
The lower bound tends to 1 uniformly because \(0\le1-a\le\delta\) and \(\delta|\log x|\to0\); the upper bound \(c\le1\) follows from \(1-r^a\le(1-r)^a\). Taking \(p\)-th roots in (1) gives the stated limit inferior \(8/3\).
