# Including the half-density endpoint

This note depends on [DENSE](DENSE.md), [CUTOFF](CUTOFF.md), [HALF](HALF.md) and the arithmetic replay there. It gives an endpoint extension of the same result.

**Theorem.** There is an absolute $n_0$ such that for every $n\ge n_0$ and every integer
$$
                    \lceil n^2/4\rceil\le m\le\binom n2,
$$
**every** simple graph with $n$ vertices and $m$ edges maximizing the number of spanning trees has all degrees differing by at most one.

The lower boundary is $d=2m/n\ge n/2$. Equality requires $n$ even; for odd $n$ the first allowed integer is $(n^2+3)/4$. This does not settle the half of the density range below the threshold, or even claim every sequence tending to half density from below.

We also obtain a structural assertion: along any sequence of tree-optimal graphs with $s=d-n/2\ge0$ and $s=o(\sqrt n)$, **every** maximum cut is complete between its two sides for all sufficiently large $n$. Thus each such optimizer is a join. This assertion does not identify the internal graphs or assert that every optimizer in the full theorem is a join.

## 1. The half-density limit and the two scales

By HALF it suffices, along any putative sequence of counterexamples, to consider $s=o(n)$, $s\ge0$. All asymptotics below concern this regime. By DENSE §2, every optimizer is connected, its degrees have the form $d_i=d+q_i$ with $\max|q_i|=O(1)$, and its nontrivial Laplacian eigenvalues are at least $c n$ for some $c>0$. We first record a consequence of tree optimality not requiring a fixed density margin.

Let $A_G$ be original adjacency, $L_G$ the Laplacian, and $z_i=\lambda_i(L_G)/d-1$ off the constant vector. Then
$$
       \sum_{i=2}^n z_i=1,\qquad
       \sum_{i=2}^n z_i^2=n/d-1+\sum_i q_i^2/d^2=1+o(1),
       \qquad -1<z_i\le n/d-1\le1.
$$
The trace statements follow from $(L_G-dI)/d$, whose eigenvalue on constants is $-1$. Write $\phi(z)=\log(1+z)-z+z^2/2$. Comparison of the matrix-tree products shows that
$$
                    \sum_{i=2}^n\phi(z_i)\ge\phi(1)-o(1).
$$
Indeed we may compare with a complete join of two nearly equal parts with additional internal edges distributed proportionally to the part sizes up to rounding, made almost regular within each part. At each prescribed internal edge count, almost regularity is possible by minimizing the sum of squared degrees: a gap of two would permit moving an edge from a higher to a lower degree. These counts are feasible since $m-\lfloor n^2/4\rfloor=o(n^2)$ is nonnegative. The comparison degrees also differ from $d$ by $O(1)$; the join has a Laplacian eigenvalue $n$, and the remaining $z_i$ have square sum $o(1)$. Thus its score tends to $\phi(1)$, and the trace terms agree up to $o(1)$.

As in CUTOFF, $\phi(z)/z^2$ is strictly increasing on $z>0$ (use strict convexity of $\phi(\sqrt x)$), and negative on $-1<z<0$. It follows that one $z_i$ tends to $1$ and the remaining nonconstant eigenvalues have square sum $o(1)$. Two consequences will be used:

1. For the complement matrix $T=A/(d+1)$ of HALF the smallest eigenvalue is at least $-o(1)$. Indeed $T$ differs in operator norm by $O(1/n)$ from $(L_G+J_{\rm all})/d-I$, whose constant eigenvalue tends to one.
2. For a unit eigenvector $u_*$ of the large nonconstant eigenvalue, we have
$$
       \|2A_G-J_{\rm all}+n u_*u_*^T\|_{\rm F}=o(n).
$$
This follows from the spectral approximation of $(L_G-dI)/d$ by $-J_{\rm all}/n+u_*u_*^T$, the bounded diagonal perturbation and $d=n/2+o(n)$. The sign partition of $u_*$, assigning zeros arbitrarily, thus differs from the graph of a complete cut in $o(n^2)$ pairs: each mismatch contributes at least one to the squared Frobenius error. It follows that **any maximum cut** has $o(n^2)$ internal edges, side sizes $n/2+o(n)$ and $o(n^2)$ missing cross edges, since $m=n^2/4+o(n^2)$.

We may pass to subsequences with either $s/\sqrt n\to\infty$ or $s=O(\sqrt n)$.

## 2. Quantitative use of HALF when $s/\sqrt n\to\infty$

Choose a degree gap at least two. Use the notation of HALF §§1–5, with *finite* $\rho=(n-t)/t$, $t=d+1$, $r=1-\rho=(2s+2)/t$, and $\alpha=|R|/t$. Thus $r\sqrt n\to\infty$. Pass to a subsequence with $\alpha$ convergent. A zero limit is impossible by DENSE (5). If the limit is strictly less than one, apply HALF §§2–6 in the limit $\rho=1$: its spectral input (1) is available from §1 above and all polynomial checks used at $\delta>0$ include $r=0$ where needed. Thus we can take $\delta=1-\alpha\to0$.

We give precise error allowances to use the first coupled domain of HALF at this corner. First $\alpha\le\rho+O(1/n)$ by the complement degrees. If needed replace $\alpha$ by $\min(\alpha,\rho)$ from now on; all four normalized masses still agree with HALF up to $O(1/n)$, and $\delta\ge r>0$. In HALF §1, use $T\mathbf1=\rho\mathbf1+O(1/n)$ in maximum norm, $H\mathbf1=a\mathbf1+O(1/n)$ in normalized norm, and $T\le(\rho+O(1/n))I$; the lower bound $T\ge-(7/25)I$ holds without error for large $n$. The inverse estimates of DENSE have constants uniform here by §1 and $d/n\to1/2$. In particular HALF (2), including its centering, holds up to $O(1/n)$ since $\alpha$ is bounded below.

For the rerouting in HALF §2.3, (4) there holds up to $O(1/n)$, and (5) there up to $O(n^{-1/2})$ uniformly. To see this, the determinant Taylor estimate itself has error $O(1/n)$ after multiplication by $t^2$. If the intermediate exclusive set has size below $\epsilon t$ for a sufficiently small fixed $\epsilon$, then $|K_{zi}-K_{ji}|\le C\sqrt{\epsilon+1/n}$ uniformly by Cauchy–Schwarz and the degree bound. For an allowed intermediate vertex this is strictly less than $p$ for large $n$. If none exists and $j\in R$ the same allowance is enough for the replacement using (4) there. If $j\in C$, the resulting degree gap of at least two is impossible by the same small-norm bound applied to DENSE (5), choosing $\epsilon$ small enough. For larger exclusive sets, HALF §2.2 gives $\langle g,L_G g/t\rangle=O(1/n)$, since the forcing error in normalized norm and the forbidden-set contribution are both $O(1/n)$ and $g$ is uniformly bounded. The spectral gap then gives $\|g\|=O(n^{-1/2})$. The row bound on $T$ gives the asserted uniform error. In the coupling the sizes of the two choice sets are $t+O(1)$ and $\rho t+O(1)$; their difference tends to infinity. The larger error is paid only on mass $\delta+O(1/n)$. Thus HALF (6) has error $O(1/n+\delta/\sqrt n)$.

All algebra in HALF §§4–5 involves bounded coefficients in this corner. The mass and vector identities there hold up to $O(1/n)$ by the near-regular row bounds; the sign and capacity inequalities in (13) hold up to the same error by uniform entrywise errors in the row sums and class sizes. The lower polynomial bound can be used on the **exact cone** there: to see this, take for $E,U,V,J$ the actual normalized cross masses $SF,CF,SD,CD$, for $W,K$ the missing $CC,DD$ ordered masses including diagonals. These differ from the integral definitions by $O(1/n)$. All are nonnegative, $U,V\ge J$ and $U+V-J\le E$ exactly. If necessary reduce $W$ to $\min(W,U)$ and increase $E$ to $\max(E,2U-W)$, then reduce $K$ to $\min(K,\delta^2,V+r\delta)$. These corrections are $O(1/n)$ by the approximate inequalities. No division by a shrinking mass is needed.

Finally, in the exact replay for HALF the first coupled domain still passes after replacing the constant $\mathcal B$ of §5 there by
$$
                        \mathcal B-\delta r/1000.
$$
Run `python check-half.py --endpoint` in this directory for the exact replay. The endpoint option replaces the line defining the local polynomial $b$ inside the function for the coupled domains by

```python
    b=score(1,0,0,0,0,0,0)-Q(1,1000)*d*r*(lo==0)
```

where the code variable $d$ is $\delta$ and the boolean restricts the change to that first domain. The same rational checks pass, so the lower bound for $\Delta LQ$ in HALF is at least $\delta r/1000-O(1/n)$. But (2), (6) and their bounded multipliers give an upper bound $O(1/n+\delta/\sqrt n)=o(\delta r)$, a contradiction.

## 3. Exact expansion at a maximum cut when $s=O(\sqrt n)$

Use **new notation** in the remaining sections. Write $N=n/2$ (possibly half-integral). Fix any maximum cut, with parts $A,B$ of sizes $a=N-j\le b=N+j$ respectively. Let $K$ count the missing cross edges, $\ell_i$ their incident counts, and $k_i$ the internal degrees. Set
$$
 V=\sum_i q_i^2,\qquad Q_B=\sum_{i\in B}q_i,\qquad
 E=\operatorname{diag}(q_i)-A_{\rm int}+A_{\rm miss},\qquad
 z_i=\begin{cases}\ell_i&i\in A,\\-\ell_i&i\in B.\end{cases}
$$
Here the two adjacency matrices include just the internal edges and missing cross edges, respectively. We have $j=o(n)$, $K=o(n^2)$ by §1, and $\|E\|_{\rm op}=o(n)$ by the Frobenius norm. Put $D_0=dI+E$ and $U_*=(\mathbf1_A,\mathbf1_B)$. Then $L_G+J_{\rm all}=D_0+U_*U_*^T$. The two column identities
$$
    D_0\mathbf1_A=b\mathbf1_A-z,\qquad
    D_0\mathbf1_B=a\mathbf1_B+z
$$
give
$$
 U_*^TD_0^{-1}U_*=
 \operatorname{diag}(a/b,b/a)+(K+Z)(1/b,-1/a)^T(1/b,-1/a),
 \qquad Z=z^TD_0^{-1}z.
$$
The determinant lemma and matrix-tree theorem therefore yield the exact identity
$$
          \tau(G)=\frac{d^n}{ab}\det(I+E/d)
                                \left(1+\frac{K+Z}{ab}\right).       \tag{1}
$$

Maximality of the cut gives $k_i\le d_i/2$, so each $\ell_i\le n/4+o(n)$. In fact
$$
       \sum_i\ell_i^2\le(n/4+o(n))K,\qquad Z\le(1/2+o(1))K.
$$
For $K>0$, at most $2K/u$ vertices have $\ell_i>u=n(K/n^2)^{1/4}=o(n)$, so only $O(K^2/u^2)=o(K)$ missing edges have both endpoints there. Sum $\ell_i+\ell_j$ over missing edges, using the uniform bound and $u$ for all but that exception, then use $\|D_0^{-1}\|_{\rm op}\le(1+o(1))/d$. The inequalities also hold at $K=0$.

Let $\mathcal T$ count triangles in the union of internal and missing cross edges. Then
$$
\begin{aligned}
 \operatorname{tr}E&=0,\qquad
 \operatorname{tr}E^2=V+2(m-ab)+4K,\\
 \operatorname{tr}E^3
 &=\sum_i q_i^3+3V+6j Q_B+6\sum_i q_i\ell_i-6\mathcal T .
\end{aligned}                                                       \tag{2}
$$
Indeed $k_i+\ell_i=d_i-b+2\ell_i$ on $A$, and similarly using $a$ on $B$. Every triangle has zero or two cross edges, hence negative sign in the cubic trace.

Define
$$
                  \Phi(j)=-\log(N^2-j^2)-\frac{m-N^2+j^2}{d^2}.
$$
Since $\|E\|_{\rm op}/d=o(1)$, the log expansion of (1) gives
$$
\begin{aligned}
 d^2(\log\tau(G)-n\log d)
 ={}&d^2\Phi(j)-V/2-2K+d^2\log(1+(K+Z)/(ab))\\
    &+\frac{\sum q_i^3+3V+6jQ_B+6\sum q_i\ell_i-6\mathcal T}{3d}\\
    &-\left(\tfrac14+o(1)\right)\frac{\operatorname{tr}E^4}{d^2}.
\end{aligned}                                                       \tag{3}
$$
The last error follows eigenvalue by eigenvalue. The two $K,Z$ terms in the first line total at most $-(1/2-o(1))K$. For a complete join the same expansion applies at its given split, even if that split was not chosen as a maximum cut: then $K=Z=0$.

## 4. A rounded comparison join

Let $L=\lfloor d\rfloor$, $\theta=d-L$, $h=2m-nL=n\theta$, and $V_0=n\theta(1-\theta)$. The excess
$$
     R_0=V-V_0=\sum_i(d_i-L)(d_i-L-1)
$$
is a nonnegative even integer, zero exactly for an almost-regular graph. Each vertex outside $\{L,L+1\}$ contributes at least two, and its distance to that set is at most half its contribution. Consequently
$$
\begin{aligned}
 Q_B&\le\min(a\theta,b(1-\theta))+O(R_0),\\
 \sum q_i^3&=h(1-\theta)^3-(n-h)\theta^3+O(R_0).
\end{aligned}                                                       \tag{4}
$$
For the second identity use bounded $q_i$ and subtract the affine interpolant through the two permitted values.

If $L\ge N$, take a complete join with $b_*=L$, $a_*=n-L$, $j_*=L-N$. Give $h_B$ of the vertices in the larger part degree $L+1$ and the others degree $L$, taking $h_B$ to be the largest integer at most $\min(h,b_*)$ congruent to $h$ modulo two. Then $h_A=h-h_B$ is even and at most $a_*$ (use $h\le n-1$); use a matching for the internal graph in the smaller part. In the larger part the target internal degrees are $k=L-a_*=2L-n$ and $k+1$, with $h_B$ of the latter, and $b_* k+h_B$ even since the other part's internal sum is even. This gives
$$
 Q_*:=\sum_{i\in B_*}q_i
       \ \ge\ \min(a_*\theta,b_*(1-\theta))-1 .
$$
If $L<N$, then $n$ is odd and $L=N-1/2$. Take $a_*=L$, $b_*=L+1$, $j_*=1/2$. All $a_*$ vertices on the smaller side have degree $L+1$, and the larger side needs a matching on $h-a_*$ vertices, an even number between zero and $b_*$ since $d\ge N$ and the edge count is integral. In this case $s<1/2$ and $|Q_*|=O(n)$; we will not need the preceding sharper lower bound.

Here are construction details for the nontrivial part, of size $b_*$ with internal degrees $k,k+1$ and $h_B$ higher degrees. We can achieve
$$
          \mathcal T_*=O((s+1)^2),\qquad
          \operatorname{tr}E_*^4=O(n(s+1)^2) .                       \tag{5}
$$
For even size $2t_*$ take two equal sides and choose $k$ distinct nonzero cyclic translations between them. Add any $h_B/2$ of the reserved zero-translation edges. The $k$ steps can be chosen with the fourth trace of the regular adjacency $O(t_* k^2+k^4)$: its fourth trace is $2t_*$ times the number of ordered step quadruples satisfying $x_1-x_2+x_3-x_4=0$ in the cyclic group. Among unrestricted nonzero steps there are $O(t_*^3)$ solutions with four distinct values, $O(t_*^2)$ with three (solve for a singleton), $O(t_*^2)$ with two, and $O(t_*)$ with one. A uniform $k$-subset retains each with $j$ distinct values with probability $O((k/t_*)^j)$. This proves the asserted order by averaging, also for $k=0$ separately.

For odd size start on $b_*+1$ vertices. If $k$ is even, prescribe $h_B$ higher degrees and delete a vertex of degree $k$; if $k$ is odd prescribe $h_B+1$ higher degrees and delete one of degree $k+1$. The prescribed higher count is even in each case, the indicated vertex exists and its degree is even. Match its former neighbors in pairs on their own side. This restores all the target degrees and creates at most $O((k+1)^2)$ triangles. Deleting a vertex cannot increase the fourth adjacency trace (count closed walks). Adding a matching changes the adjacency by a matrix of fourth trace $O(n)$, as does the bounded diagonal perturbation to $E_*$. By the Schatten 4-norm triangle inequality, with $\|M\|_4=(\operatorname{tr}M^4)^{1/4}$ for symmetric matrices, these estimates give (5), using $k=O(s+1)$ and $s=O(\sqrt n)$. This triangle inequality also follows by expanding $\|(M+N)^2\|_{\rm F}$ and bounding $\|MN\|_{\rm F}^2=\operatorname{tr}(M^2N^2)\le\|M^2\|_{\rm F}\|N^2\|_{\rm F}$.

## 5. Localization and the small-excess window

Subtract the rounded comparison value in (3), using optimality, (4), (5), and $|\sum q_i\ell_i|=O(K)$. For a fixed positive constant $c_0$ and all sufficiently large orders along the sequence we obtain
$$
 c_0\left(R_0+K+\frac{\operatorname{tr}E^4}{d^2}\right)
 \le d^2(\Phi(j)-\Phi(j_*))
       +\frac{2}{d}(j Q_B-j_* Q_*)+O((s+1)^2/n) .                   \tag{6}
$$
Here the term $-2\mathcal T/d$ for the optimizer was discarded. In particular the estimate is valid without presupposing that its internal graphs are triangle-free.

We show
$$
           R_0+K+\operatorname{tr}E^4/d^2=O((s+1)^2/n).               \tag{7}
$$
As a function of $x=j^2$, the derivative of $d^2\Phi$ is
$$
                    \frac{d^2}{N^2-x}-1
                  =\frac{2Ns+s^2+x}{N^2-x}\ge0 .
$$

* If $j\le j_*$ and $L\ge N$, then $Q_B\le Q_*+1+(j_*-j)+O(R_0)$ since the minimum in (4) changes by at most $|j-j_*|$; also $Q_*\ge-1$. Thus the right side of (6) is at most $O((s+1)^2/n)+o(1)R_0$. If $L<N$ then $j=j_*=1/2$ in this case. Here the smaller side has opposite size $L+1$, so $\sum_{i\in A} q_i\ge a(1-\theta)-K$ and $Q_B\le Q_*+K$. This gives the same estimate with an additional $o(1)K$.
* If $L\ge N$ and $j=j_*+1$, then $b=L+1$. Once again $Q_B\le-a(1-\theta)+K\le K$ and $Q_*\ge-1$. The displayed derivative in this interval is $O((s+1)/n)$ and the interval in $j^2$ has length $O(s+1)$, giving (7) after absorbing $o(1)K$.
* Otherwise $j>j_*$ and $b\ge L+2$. Since $\sum_{i\in A} d_i\ge ab-K$ and $\sum_{i\in A}d_i\le a(L+1)+O(R_0)$, we have $K+O(R_0)\ge a(b-L-1)$. Therefore $n(j-j_*)=O(K+R_0)$. Now $j=o(n)$, and the derivative over this interval is $o(1)$, so the gain in the first term on the right of (6) is $o(K+R_0)$. The second term is $O(j+j_*)=o(K+R_0)$ as $j-j_*\ge1$, $j=o(n)$ and $K+R_0=\Omega(n)$.

These cases exhaust the possibilities and prove (7). If $s=o(\sqrt n)$ this already gives $R_0=K=0$ by integrality. In particular it proves the stated structural assertion since the maximum cut was arbitrary.

For the remaining subsequences we may suppose $s\asymp\sqrt n$, with constants allowed to depend on the subsequence. By (7), $K,R_0=O(1)$ and $\operatorname{tr}E^4=O(n^2)$. We also have
$$
                              j=s+O(1).                            \tag{8}
$$
Indeed $j>j_*+1$ was ruled out, and for $j\le j_*$ the preceding bound on the second term of (6) is $O(1)$, while the derivative is at least $2s/N$ so $(j_*^2-j^2)s/n=O(1)$. Since $j_*\asymp s\asymp\sqrt n$, (8) follows.

## 6. Repairing bounded defects at the critical scale

It remains to exclude $R_0>0$ in the regime (8). We retain $K,R_0=O(1)$. Internal degrees on the smaller side $A$ are bounded, while on $B$ they equal
$$
               k+O(1),\qquad k=L-a=2s+O(1)\asymp\sqrt n .
$$
In this section $k$ always refers to the current split. We give a few elementary details about bounded edits.

If a graph on $b$ vertices has degrees $k+O(1)$ and a specified target sequence with even sum differing in total absolute error by $O(1)$, first correct the edge count by $O(1)$ arbitrary additions or deletions. These are possible since both edge and nonedge counts grow. For a target in $\{k,k+1\}$, take a surplus and a deficit vertex and move one edge from the former to the latter. The former's actual degree is strictly larger, so a neighbor outside the latter's neighborhood and different from the latter exists. Repeat until correct. This costs $O(1)$ further edits and works also for a constant target.

At the same split, if $b\le L$, the target counts of degree $L+1$ in $B$ can be any integer in
$$
                  [\max(0,h-a),\min(b,h)]
$$
of the parity making $bk$ plus that count even. The other internal sum is then automatically even. For $1\le h\le n-1$ this interval has length at least one. For $h=0$ the only obstruction is $bk$ odd. Whenever feasible we can choose the count within $O(1)$ of the current count of degree $L+1$ in $B$, since all but $O(1)$ vertices are already of degree $L$ or $L+1$. Thus the target internal degrees on $B$ differ in total absolute error $O(1)$ from the old ones (also use $K=O(1)$).

If $b=L+1$, a rounded join at that split requires $h\ge a$; in fact this holds for large order. We have $Q_B\le-a(1-\theta)+K\le K$ and $h\ge a-O(1)$ from the bounded defects. The first term on the right of (6) is $O(1)$, and $j_*\asymp\sqrt n$, so $Q_*=O(\sqrt n)$ by (6). Its construction then gives $\min(a_*\theta,b_*(1-\theta))=O(\sqrt n)$. Since $h\ge a-O(1)$, necessarily $1-\theta=O(n^{-1/2})$, hence $h\ge a$. All of $A$ must now have degree $L+1$, and $h-a$ vertices in $B$ must have that degree, with compatible parity by the total edge count. Only $O(1)$ vertices in $A$ have any other degree in the original graph, since its opposite size is $L+1$, $K=O(1)$ and $R_0=O(1)$. Thus the same bounded-edit conclusion holds for $B$.

In all these feasible cases make the cross edges complete, perform the indicated bounded edits on $B$, and build a fresh bounded-degree almost-regular internal graph on $A$ with the prescribed higher count using the construction of §4 (including its odd-size case), with $O(1)$ triangles. This uses $L-b=O(1)$ when $b\le L$; when $b=L+1$ the smaller side needs no internal edges. Then the new graph has $V'=V_0$ and $Q'_B-Q_B=O(1)$. Its triangle term in (3) increases by at most $O(1+k)=o(n)$, since each edited edge in $B$ creates at most $O(k)$ triangles and the original term includes any triangles with missing cross edges. Also $\operatorname{tr}(E')^4-\operatorname{tr}E^4=o(n^2)$: $E'-E$ has Schatten 4-norm $O(n^{1/4})$ by bounded degrees on $A$, bounded diagonal entries and $O(1)$ further edge changes, whereas $\|E\|_4=O(n^{1/2})$. It follows from (3) that
$$
 d^2(\log\tau(G')-\log\tau(G))\ge R_0/2+(1/2-o(1))K-o(1),
$$
a strict improvement if $R_0>0$.

## 7. The integer-mean parity obstruction

Suppose finally $h=0$ and $bk$ is odd at the split $b\le L=d$. Thus $b,k$ are odd, and $a(L-b)$ is odd as well, so $b\le L-1$. Increase $b$ by one, moving a vertex of $A$ to $B$, and take the complete join at the new split. The larger side now needs constant internal degree $k+1$, even, and the smaller side needs bounded nonnegative internal degree $L-b-1$ with even degree sum. Construct the latter as in §4 with $O(1)$ triangles.

To update the larger side keep its old internal graph, whose degrees differ from $k$ in total absolute error $O(1)$ by $R_0,K=O(1)$ and integrality. Join the new vertex to a uniform $(k+1)$-subset of the $b$ old vertices. Of the remaining vertices leave one unmatched and add a uniform perfect matching on the rest, disjoint from existing edges. These matching vertices number $b-k-2$, even and $b-O(k)$. Such a matching exists: the allowed graph on that set has minimum degree greater than half its order, so has a perfect matching. For instance, if two vertices were unmatched by a maximum matching, they would have no edge to each other and could send at most two edges in total to each matched pair (otherwise augment), impossible.

Conditionally on the vertex set for the matching, the inclusion probability of any edge is at most $(1+O(k/b))/b$. For a specified allowed edge $uv$ in a matching, choose an oriented other matched edge $xy$ and replace $uv,xy$ by $ux,vy$. All but $O(k)$ of the $b-O(k)$ choices are allowed, and the resulting matching not containing $uv$ determines the starting matching and orientation from the partners of $u,v$. This proves the bound by counting.

The expected number of triangles through the new vertex is $O(k^3/b)=o(n)$, by counting the old edges inside its random neighborhood. The added matching creates at most one new matching edge per triangle, none through the new vertex. Thus the expected number of new triangles involving a matching edge is at most
$$
         \frac{1+O(k/b)}{b}
           \sum_{i\in B}\binom{k_i}{2}
                \le k^2/2+o(n).
$$
Take a realization with the total increase at most $k^2/2+o(n)$. All but one old vertex received one extra edge, and the new vertex has degree $k+1$, so only $O(1)$ edits are needed to obtain exact degrees by the bounded-edit argument. Their extra triangle cost is $O(k)=o(n)$.

We still have $\operatorname{tr}(E')^4-\operatorname{tr}E^4=o(n^2)$: besides the bounded-degree changes, $O(1)$ cross defects and the matching, the new star of $k+1$ edges has Schatten 4-norm $O(\sqrt k)=O(n^{1/4})$. Here $E$ encodes **only** internal and missing cross edges off its diagonal, so moving a vertex does not require charging all the edges of a complete cut. Also $Q_B=O(1)$ since the old integer-mean deviation is supported on $O(1)$ vertices, and $Q'_B=0$.

The change in the first term of (3) is
$$
 d^2[\Phi(j+1)-\Phi(j)]
     =\frac{4js}{d}+o(1).
$$
Indeed integrate $(2Ns+s^2+x)/(N^2-x)$ over $j^2\le x\le(j+1)^2$, using $j,s=O(\sqrt n)$ and $d=N+s$. The triangle term costs at most $k^2/d+o(1)$. Their net contribution is at least
$$
                 \frac{4js-(s+j)^2}{d}-o(1)
                      =-\frac{(s-j)^2}{d}-o(1)=-o(1),
$$
by (8) and $k=L-a=s+j$. Thus (3) again gives a strict improvement when $R_0>0$, a contradiction.

Every subsequence of counterexamples would have a further subsequence in one of the regimes excluded above. This proves the theorem.
