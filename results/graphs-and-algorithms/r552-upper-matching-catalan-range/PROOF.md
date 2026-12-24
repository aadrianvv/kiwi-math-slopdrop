# A degree-uniform initial range in the Upper Matching Conjecture

**Research manuscript.** The statement below is an initial range, not the full conjecture.

Let $G$ be a finite simple $d$-regular graph on $n$ vertices, $d\ge2$. Write $m_t(G)$ for its number of matchings of size $t$, and
\[
 B_d(z)=\sum_{j=0}^d\binom dj^2 j!\,z^j .
\]
For integers
\[
 0\le k\le 1+\frac{nd}{2(6d-5)}
 \tag{1}
\]
we have
\[
 m_k(G)\le [z^k]\, B_d(z)^{n/(2d)} .
 \tag{2}
\]
The power on the right is the formal expansion at zero. When $2d\mid n$ it counts matchings in $n/(2d)$ copies of $K_{d,d}$. In particular the range includes all $k\le 1+n/12$, uniformly in $d$, with no lower bound on $n$.

Equality in (2) holds for all graphs for $k\le2$, for exactly the triangle-free graphs for $k=3$, and for exactly the unions of $K_{d,d}$ for $k\ge4$ in range. For $d=1$ the graph itself is a union of $K_{1,1}$ and the comparison is automatic at every size.

[Friedland, Krop and Markström, (1.4) and the following paragraph](https://arxiv.org/pdf/0801.2256#page=2) state the bipartite conjecture and its extension to nonbipartite graphs. The divisible-order general-graph formulation appears as [Davies, Jenssen and Perkins, Conjecture 2](https://arxiv.org/pdf/2004.06695#page=2). Their Theorem 3 proves every size once $n\ge N(d)$, and their Theorem 7 gives $k\le\varepsilon(d,4)n$ without that cutoff. Here the size fraction is absolute and explicit, and (2) does not require divisibility. In nondivisible order (2) is a bound, not a determination of the exact extremizer. The perspective of dual constraints on local matching data is inspired by [Davies, Jenssen, Perkins and Roberts, §7](https://arxiv.org/pdf/1508.04675#page=10), who prove occupancy and evaluated partition-function bounds.

## 1. Deletion and local test functions

Write $M=n/2$ (not necessarily integral) and $D=d-1$. For a matching $J$, the free graph is induced by all vertices not covered by $J$. Let $r_J(u)$ be the degree of a free vertex $u$ in this graph. For a function $F$ on $\{0,\ldots,d\}$ write
\[
 A_t(F)=\sum_{\substack{J\text{ matching}\\ |J|=t}}\ \sum_{u\text{ free}} F(r_J(u)).
\]
Then $A_t(1)=2(M-t)m_t$ and $A_{t-1}(r)=2t\,m_t$ for $t\ge1$, the latter by marking and orienting one edge and deleting it. Here $r$ denotes the identity function.

For any nonincreasing $h$ on $\{0,\ldots,D\}$ and $t\ge1$,
\[
 A_t((d-r)h(r))\ \ge\ A_{t-1}(r(r-1)h(r-1)).
 \tag{3}
\]
Terms with zero prefactor need no evaluation outside the domain. To prove this, count each free $u$ once per covered neighbor $v$, weighted by $h(r_J(u))$. Delete the matching edge $vw$ covering that neighbor. Conversely, in the new free graph at size $t-1$, choose an oriented edge $uv$ and a neighbor $w\ne u$ of $v$. Adding $vw$ leaves $u$ with degree $r_u-1-\mathbf 1_{\{uw\in E(G)\}}$, where $r_u,r_v$ refer to the free graph before the addition. Its weight is at least $h(r_u-1)$. Thus the contribution per unoriented free edge $uv$ is at least
\[
 (r_v-1)h(r_u-1)+(r_u-1)h(r_v-1)
 \ \ge\ (r_u-1)h(r_u-1)+(r_v-1)h(r_v-1).
\]
The second inequality is monotonicity of $h$. Summing proves (3). Both inequalities are equalities on unions of $K_{d,d}$: each free graph is a union of balanced complete bipartite graphs and has no triangles.

Fix $k\ge2$ and put $L=k-1$. Set $F_L(r)=r$ and recurse for $t=L,L-1,\ldots,1$ by
\[
 h_t(r)=\frac{F_t(d)-F_t(r)}{d-r}\quad(0\le r\le D),\qquad
 F_{t-1}(r)=\frac{M-t}{t}F_t(d)\,r-r(r-1)h_t(r-1).
 \tag{4}
\]
The second term is zero at $r=0$. Whenever $h_t$ is nonincreasing, substitution into (3) gives $A_t(F_t)\le A_{t-1}(F_{t-1})$. Thus, if all these tests are nonincreasing,
\[
 2k\,m_k=A_L(F_L)\le A_0(F_0)=n F_0(d).
 \tag{5}
\]
The bound equals $2k[z^k]B_d(z)^{n/(2d)}$: for fixed $k,d$, both sides of this identity are polynomials in $n$, and equality holds at every positive multiple of $2d$ by the exact deletion count on the union of complete bipartite blocks. This identity does not require monotonicity at those multiples, since both local comparisons are then identities for any test.

## 2. A positive operator for divided differences

Since $F_t(0)=0$, put
\[
 C_t=d(M-t)/t,\qquad a_t=C_t h_t(0),\qquad a_{L+1}=1.
\]
Subtraction in (4) gives $h_L=1$ and $h_{t-1}=a_t\,1-T h_t$, where
\[
 (Th)(r)=\frac{d(d-1)h(D)-r(r-1)h(r-1)}{d-r}\quad(0\le r\le D).
\]
The expression $h_0$ is optional. Write $p_\ell=T^\ell 1$ and $\Delta f(r)=f(r+1)-f(r)$ for $0\le r<D$. The needed kernel estimate is
\[
 0\le \Delta p_{\ell+1}(r)\le 4D\,\Delta p_\ell(r)
 \qquad(\ell\ge1).
 \tag{6}
\]
Also $p_1(r)=D+r$ and $\Delta p_2(r)=2D+2r<4D$.

Here is a proof of (6). Expand in the basis $b_i(r)=\binom ri/\binom Di$, $0\le i\le D$, and write
\[
 p_\ell(r)=D^\ell\sum_{i=0}^D y_i^{(\ell)}b_i(r).
\]
The coefficient vectors start at $y^{(0)}=e_0$ and evolve by $y^{(\ell+1)}=P y^{(\ell)}$, where
\[
 (P y)_i=\sum_{j\ge i}y_j+w_i y_{i-1},\qquad
 w_i=1-\frac{i-1}{D}\quad (1\le i\le D).
 \tag{7}
\]
At $i=0$ omit the last term. Indeed
\[
 T b_j=D\sum_{i=0}^j b_i+(D-j)b_{j+1},
\]
with the last term omitted for $j=D$. This follows upon multiplying by $d-r$ and using $r b_i=i b_i+(D-i)b_{i+1}$, with the same endpoint convention, and $r b_j(r-1)=(r-j)b_j(r)$. In particular every coefficient is nonnegative.

Every two-row, two-column minor of $P$ in increasing order is nonnegative. Each row consists of zeros, a possible single entry in $[0,1]$, then ones; the transition moves one position to the right in successive rows. More explicitly, in two distinct rows every column where the later row is nonzero has a one in the earlier row. Consequently, if nonnegative vectors $a,b$ satisfy $a_i b_j\ge a_j b_i$ for $i<j$, the same holds for $Pa,Pb$, by expanding the two-row determinant in pairs of columns. Starting with $e_0,Pe_0$, it follows that $y^{(\ell)}, y^{(\ell+1)}$ have this property for every $\ell$.

For $i\ge1$ we have $\Delta b_i(r)=(i/D)\binom r{i-1}/\binom{D-1}{i-1}$. The binomial ratio is nonincreasing in $i$ and equals one at $r=D-1$. Therefore
\[
 \frac{\Delta p_{\ell+1}(r)}{D\Delta p_\ell(r)}
 \le\frac{S_{\ell+1}}{S_\ell},\qquad
 S_\ell=\sum_i i y_i^{(\ell)} \qquad(\ell\ge1).
 \tag{8}
\]
This is the preceding two-vector comparison after cross-multiplication and grouping pairs of indices; denominators are positive since $y_1^{(\ell)}>0$.

## 3. The Catalan comparison

Compare (7) with the infinite matrix obtained by setting every $w_i=1$. Its iterates on $e_0$ are
\[
 z_i^{(\ell)}=\frac{i+1}{\ell+1}\binom{2\ell-i}{\ell}\quad(0\le i\le\ell),
 \qquad z_i^{(\ell)}=0\quad(i>\ell).
\]
Indeed $z_0^{(\ell+1)}=z_1^{(\ell+1)}$ and $z_i^{(\ell+1)}-z_{i+1}^{(\ell+1)}=z_{i-1}^{(\ell)}$ for $i\ge1$, as follows by substitution. Their successive nonzero ratios are $\frac{i+2}{i+1}\frac{\ell-i}{2\ell-i}$, decreasing in $i$.

We claim that $y_i^{(\ell)}/z_i^{(\ell)}$ is nonincreasing on $0\le i\le\ell$, extending $y$ by zero above $D$. This holds initially. For the induction, extend $P$ to all indices with $w_i=\max(0,1-(i-1)/D)$. The two-row comparison just proved shows that $(Py)_i/(Pz)_i$ is nonincreasing wherever defined, since $y_i/z_i$ is nonincreasing. The other factor in the new ratio is
\[
 \frac{(Pz)_i}{z_i^{(\ell+1)}}=
 1-(1-w_i)\frac{z_{i-1}^{(\ell)}}{\sum_{j\ge i-1} z_j^{(\ell)}}\qquad(1\le i\le \ell+1),
\]
and at $i=0$ it is one. This too is nonincreasing: the fraction is nondecreasing because its reciprocal is a sum of products of the nonincreasing successive ratios of $z^{(\ell)}$, with fewer terms as the starting index increases. Multiplying proves the claim; a vanishing $(Pz)_i$ occurs only at the final index and there $Py$ vanishes as well.

From (7), $S_{\ell+1}\le\sum_j\binom{j+2}{2}y_j^{(\ell)}$. Put $c_j=\binom{j+2}{2}-4j$. For $\ell\ge1$, the $j=0,1$ terms in $\sum c_jy_j^{(\ell)}$ cancel since $y_0^{(\ell)}=y_1^{(\ell)}$. The same holds for $z$. The remaining $c_j$ are negative for $2\le j\le4$ and positive for $j\ge5$. By the ratio comparison, it suffices to show $\sum c_jz_j^{(\ell)}\le0$: when $\ell\ge5$ compare all the ratios with $y_4^{(\ell)}/z_4^{(\ell)}$, and when $\ell<5$ there are no positive terms left.

For the unrestricted recursion write $Z_\ell=\sum i z_i^{(\ell)}$ and $\mathrm{Cat}_j=\binom{2j}{j}/(j+1)$. We have $\sum_i z_i^{(\ell)}=z_0^{(\ell+1)}=\mathrm{Cat}_{\ell+1}$. Summing the recursion in both indices gives
\[
 Z_\ell=\mathrm{Cat}_{\ell+2}-2\mathrm{Cat}_{\ell+1}
       =\frac{2\ell}{\ell+3}\mathrm{Cat}_{\ell+1}.
\]
Thus $\sum c_j z_j^{(\ell)}=Z_{\ell+1}-4 Z_\ell\le0$, since
\[
 \frac{Z_{\ell+1}}{Z_\ell}
   =\frac{(4\ell+6)(\ell+1)}{\ell(\ell+4)}\le4\qquad (\ell\ge1).
\]
This proves $S_{\ell+1}\le4S_\ell$, completing (6) by (8).

## 4. Applying the kernel estimate

In range (1), $C_t\ge5D$ for $1\le t\le L$, and the $C_t$ decrease as $t$ increases. We prove backwards that the $h_t$ are nonincreasing with positive value at zero, and that $a_t\ge4D a_{t+1}>0$. This is immediate at $t=L$.

For $t<L$, assume the assertions at all larger indices. Iterating the recursion yields
\[
 h_t=\sum_{i=0}^{L-t}(-1)^i a_{t+1+i}p_i .
\]
In its forward difference the constant term disappears and each negative odd-index term dominates the following positive term by (6) and the inductive ratios. An unpaired final odd term is nonpositive. The first pair gives strict decrease by $\Delta p_1=1$ and $\Delta p_2<4D$, and the first negative term alone does so if $L-t=1$. Finally
\[
 h_t(0)=a_{t+1}-D h_{t+1}(D)
 \ge a_{t+1}(1-D/C_{t+1})>0,\qquad
 a_t\ge (C_{t+1}-D)a_{t+1}\ge4D a_{t+1}.
\]
This closes the induction. Formula (5) proves (2). The cases $k=0,1$ follow by counting the empty matching and the edges directly.

If $k=2$ the sole test is constant, so equality always holds. For $k\ge3$, $h_1$ is strictly decreasing and any triangle gives strictness in (3) at $t=1$. At $k=3$ the only other test is constant, and the free graph before adding the first edge is regular, proving the equality characterization there. For $k\ge4$, $h_2$ is also strictly decreasing. Any connected triangle-free component which is not complete bipartite contains an induced path $u v w x$ of length three: otherwise the component has diameter at most two by shortest paths, and for any vertex every vertex at distance two must be adjacent to all its neighbors (a missing edge would give such a path). Triangle-freeness then makes the two classes independent. Given the path, after choosing $uv$ the free edge $wx$ has free endpoint degrees $d-1,d$. This gives strictness in the second comparison in (3) at $t=2$. Regularity forces each complete bipartite component to be $K_{d,d}$, as required.


## Reproducibility

Run `python3 check.py` for an optional finite replay of the Catalan kernel comparisons, the dual recurrence and small graph examples. The proof does not depend on these tests.
