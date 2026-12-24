# Simultaneous directions in regular graphs: coefficient 1/6

This combines the [regular Walsh proof](REGULAR.md) and the [simultaneous path proof](HALF-EXPONENT.md). The unrestricted half-exponent and the [single-Hamilton-cycle regular estimate](REGULAR-HOSTS.md) remain distinct.

**Theorem.** For every $nd$ even with $h=\min(d,n-1-d)\to\infty$, there is a single labeled simple $(d+2b)$-regular host, $b=O((\log h)^2)$, from which deleting $b$ edge-disjoint Hamilton cycles gives connected $d$-regular graphs with
\[
 \log\big|\{\tau(G)\}\big|\ge (n/6)\log h-O(n\log\log h).
\]
Without the host restriction, the proof ends at Section 4. For fixed $c<1/6$ the lower bound $cn\log h$ is available with $b$ bounded independently of $n,h$. The degree and edge-count conditions are consistent: $2b=o(h)$, $d+2b\le n-1$ for large $h$, and deleting $bn$ edges preserves the parity requirement $nd$ even.

## 1. Shared Walsh alphabets

Take $k$ to be the smallest power of 3 at least $\log h$, or take a fixed power of 3 at least 3. Let $s=k/3$, $g=(k-1)/2$ and $b=gs$. The layer coordinates and the $g$ projective directions, each with two real contrasts, are as in Section 1 of the half-exponent proof. Recall that a positive equal-color link in direction $j$ has degree $s$, acts by $s$ in that direction and vanishes in every other direction.

Let $m$ be the largest power of two at most $h/(\log h)^6$. On the binary group of order $m$, take the two cubelike graphs $C_1,C_2$ and Walsh matrix $B$ of Section 1 of the regular proof. The same argument applies with this $m$: all but $O(m/\log h)$ of the labels have both eigenvalues bounded by $\sqrt{m\log h}$, and the sum of squared multiplicities of unordered eigenvalue pairs is $O(m)$. As in that proof, with bad labels and at most two further labels fixed in position there are $\exp(m\log m-O(m))$ distinct words per class in each direction.

Use $S$ spare vertices where $S$ is the least integer at least $30kn/h$ congruent to $n$ modulo $k$, leaving $N=(n-S)/k$ layers of size $k$. Set
\[
 t=\left\lfloor\frac{N-3g}{6km}\right\rfloor,\qquad M=2kmt .
\]
Use $M$ primary layers, $2M$ auxiliary layers, $3g$ marker layers, and leave the remaining layers initially unused. The $t$ panels of primary layers each have $2k$ classes $B_u,D_u$ indexed modulo $k$, each containing $m$ layers. Each class is one complete copy of the $m$ Walsh labels, with its own two auxiliary lists of $m$ layers each. This is possible since $N/(km)\to\infty$. In particular
\[
 M=n/(3k)-O(n/h+km+k).
\]

We first construct an $h$-regular graph $R$ and eventually take $G=R$ if $d=h$ and $G=\overline R$ otherwise. Connect the primaries to their two auxiliary lists by the fixed signs $B_{ux}$ using an equal-coordinate matching for a positive sign and its complement inside the complete join for a negative sign. Within each auxiliary list use equal-coordinate matchings on the edges of the corresponding cubelike graph. These are **full-coordinate** matchings on $k$ vertices, not the degree-$s$ equal-color links. They act by the desired scalar sign on every contrast simultaneously.

## 2. Primary paths and the sign choice

In each panel and direction $j$, arrange the primary layers in the same class sequence as in the half-exponent proof, now with $m$ repetitions. Fix its first layer $U_{\rm panel}$ as the same member of $B_0$ for all directions and its last layer $V_{j,\rm panel}$ in $D_{2j+1}$. Permute the labels within each class subject to these endpoint constraints and to fixed positions of bad labels, independently in each direction. Concatenate the panel paths in fixed panel order. This produces a path of $M$ layers in each direction. Its first layer $U$ and last layer $V_j$ are fixed.

As in the half-exponent proof, consecutive layer pairs in one panel have shifts $2j,2j+1$ unique to that direction. A boundary link from the last layer of a panel to the first of the next is likewise unique because the final layers differ across directions. Thus all links are supported on different layer pairs. The closing pairs $U,V_j$ are never consecutive: for a single panel this follows from the shift and endpoint check, and for more panels they are not boundary pairs. The choices give at least
\[
 \exp\big(gM(\log m-O(1))\big)
\]
distinct simultaneous words of unordered eigenvalue pairs.

Write $P$ for the union of all consecutive equal-color links, using direction $j$ on its own path. For $d>h$ put exactly $P$ into $R$ on the potential path pairs, and put complete joins between $U$ and all $V_j$. For $d=h$ start instead with complete joins on all pairs of primary layers in the same panel except closing pairs, and on the fixed boundary pairs, then remove $P$; leave the closing pairs empty. In either case $P$ and the closing pairs are absent from $G$, and restoring $P$ there will cancel all order dependence.

For each $j$ add to $R$ the three marker layers with the four equal-color links around $V_j,a_j,b_j,c_j,V_j$ in its direction, with only the closing marker link twisted as in the half-exponent proof. The degree $e_i$ at each vertex of layer $i$ is word-independent, since all directions have prescribed endpoints. It is $O(k^2m+k^2)$: this even covers all the prefilled complete joins of a whole panel.

## 3. Regularity

Here are details of adapting the number of residues in Section 3 of the regular proof from 3 to $k$. Initially there are no edges incident to spares. Choose the even number $r\in[2k,4k)$ congruent to $h$ modulo $k$; this exists because $k$ is odd. Use a circulant on the $S\ge60k$ spares with neighbors at distances $1,\ldots,r/2$. For an even $v\in[2k,4k)$ add a $k$-regular bipartite graph between two intervals of $v/2$ spares each, starting at positions $0$ and $5k$. All cross-pairs were previously absent by their cyclic separation. Use $k$ distinct shifts of the two equal intervals. Choose $v$ so that
\[
 Z=S(h-r)/k-v\ \equiv\ \sum_i(h-e_i)\pmod k .
\]
The $k$ possible even numbers give every residue. Exactly $v$ spares now have internal degree $r+k$; the others have degree $r$.

Choose $z_i\equiv h-e_i\pmod k$ with sum $Z$ by starting from the least nonnegative residues and distributing increments of $k$ evenly. Then $|z_i-Z/N|\le2k$. Indeed $Z/N=S(h-r)/(n-S)-v/N=(30+O(1))k$, more precisely between $29k$ and $32k$ for large $h$, since $S=30kn/h+O(k)$ with rounding error less than $k$, and $h\le n/2$. Thus $25k\le z_i\le35k<S$. By consecutive cyclic allocation of these $z_i$ spares, listing all non-primary layers first, their column totals differ by at most one. Order the spares to put the smaller totals on those $v$ of larger internal degree. Connect a chosen spare to the whole corresponding layer. This fills every spare degree exactly.

We still need
\[
 f_i=(h-e_i-z_i)/k=h/k-O(km+k)
\]
complete joins at layer $i$. The sum $\sum_i f_i$ is even since the remaining total vertex-degree deficit $k^2\sum_i f_i$ is even and $k$ is odd. On the allowed graph of layer pairs forbid all fixed link pairs, same-panel primary pairs, boundary and closing pairs. Every layer misses $O(km+k)$ partners. The dense completion lemma of the regular proof applies with parameter $p=h/k\le0.55N$ and error $O(km+k)=o(p)$, so there is a connected factor with degrees $f_i$. Insert full joins on this factor. The result $R$ is connected and $h$-regular. In the complement case $G$ is connected by minimum degree $d\ge n/2$. We may postpone choosing this factor until after the extra constraints of Section 5.

## 4. Decoding with the increased link weight

Take $(q,\eta)=(h,-1)$ if $d=h$ and $(n-h,+1)$ otherwise. Delete a spare row and column from the Laplacian of $G$. For each direction and sign take the contrast coordinates on all primary layers, **both full auxiliary lists for every class**, and the three markers of this direction. As in both proofs the resulting $2g$ restrictions are invariant integral blocks; extra contrast coordinates on other markers and unused layers are scalar blocks. The layer-constant part with spare entries is also integral. Thus the product of the $2g$ determinants divides the tree count.

All directions see exactly the same auxiliary blocks $qI+\eta C_1,qI+\eta C_2$ and the same Walsh couplings with the primary rows permuted in path order. Their Schur complement gives the rational digits
\[
 x(u)=q-\frac{m}{q+\eta\lambda_{1,u}}-\frac{m}{q+\eta\lambda_{2,u}},
\]
as well as the known positive multiplier
\[
 D=\big(\det(qI+\eta C_1)\det(qI+\eta C_2)\big)^{M/m}.
\]
The remaining path off-diagonal has absolute value $s$, since prefilled complete joins act by zero and the sign of the path link is immaterial. Each marker has diagonal $q$, its adjacent off-diagonal is $\eta s$ and its last attachment has the sign of the twist. Exactly as in Section 3 of the half-exponent proof, the two determinants divided by $D$ have the form $D_0K_M-\beta_\sigma K_{M-1}$, with $\beta_+-\beta_-=4s^4$, where $K_i=x_iK_{i-1}-s^2K_{i-2}$, $K_{-1}=0,K_0=1$. So we recover $y_M=K_M/K_{M-1}$ in each direction.

For clarity the feedback estimate now changes. For every label $x=q-2m/q+O(m^2/q^2)$, and $y_i=x_i-s^2/y_{i-1}$ for $i>1$, $y_1=x_1$. Thus $q-1\le y_i\le q$ by induction for large $h$. All possible $y_i$ lie within $O(m^2/q^2+s^2/q)$ of $q-2m/q$. The width of possible feedback terms $s^2/y_{i-1}$ is at most
\[
 O(s^2m^2/q^4+s^4/q^3)=o(m/q^3)
\]
because $s^2m/q+s^4/m=o(1)$. By Section 5 of the regular proof, distinct good unordered pairs give digits separated by at least a constant times $m/q^3$, since $m\log h=o(q)$. Therefore the last good pair is determined at every movable step, and fixed labels are known. Recover $y_{i-1}=s^2/(x_i-y_i)$ and continue. This determines all simultaneous words from the ordered factors.

As in the half-exponent proof the $k=2g+1$ bins, including the residual quotient, cost at most $O(n\log k)$ in the logarithm, since $k=O(\log n)$. Hence
\[
 \log|\{\tau(G)\}|\ge gM(\log m-O(1))-O(n\log k).
\]
For growing $k\asymp\log h$, $gM=((k-1)/(6k))n-O(kn/h+k^2m+k^2)$ and $\log m=\log h-O(\log\log h)$. The claimed bound follows. At fixed $k$ the leading coefficient is $(k-1)/(6k)$.

## 5. Realizing the same family by deletions of Hamilton cycles

Partition the variable links of each direction into $s$ matchings per step by alternating fiber shifts, and close them at $V_j,U$ by the return permutation of Section 5 of the half-exponent proof. Here $M$ is even. We get $b=gs$ edge-disjoint Hamilton cycles on the primary vertices with disjoint fixed closing matchings, all absent from $G$. Delete one designated closing edge from each cycle for replacement by a path through all non-primary vertices. Its endpoints are independent of the word.

Let $\mathcal W$ be the non-primary layers, $|\mathcal W|=(2/3+o(1))n/k$. For each spare choose $2b$ distinct layers of $\mathcal W$ with the spare-to-layer edges absent in $G$, requiring that the choices are disjoint over all spares. If $d=h$, a spare has at most $h/k$ neighbors among layers in $R$, so at least $(1/6-o(1))n/k$ choices are available, whereas $2bS=O(k^3n/h)=o(n/k)$. If $d>h$, we require neighbors in $R$. By the round-robin order each spare has at least $\lfloor25k|\mathcal W|/S\rfloor=\Omega(h/k)$ neighbors in $\mathcal W$, while each layer has at most $35k$ spare neighbors. The neighbors of any set of spares therefore number at least $\Omega(h/k^2)$ times its size, which exceeds $2b$ times its size. Apply Hall's theorem to $2b$ copies of each spare.

Make one replacement path at a time. For that path form a three-vertex unit through each spare, using one vertex from each of its next two selected layers. Take all remaining non-primary vertices as singleton units, and add the two ends of the designated closing edge as singleton terminals. Two units are compatible if every pair of exposed ends is in distinct allowed layers and no such layer pair has been used by a previous replacement for an edge between units. Each layer has $O(km+k)$ originally forbidden partners and $O(kb)$ additional exclusions, since a layer contributes at most $k$ vertices to each previous path. Thus each unit misses $O(k^2m+k^2b)=o(n)$ of the $\Theta(n)$ units. A path between the two terminals through all units exists by the greedy extension and insertion argument in Section 3 of the regular-host addendum: reserve the last endpoint, build to one third of the units, join to that endpoint by a fresh common neighbor, and insert every omitted unit into an edge whose two ends it sees. Orient and expand the units. No spare edge or other edge is reused across replacements.

Prescribe each distinct used layer pair between units once to have no edges in $G$. For $d=h$ further forbid these pairs in the completion graph. For $d>h$ put the corresponding complete joins in $R$, remove the pairs from the completion graph and reduce the required degrees accordingly. This changes degrees and forbidden bounds by $O(kb)=o(h/k)$, preserves parity of the total remaining factor degree and permits the same connected-factor argument. This choice is word-independent.

Finally restore in $G$ the edges of $P$, the retained closing matchings and the replacement paths. This is a fixed graph because only $P$ varied, and those edges are now all restored. Every vertex gains $2b$ distinct neighbors by the edge-disjoint Hamilton cycles. This proves the additional host assertion.

## Reproducibility and scope

`python3 check-regular-core.py` (Python and NumPy) checks degree completion, the two simultaneous invariant actions, and the path factors and decoding at explicit small parameters. It does not compute the full tree count or replay the Hamilton packing of §5. The proof of that packing is symbolic. The coefficient $1/6$ pertains to the multi-cycle construction; the separate $1/9$ result uses a single cycle. No leading constant is claimed sharp.
