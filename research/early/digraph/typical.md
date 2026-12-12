# The ordered structure above the triangle-fan transition

Write $r=2n-2-m$. Take a uniformly random labelled minimal strong digraph with $m$ arcs. Suppose
$$
   r=o(n),\qquad \liminf r/\log n>2,\qquad
   B=r^2/2,\qquad \mu=\frac{nB}{n+B}.
$$
Delete both arcs of each bidirected edge to obtain $D$. Call the vertices of total degree at least $\mu/r$ in $D$ the set $U$. All degrees below are in $D$ unless specified otherwise. The following statements hold in probability.

* There are $(1+o(1))\mu$ nonisolated vertices in $D$ and $u=|U|=(1+o(1))r$. All but $o(\mu)$ of the nonisolated vertices outside $U$ have just two incident arcs, forming a path $a\to x\to b$ with $a,b\in U$.
* There is an ordering $v_1,\ldots,v_u$ of $U$ with this property. If $N(S,T)$ counts these paths from $S$ to $T$, then
$$
 \max_{S,T\subseteq U}
 \left|N(S,T)-\frac{2\mu}{u^2}
       \#\{(i,j): i<j,\ v_i\in S,\ v_j\in T\}\right|=o(\mu).
$$
* In the same order the degree profile satisfies
$$
 \sum_{i=1}^u \left(
  \left|d^-(v_i)-\frac{2\mu(i-1)}{u^2}\right|
 +\left|d^+(v_i)-\frac{2\mu(u-i)}{u^2}\right|\right)=o(\mu).
$$

Thus already at $r\sim c\sqrt n$ the fraction of vertices remaining nonisolated tends to $c^2/(2+c^2)$. In the uniform model **without fixing the arc count**, one can instead use the original digraph throughout and threshold $\tfrac12\log n$. Then $u\sim 2n/\log n$ and the empirical distribution on $U$ of the pairs of in- and out-degrees divided by $\log n$ converges weakly in probability to the law of $(X,1-X)$ for $X$ uniform on $[0,1]$.

## Counting on the scale of the surviving vertices

Use [the block decomposition](triangle-fans.md). Let $k$ count the nontrivial blocks of $D$, with deficits $j_1,\ldots,j_k$ summing to $r$. In each apply §§1–2 of [the logarithmic count](digraph.md) with local parameter $j_i+2$. No pruning is needed in an oriented block. Altogether we have $h=O(r)$ distinguished vertices $H$, $e=2h-r-2k$ direct arcs and $t$ further vertices on two-arc paths. Put $s=h+t$. For any such labelled $D$ the number of original digraphs divided by $n^{n-2}$ is
$$
             n^{k-s}\prod_i s_i \le n^{k-s}(n/k)^k,
$$
where $s_i$ are the block sizes, by weighted Cayley. The graph $D$ already determines the blocks, so there is no further choice of partition.

Let $P$ consist of the endpoint pairs of these paths on $H$. For its weak components put $a_i=|C_i|-1$, for its strong components put $b_j=|Q_j|-1$, and write $a=\sum a_i$, $b=\sum b_j$. Isolates count in both lists. By (4) of the logarithmic count applied in each block,
$$
                  b\le a,\qquad a+b\le r.
$$
The set $F$ of all distinct-vertex pairs within each weak component that go forward in a chosen topological order of its strong components or stay within one strong component has size
$$
 |F|=\sum_i\binom{a_i+1}{2}+\sum_j\binom{b_j+1}{2}\le B+O(r).
$$
These are potential addresses, with no assertion that all occur. If $r=O(\sqrt n)$ we can describe $F$ exactly in $\exp(O(r\log r))=\exp(o(\mu))$ ways on fixed $H$. When $r/\sqrt n\to\infty$, use the binning from §2 there on all of $P$ at once with $L=\lceil\log(n/r)\rceil$. This costs $\exp(o(n))=\exp(o(\mu))$ descriptions. In both cases each description gives a set $F'\supseteq F$ with $|F'\setminus F|=o(B)$ and $|F'|\le B_+=(1+o(1))B$, taking $B_+\ge B$.

Normalize all counts by $n^{n-2}$. The denominator, the normalized count of all graphs at this $r$, is at least
$$
              r^{-r}(1+B/n)^n\exp(-o(\mu)).                       \tag{1}
$$
Indeed, for $r/\sqrt n\to\infty$ use (2) of the logarithmic count with $d=r+2$. For $r=O(\sqrt n)$ and $r/\log n\to\infty$, the chain lower bound in §4 there loses only $O(r\log n)=o(\mu)$ in the logarithm. For $r/\log n\to\alpha\in(2,\infty)$ use (2) of the block estimate, since $n\log(1+B/n)\sim B$. These regimes suffice by passing to subsequences.

In the last regime we may restrict to $k=o(r)$ with probability tending to one by the block estimate (use a deterministic upper bound $k\le\delta_n r$ with $\delta_n\to0$ sufficiently slowly). For fixed $h,k,t$, choose $H$, the $t$ labels and direct arcs. The last choice costs at most $\exp(O(r))r^e$ as in §3 of the logarithmic count. Together with the descriptions and the tree factor, the normalized upper bound becomes
$$
 \exp(o(\mu))\,r^{-r}
 \left(\frac{n^2}{kr^2}\right)^k
 \frac{r^{2h}}{h!}\binom{n-h}{t}(B_+/n)^t.                          \tag{2}
$$
Here we used $\binom nh\le n^h/h!$. Each description counts at most $B_+^t$ assignments for the path labels, including possibly invalid choices.

The factor raised to $k$ is at most $\exp(o(\mu))$. For $r=O(\sqrt n)$ this follows from $k\log n=o(r^2)$ in the retained ranges. For $r/\sqrt n\to\infty$ use $k\log(n^2/(kr^2))\le n^2/(\mathrm e r^2)$. After summing in $t$, the remaining $h$ factor is at most
$$
         \frac{(r^2/(1+B_+/n))^h}{h!}\le\frac{(2\mu)^h}{h!}
              =\exp(o(\mu))
$$
since $h=O(r)=o(\mu)$. Also $n\log((n+B_+)/(n+B))=o(\mu)$. Thus (2), summed over the polynomially many $h,k$, matches (1) up to $\exp(o(\mu))$. In particular this proves the refined estimate
$$
 \log(A_{n,2n-2-r}/n^{n-2})=n\log(1+B/n)-r\log r+o(\mu)
$$
throughout the stated range, since the retained graphs have probability tending to one.

## From the count to an order

Any extra factor $\exp(-\Omega(\mu))$ in this upper bound gives a negligible probability. First, the binomial sum in (2) has parameter $B_+/(n+B_+)$ on $n-h$ trials and mean $(1+o(1))\mu$. The Chernoff bounds therefore give $t/\mu\to1$. Next, descriptions with $|F'|\le(1-\epsilon)B$ lose a factor at least as strong as $(1-\epsilon)^t$ for fixed $\epsilon>0$. Thus $|F|/B\to1$ as well.

Fix a description and sample the $t$ pairs independently and uniformly from $F'$. For every fixed $\epsilon>0$ the fraction of assignments for which some $S,T\subseteq H$ have count differing from
$$
             t\, |F'\cap(S\times T)|/|F'|
$$
by more than $\epsilon t$ is at most $2\cdot4^h\exp(-2\epsilon^2 t)$ by Hoeffding's inequality. This is exponentially small on our scale. This comparison is applied to the upper bound before restricting the assignments to valid graphs. It requires no independence in the random graph itself. The estimate holds simultaneously for all subsets, so a finer ordering chosen from the assignment will cause no further counting cost.

Now $a^2+b^2\ge(1-o(1))r^2$ forces $a\sim r$ and $b=o(r)$ by $b\le a$ and $a+b\le r$. Moreover $\sum a_i^2\le a\max a_i$ forces one weak component $G$ of size $g\sim r$. Order its vertices by the chosen strong-component order, breaking ties arbitrarily. The set $F'$ differs from the strict upper triangle on $G$ in $o(B)$ places. Indeed the other weak components contribute $o(B)$ pairs, and the extra pairs within strong components total at most $(b^2+b)/2$. The coarsening error is also $o(B)$.

Consequently all but $o(\mu)$ paths have both endpoints in $G$, and the asserted subset estimate holds for the $t$ paths with $G$ in place of $U$. Taking one subset to be $G$ and the other to select all positive or all negative marginal errors gives the degree estimate on $G$. Direct arcs and exceptional paths cost only $O(r)+o(\mu)$ in total error.

In particular the sum over $G$ of absolute deviations of total degree from $2\mu/r$ is $o(\mu)$. The vertices of $H$ outside $G$ have total degree $o(\mu)$, and each other vertex has degree at most two. Since $\mu/r\to\infty$, thresholding changes $G$ by $o(r)$ vertices of total degree $o(\mu)$. Keep the order of the surviving vertices and append any new ones. This changes only $o(r^2)$ model pairs. At most $o(\mu)$ paths are lost, and at most $h$ new paths with internal vertex in $H$ need be counted. This gives all the conclusions for $U$, including the degree estimate by the same marginal argument.

Finally, in the unrestricted model §5 of the logarithmic count gives $r\sim 2n/\log n$ in probability. The conditional conclusions apply by taking subsequences, and $\mu\sim n$. The number of bidirected edges is $n-s+k-1=o(n)$, so restoring them changes the degree sums by $o(n)$ and affects only $o(n)$ path interiors. The threshold $\tfrac12\log n\sim\mu/r$ still changes $G$ by only $o(r)$ vertices with total degree $o(n)$, by the same argument (outside $H$ any promoted vertex must gain at least $\tfrac12\log n-2$). The limiting distribution follows by Riemann sums from the degree estimate and $2\mu/u\sim\log n$.
