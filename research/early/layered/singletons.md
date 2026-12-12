# The relative equivalent with singleton blocks

The relative estimate in the [layered partition proof](PROOF.md) extends to all $r_i\ge0$ with $d=\sum_i r_i\ge2$. In particular, **any two layered patterns obtained by permuting the same list of layer sizes have avoidance counts in ratio tending to one**, even if some layers are singletons.

Let $I=\{i:r_i>0\}$ and $p=|I|$. Use simplex variables $u_i$ just for $i\in I$, with $\sum_{i\in I}u_i=1$. Put
$$
 H(z,u)=\prod_{i\in I} E_{r_i}(zu_i)-1,\qquad
 h(u)=\prod_{i\in I}\frac{u_i^{r_i}}{r_i!},\qquad
 u_*=(r_i/d)_{i\in I},\qquad a=h(u_*),
 \qquad Q=-\frac{\nabla^2 h(u_*)}{da}.
$$
As before take derivatives in the first $p-1$ simplex coordinates, with determinant one in dimension zero. This time choose a common saddle for all the counts below,
$$
 \nabla_u H(R,u_R)=0,\quad u_R\to u_*,\qquad
 R H_z(R,u_R)=n,\qquad R\sim(n/(da))^{1/d}.
$$
Then the number of avoiders satisfies
$$
 \boxed{\displaystyle
 B_n\sim n!\, n^{p-1}\left(\frac R d\right)^{s-1}
      \frac{e^{H(R,u_R)}}{R^n}
      \frac{(2\pi/n)^{(p-1)/2}}{\sqrt{\det Q}\sqrt{2\pi d n}} .}     \tag{6}
$$
This expression is symmetric in the caps, since a coordinate permutation on the simplex preserves the coordinate measure and hence the Hessian determinant at a critical point. Almost all avoiders again avoid even when repeated group labels are permitted.

## Capped counts for prefixes

For $\max I\le j\le s$ let $F_{n,j}$ count the capped decompositions of §1 for the prefix of $j$ groups. There are $j-1$ distinct markers. Every zero-cap interval is empty, with the corresponding marker, if any, still present. Uniqueness by earliest completions holds as before. In particular $F_{n,s}\le B_n$. The exact formula becomes
$$
 F_{n,j}=(n-j+p)![z^{n-j+1}]\int_{\Delta_{p-1}} e^{H(z,u)} J_j(z,u)\,du .
$$
Here $J_j$ is a product over marker indices $i<j$. Its $i$th factor is $\prod_{k\in I}E_{r_k}(zu_k)$, with the factor at $k=i$ replaced by $(zu_i)^{r_i}/r_i!$ if $i\in I$. Indeed only the $p$ positive intervals can receive letters besides the markers. Their lengths sum to $n-j+1$, so the simplex integral has factorial denominator $(n-j+p)!$.

The proof of §2 applies with radius chosen for degree $n$ since the bounded shift $j-1$ contributes only a factor $e^{i(j-1)\theta}=1+o(1)$ on the local angular scale, besides $R^{j-1}$. At the saddle
$$
             J_j(R,u_R)\sim(aR^d)^{j-1}\sim(n/d)^{j-1}.
$$
Using $(n-j+p)!\sim n!n^{p-j}$ gives (6) for $F_{n,s}$ and also
$$
 F_{n,j}/F_{n,s}\sim(d/R)^{s-j},\qquad
 F_{n-1,j}/F_{n,j}=O(n^{-(1-1/d)}).                                \tag{7}
$$
The second estimate follows by the same differentiation as in (4).

## The windows with empty intervals

Apply the distinct-label greedy procedure of §3. Prefix lengths $j<\max I$ are negligible by (5), since the sum of the available caps is strictly smaller than $d$ (when it is zero there are no unmarked letters). The same estimate discards the exceptional multiplicities of §3 relative to $F_{n,s}$. For every remaining prefix all $p$ positive intervals have at least $cn$ unmarked letters each, whereas every zero-cap interval consists entirely of marked letters.

Use left and right windows of width $w$ only in the positive intervals, in unmarked order. Impose the two conditions of §4 between consecutive positive intervals, ignoring any zero-cap intervals between them. Also require each window to contain at least $2s$ distinct full labels, including the first left and last right windows. The same exposure argument gives $O(e^{-c'w})$ failure probability conditional on the eligible interval multiplicities in a capped word. The additional condition simply omits the disqualification by a neighboring interval.

Suppose the first successful width $W$ is finite and a marked label occurs more than $r_t$ times in the interior of a positive interval $t$. Use it for group $t$. We construct the other groups of the **entire** pattern, including any trailing singleton groups missing from the greedy prefix.

* For every positive interval strictly after $t$, use its left window for no part of this construction. For each positive interval at or before $t$, use its left window to complete the preceding positive group, if any, followed by all singleton groups between that group and the current one. In the first such window supply all leading singletons. To complete a preceding positive group choose one of the $2s$ available candidate labels, taking its capped occurrences in the preceding interior and one occurrence in the current window. Choose this last occurrence among the earliest available candidates so enough distinct labels remain later for the singleton groups. More explicitly, skip candidates with labels previously used. At most $s$ distinct candidates can be lost, and taking the earliest unused one leaves at least $s-1$ further distinct unused candidate labels in that window. Use them in order as needed.
* Symmetrically, reading from the end, use the right windows at or after $t$ to complete the later positive groups in reverse and to supply all intervening and trailing singletons. Avoid labels already chosen in either direction. The same count of unused candidates works, since fewer than $s$ other groups have been supplied at any choice.

All positions occur in the required order, since the windows and interiors are disjoint, and the candidates are unmarked. This contradicts genuine avoidance. Hence the interior cap holds for all positive intervals. This reasoning also covers a single positive interval, when only leading and trailing singleton groups are needed.

Now delete the excess in each positive interval exactly as in §4 and delete **all** letters in every zero-cap interval. The separating markers themselves are retained. The result with $k$ deletions is counted by $F_{n-k,j}$. Empty intervals supply only one extra reconstruction gap each, so the eligible gap count at finite width is still $O(W+1)$. The proof of §4, with (7) in place of (4), bounds the contribution with $k\ge1$ by $o(F_{n,j})$ for each such $j$, including infinite width. Zero deletions give at most $F_{n,j}$. Equation (7) makes every prefix $j<s$ negligible. This proves (6).
