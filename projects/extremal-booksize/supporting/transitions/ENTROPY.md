# A larger sample and Euler's number

We give a refinement of [the five-pair argument](../../p7b-transitions.md#4-five-pairs-and-an-entropy-bound). Write $e=\exp(1)$. For $1\ll f\ll n$ we obtain
$$
 \gamma(n,f)=\Omega\left(\min\left\{
   \frac{n}{\sqrt{f\log\log n}},\,
   (n/f)^{(2e-1)/(e-1)}
 \right\}\right).
$$
For each $\delta>0$ one may remove $\log\log n$ by reducing the exponent $(2e-1)/(e-1)$ by $\delta$. Similarly for the [bipartite induced matching problem](../../p7b-transitions.md#5-a-consequence-for-dense-bipartite-induced-matchings) we get
$$
                       M=\Omega(N^{1+1/e}r^{1-1/e})
$$
when $r\ge C\log\log N$ for an absolute $C$.

## Entropy inequality

Use $2k+1$ pairs for an integer $k\ge4$. In the book application take $D=n^2/(20f)$, $B\le\sqrt{D/(8k)}$, and use only rectangles with at least $D$ assigned pairs. In the induced matching application use $r\ge 4k$. As before select a rectangle or matching with probability proportional to its assigned count $t$. **Inside this choice** sample an ordered tuple of $2k+1$ assigned pairs uniformly among those for which all off-diagonal pairs $X_iY_j$, $i\ne j$, are missing.

Indeed given up to $2k$ other pairs, at least $t/2$ choices for a new pair remain. Each previous pair precludes at most $2B^2$ choices in the rectangle case by the two degree bounds, and one in the matching case. In particular these tuples exist. Conditional on the selected rectangle or matching and all other sampled pairs, any remaining pair has probability at most $2/t$ at each point, by uniform sampling of valid tuples. Thus any endpoint has conditional entropy at least $\log(D/B)-\log 2$ or $\log r-\log 2$, respectively, by the degree bound. Unconditionally, the size-biased choice and disjointness of the assigned sets give each pair point probabilities $O(1/n^2)$ or $O(1/N^2)$.

Use the same entropy subtraction and $m,s$ as in the two applications of the five-pair proof, respectively $\log(D/B)$ and $\log r$ per variable. The preceding bounds give (8)–(9) of that proof for all distinct indices in the off-diagonal bound, with constants **independent of** $k$. The pairs are exchangeable. Average the rank function with its copy reversing the two sides, retaining submodularity and these bounds.

For $i+j\le 2k+1$ let $d_{i,j}$ be $2m$ minus the resulting rank on $i$ first endpoints and $j$ second endpoints with all indices distinct. Thus $d$ is symmetric, and convex in each index separately by submodularity. Also
$$
  d_{1,0}=m+O(1),\qquad d_{1,1}\ge m-s-O(1),\qquad
  d_{i,j}\ge d_{i+1,j}+d_{i,j+1}-O(i+j+1)                        \tag{10}
$$
where the last inequality requires $i+j\le2k$. Indeed adjoin both endpoints of a fresh pair. The enlarged rank is at least $2m-O(i+j+1)$ by (9) adding the original variables one at a time to the fresh pair. The upper bound from submodularity proves (10).

Write $a_i=d_{i,0}$ and $u_i=d_{i,i-1}$. Then
$$
       a_2\le s+O(1),\qquad u_2\ge m-2s-O(1)
$$
by (10) at $(1,0)$ and convexity at $(1,1)$.

## Backward estimate

Begin at $\lambda_k=3/(k+2)$. At $(k,k)$, (10) and convexity give
$$
    2u_{k+1}-O(k)\le d_{k,k}\le (u_k+u_{k+1})/2,\qquad
    u_{k+1}\ge u_k+2(u_k-a_k)/(k-1).
$$
Hence $u_k-\lambda_k a_k\le O(k)$.

For $i=k-1,\ldots,2$ write $l=\lambda_{i+1}$. Whenever $i>2$ and $l>2/(i-2)$ take the shorter update $\lambda_i=l/(1+l)$. Indeed $u_{i+1}\ge u_i+2(u_i-d_{i,1})/(i-2)$ by convexity. Since $a_{i+1}\le a_i-d_{i,1}+O(i)$ by (10), this gives
$$
 u_{i+1}-l a_{i+1}\ge (1+l)u_i-l a_i
    +\left(l-\frac2{i-2}\right)(d_{i,1}-u_i)-O(il)
 \ge (1+l)(u_i-\lambda_i a_i)-O(1).
$$
Here $d_{i,1}\ge u_i-O(i)$ by (9), and $l=O(1/i)$ as checked below.

Otherwise take the ordinary update
$$
       \lambda_i=\frac{2+l}{i+1+l}.
$$
Convexity of $d_{i,j}$ as $j$ runs from $0$ to $i+1$ implies
$$
 u_{i+1}-u_i-l(a_i-d_{i,1})\ge
         \frac{2+l}{i-1}(u_i-a_i).
$$
Indeed write $A$ for the average of the first $i-1$ increments and $P$ for the first increment. For $i=2$ we have $A=P$ and both last increments are at least $A$. For $i>2$ each of the last two increments is at least the average of increments two through $i-1$, namely $A+(A-P)/(i-2)$. We have $A\ge P$ and $l\le 2/(i-2)$ in this case. Thus their sum plus $lP$ is at least $(2+l)A$.

Using $a_{i+1}\le a_i-d_{i,1}+O(i)$ from (10) gives
$$
 u_{i+1}-l a_{i+1}\ge
   \frac{i+1+l}{i-1}(u_i-\lambda_i a_i)-O(1).
$$

All updates keep $0\le\lambda_i<1$ and $\lambda_i\le 3/i$ by induction. Once an ordinary update occurs, all subsequent ones are ordinary. Indeed if $i>3$, then $l\le2/(i-2)$ implies $(2+l)/(i+1+l)\le 2/(i-3)$ by substitution. All steps with $i\le h=\lfloor k/2\rfloor$ are ordinary since the shorter update decreases the coefficient, starting at $3/(k+2)$.

The terminal cost and errors at indices above $h$ therefore contribute $O(k)$ at index $h+1$. From there the ordinary estimates reduce this to $O(1)$ at index two and add only $O(1)$ total error, since
$\prod_{i=2}^{j-1}(i-1)/(i+1)=2/(j(j-1))$. This proves $u_2\le\lambda_2 a_2+O(1)$, hence
$$
                     m\le (2+\lambda_2)s+O(1).                    \tag{11}
$$

To see the limiting constant, put $b_i=\sum_{j=i}^\infty(j-i+1)/j!$. Then $b_2=1$, $b_3=3-e$, and $b_i=(i+2)b_{i+1}-i b_{i+2}$ by subtraction of the series. Consequently $\lambda_i^*=1-(i-1)b_{i+1}/b_i$ satisfies the ordinary backwards recurrence. These values lie in $[0,1]$ since $b_{i+1}\le b_i/(i+1)$. The recurrence map has derivative at most $1/i$, so
$$
             |2+\lambda_2-e|\le 1/h! .
$$

## Substitution

Taking $k=\lceil 4\log\log n\rceil$ makes the effect of this error bounded in (11), since $|s|=O(\log n)$ in the book application. With $m=\log B-\log(n/f)+O(1)$ and $s=\log B-2\log(n/f)+O(1)$, this gives the bound with $\log\log n$ whenever $B\le \sqrt{D/(8k)}$, and otherwise it holds directly.

For fixed large $k$ the same argument gives the exponent arbitrarily close to $(2e-1)/(e-1)$ with constants depending on $k$. In the induced matching case substitute $m=\log(N/r)$, $s=\log(M/(Nr))$ and take $k=\lceil4\log\log N\rceil$. This proves the stated missing-pair bound.

One can replace the factor $\log\log n$ in the first display by $\log\log n/\log\log\log n$, with the corresponding improvement in the threshold on $r$ using $N$. Indeed choose $k=\lceil 3\log\log n/\log\log\log n\rceil$ or its counterpart for $N$. Stirling's formula gives $\log(\lfloor k/2\rfloor!)=(3/2+o(1))\log\log n$, so (11) still has bounded error after replacing the coefficient by $e$.
