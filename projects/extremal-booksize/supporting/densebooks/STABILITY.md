# Stability at the scale of the fractional class

Use the notation of the [profile theorem](../../p7g-high-density.md). Suppose $r\to\infty$, $n\ge r^8$, and $w$ stays in a compact subinterval of $(0,1)$. Assume that
$$
 b=1-2h+d^3 w(1-w)(3+w)+o(d^3).
$$
Then after $o(d^2 n^2)$ edge edits, the graph consists of a balanced complete $r$-partite core and one independent set $Z$ of mass $wd+o(d)$, joined by a bipartite graph. In the complement $H$, writing $D_i$ for the final core classes, the crossing edges satisfy
$$
 \int_Z \sum_{i=1}^r
   \left|\,|N_H(x)\cap D_i|-(1-w)d^2\right|\,dx=o(d^2).
$$
These conclusions use a smaller edit scale than the total crossing edge mass in the complement, which is asymptotic to $w(1-w)d^2$ in one direction.

## 1. Sizes of the exceptional clusters

Pass to an arbitrary subsequence on which $w\to w_0\in(0,1)$. The proof through (8) applies unchanged. With $P$ and $\lambda_i$ as in §4, equality to leading order forces
$$
 j+\sum_i\lambda_i^2=w^2+o(1),\qquad
 2j+\sum_i P(\lambda_i^2)=P(w^2)+o(1),\qquad Q=o(d^2).
$$
Indeed $P$ is strictly increasing, and the sum of concavity gaps tends to zero by the bound in (8). Then (6) gives the assertion on $Q$.

There is one cluster $Z$ of mass $(w+o(1))d$. Among the others, the sum of the truncated $\lambda_i$ below $1/2$ and the sum of the deficits $1-\lambda_i$ above $1/2$ are both $o(1)$, and exactly $-j$ of these other clusters are above $1/2$. Here is a proof. Two $\lambda_i$ bounded away from both ends would incur a positive fixed cost in the two-variable concavity step. Choose the most interior one, denoting its truncated size by $z$, with a dummy zero if none. All remaining sizes approach the endpoints uniformly. The sum of
$$
 P(\lambda_i^2)-2\lambda_i^2=\lambda_i(1-\lambda_i)(3+\lambda_i)
$$
is bounded. Hence the remaining small sizes have bounded sum, and their squares sum to $o(1)$. The remaining large sizes have bounded total square deficit $T=\sum(1-\lambda_i^2)$. Their $P$-values sum to twice their count plus $o(1)$ since $P'(1-)=0$. Write $k$ for that count plus $j$. We obtain
$$
 k+z^2-T=w^2+o(1),\qquad
 2k+P(z^2)+\sum_{\rm small} P(\lambda_i^2)=P(w^2)+o(1).
$$
Since $2k+P(z^2)=P(k+z^2)$, strict monotonicity gives $T=o(1)$ and the small sum tends to zero. Consequently $k=0$ eventually and $z=w+o(1)$. The total error of truncating sizes was $o(1)$ in the rescaled measure, as in §4.

In particular, writing $Y_0$ for the union of the $-j$ large clusters, $|X\setminus(Y_0\cup Z)|=o(d)$. These remaining vertices have total degree mass $o(d^2)$ since $\int |e|=O(d^3)$. In $H[Y]$ the cluster edits of §4 cost $o(d^2)$ in original units. The rescaled degrees $q$ therefore differ by $o(1)$ in $L^1(\nu)$ from the cluster sizes. In particular
$$
 \int_{Y_0}|1-q_x|\,d\nu=o(1),\quad
 \int_Z|q_x-w|\,d\nu=o(1).
$$
Since $|N(x)\cap C|=d(1-q_x)+O(d^{3/2})$ on $Y$ and $|Y|=O(d/\epsilon)$, the edges from $Y_0$ to $C$ have mass $o(d^2)$.

## 2. Distribution of the crossing edges

Write $r_i(x)=|N(x)\cap C_i|$ for $x\in Z$ and $N_i=\int_Z r_i(x)\,dx$. The total $\sum_i N_i=(w(1-w)+o(1))d^2$. Equality in the calculation giving (8) implies
$$
 \int_X e_x\,dx=(w(1-w^2)+o(1))d^3 .
$$
Indeed (7) gives the lower bound. For the upper bound integrate over nonedges inside $C$ as in §3, using $\int_Y(1-q_x)^2d\nu=w(1-w)^2+o(1)$.

We claim
$$
 \int_Z \sum_i |s_i e_x-s_i r_i(x)-N_i|\,dx=o(d^3).                 \tag{9}
$$
Integrate (2) over $y\in C_i\setminus N(x)$. Its upper bound is at most $s_i e_x$ up to errors of total $O(d^4)$ after summing and integrating on $Z$, since $e_x>0$ there. Its left side includes common neighbors in $C_i$, giving $s_i r_i(x)$ up to $r_i(x)^2$. These errors total $O(d^{3/2}\sum_i N_i)=o(d^3)$ by (4). It also includes common neighbors in $Z$, giving $N_i$ before excluding missing pairs inside $Z$ and the omitted $y\in N(x)$. The missing pairs have mass $o(d^2)$ and cost at most $O(d)$ per unit mass in the sum because every vertex of $Z$ has degree $O(d)$. The omitted $y$ cost at most $\int_C |N(y)\cap Z|^2dy=o(d^3)$ as in (7). Thus the integrated negative part of the expression in (9) is $o(d^3)$.

The signed integral is at most $o(d^3)$ as well. Indeed $\int_Z e\le\int_X e$, and
$$
 \sum_i (s_i+|Z|) N_i
   =(1+w+o(1))d\sum_i N_i
   =(w(1-w^2)+o(1))d^3 .
$$
This proves (9) and also gives $\int_Z e=(w(1-w^2)+o(1))d^3$.

Integrating first over $Z$ in (9) gives
$$
 \sum_i \left| s_i\int_Z e-(s_i+|Z|)N_i\right|=o(d^3),
 \qquad
 \sum_i |N_i-w(1-w)d^2 s_i|=o(d^2).
$$
The second estimate uses $s_i/d\to1$ uniformly. On the other hand, summing inside (9), using $\int_Z|\sum_i r_i(x)-(1-w)d|dx=o(d^2)$, gives
$$
 \int_Z|e_x-(1-w^2)d^2|dx=o(d^3).
$$
Substituting these two approximations back into (9) and dividing by $s_i\asymp d$ gives the asserted crossing estimate for the original core classes.

## 3. Balancing the classes

The edges from each $C_i$ outside itself have mass $N_i$ up to errors with total absolute sum $o(d^2)$, by the estimates for $Q$, $Y_0$ and the remaining vertices. Hence
$$
 \sum_i|s_i(h-s_i)-N_i|=o(d^2),
 \qquad
 \sum_i |s_i-(d-wd^2)|=o(d).
$$
The second assertion uses $h=d-w^2d^2$ and the estimates on $N_i$. There are $r+j$ core classes and $-j$ further large clusters in $Y_0$. Their sizes together deviate in absolute sum by $o(d)$ from the target $(1-|Z|)/r$, since $|j|=O(1/\epsilon)$ and the total size error for the $Y_0$ clusters relative to $d$ is $o(d)$.

Make $Z$ and the $Y_0$ clusters cliques of the complement and delete complement edges between distinct core classes, including the $Y_0$ clusters in this convention. The cost is $o(d^2)$ by the preceding estimates. The remaining vertices, of total mass $o(d)$, can be reassigned along with $o(d)$ mass from the existing classes to make the core balanced up to rounding. The rounding error is $O(r/n)=o(d)$. The cost is $o(d^2)$ since removing incidences on any set of mass $o(d)$ costs $o(d^2)$ in the original complement by the $L^1$ estimate on $e$, and each new clique has mass $O(d)$. The crossing estimate remains true, as the $-j$ additional classes originally cost $o(d^2)$ there in both actual and target mass, and these last moves change the integrated counts by $o(d^2)$. This completes the proof.
