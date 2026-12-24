# A seven-vertex obstruction to the hereditary drift argument

Take the simple graph with vertices $0,\ldots,6$ and this ordered list of edges, each oriented from the smaller label to the larger solely for the transport calculation.
$$
 (01,02,03,05,15,16,24,34).
$$
It consists of a square and a triangle meeting at $0$, with a leaf at $1$.

Write $P$ for the half-lazy simple random walk. The table gives signed integral flows on the eight edges in the indicated order. In each row the divergence (outgoing minus incoming flow) equals $N(P_x-P_y)$, as a direct check shows. The sum of the absolute values is at most $N$. Pairing divergence with any 1-Lipschitz function therefore proves $W_1(P_x,P_y)\le 1$ for every edge.

| $xy$ | $N$ | Signed edge flow | Total absolute flow |
|---|---:|---|---:|
| 01 | 24 | 13, −3, −3, 1, 0, 4, 0, 0 | 24 |
| 02 | 8 | −1, 4, 0, −1, 0, 0, 1, 1 | 8 |
| 03 | 8 | −1, 0, 4, −1, 0, 0, 1, 1 | 8 |
| 05 | 8 | 1, −1, −1, 3, 0, 0, 0, 0 | 6 |
| 15 | 12 | −1, 0, 0, 0, 4, −2, 0, 0 | 7 |
| 16 | 6 | 1, 0, 0, 0, −1, 2, 0, 0 | 4 |
| 24 | 4 | 0, 0, 1, 0, 0, 0, 1, 0 | 2 |
| 34 | 4 | 0, 1, 0, 0, 0, 0, 0, 1 | 2 |

Now root at $6$ and orient edges by increasing distance from that root. The layers are
$$
 \{6\},\quad\{1\},\quad\{0,5\},\quad\{2,3\},\quad\{4\}.
$$
Let $p(v)$ count parents, and $c_Y(v)$ count children in $Y$. The set $Y=Q(V)=\{v:c_V(v)\ge p(v)\}$ is $\{6,1,0,2,3\}$. But $H(Y)=\{v\in Y:c_Y(v)>p(v)\}=\{6,0\}$. It omits $1$, the parent of $0$. In fact
$$
 (c_Y(1)-p(1))/\deg(1)=0,\qquad
 (c_Y(0)-p(0))/\deg(0)=1/4.
$$
Thus the hereditary drift lemma fails even on a set obtained by applying the weak threshold to the entire graph. The horizontal neighbor $5$ of $0$ is also a child of $1$. This explains why adjoining horizontal neighbors changes the putative inequality. The example concerns the auxiliary lemma only.
