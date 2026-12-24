# Two independent stationary matchings can form one Hamiltonian double ray

Research draft, 19 December 2026. **Exact scope:** affirmative answer to Omer Angel's [Question 4 at Warwick (May 2015), printed p. 2](https://warwick.ac.uk/fac/sci/maths/research/events/2014-15/nonsymposium/random/Openprobs.pdf#page=2). The question permits different laws for the two independent translation-invariant matchings of $\mathbb Z$. In fact one can take the first to be the uniform nearest-neighbor matching, while the second works simultaneously with *both* nearest-neighbor matchings. Their union is a single double ray containing every integer. The separate uniform noncrossing conjecture below Question 4 is **not** addressed. The matching constructed here has crossing arcs; compare the at-most-one theorem of [Curien, Kozma, Sidoravicius and Tournier, *Uniqueness of the infinite noodle*, 2019](https://numdam.org/item/10.4171/aihpd/70.pdf) for the uniform planar pair and [Borga, Gwynne and Park, 2023](https://arxiv.org/abs/2212.00534) for the different half-plane model.

## 1. A three-block splice preserving two traversals

On an even interval $I=[a,a+2m-1]\cap\mathbb Z$, call the nearest-neighbor matching pairing $a$ with $a+1$ the aligned matching $A_I$. Let $B_I$ consist of the other nearest-neighbor matching's edges that lie wholly in $I$, leaving the two interval endpoints unmatched. We recursively build a perfect matching $L_I$ with a distinguished edge, called its port, satisfying:

1. $A_I\cup L_I$ is one alternating Hamiltonian cycle, viewing a doubled edge as a two-cycle.
2. $B_I\cup L_I$ is one alternating Hamiltonian path from the left to the right endpoint of $I$, and its first edge is the port.

For a two-point interval, take its sole edge for $L_I$ and for the port. Now let $I$ be the union of three consecutive child intervals $I_1,I_2,I_3$ of equal even length with these properties. Write their ports as $\{e_i,o_i\}$, where $e_i$ is the left endpoint of the corresponding child. Delete the three ports and insert
\[
 e_1 o_2,\qquad e_2 o_3,\qquad e_3 o_1.
\tag{1}
\]
Declare $e_1o_2$ to be the new port. This is again a perfect matching. In the aligned system, each child's opened cycle is a path from $o_i$ to $e_i$ containing the whole child. The three new edges therefore join the three paths into one alternating cycle. In the offset system, the opened child path consists of the singleton $e_i$ and a path from $o_i$ to the rightmost vertex of $I_i$. There is an offset nearest-neighbor edge from the rightmost vertex of $I_i$ to $e_{i+1}$ for $i=1,2$. Hence the parent path starts at $e_1$, takes the new port to $o_2$, traverses the remainder of child 2 to $e_3$, takes the new edge to $o_1$, traverses the remainder of child 1 to $e_2$, and takes the last new edge to $o_3$, traversing the remainder of child 3 to the right endpoint. This proves both properties.

It follows that, in either system, deleting *just the parent's port* preserves a path through every vertex except possibly the leftmost vertex: in the aligned system it preserves all vertices, and in the offset system it removes just the leftmost singleton from the long path.

## 2. A stationary perfect matching on the whole line

Let $N_k=2\cdot3^k$. Use a compatible random sequence of residues $U_k\pmod{N_k}$, each uniform, with $U_{k+1}=U_k\pmod{N_k}$. For example take $U_0$ uniform in $\{0,1\}$ and, for $k\ge0$, add $N_kD_k$ with independent uniform ternary digits $D_k$ to select the next representative. The level-$k$ partition has consecutive intervals of length $N_k$ with left endpoints congruent to $U_k$; every level-$k+1$ interval comprises three level-$k$ children. All left endpoints have the same parity.

On every level-$k$ block use the construction of Section 1, starting with the two-point level. The level-$k+1$ matching differs from the level-$k$ matching only at current port endpoints. For each fixed integer $x$, the probability of being such an endpoint at level $k$ is $2/N_k$, by uniform residues and the deterministic within-block port positions. These probabilities are summable. By Borel–Cantelli, simultaneously for every $x$ its partner stabilizes. Mutuality of partners at each level persists in the limit, giving a perfect matching $L$. Common translation adds a fixed integer to all the compatible residues, preserving their law and commuting with the construction. Thus $L$ is translation-invariant.

After the next merge, no edge of a level-$k$ block other than its designated port ever disappears: every deleted edge at a strictly coarser scale is a port joining two different children of that coarser block, so its endpoints cannot both lie in the given finer block. Consequently each level-$k$ interval permanently retains its long aligned path through every vertex and its long offset path through every vertex except the left endpoint. For any fixed finite interval $J$, the probability it straddles a level-$k$ boundary or contains a level-$k$ left endpoint is at most $(|J|+1)/N_k$. By Borel–Cantelli and countability, every finite interval eventually lies within one block, avoiding its left endpoint. The same realization of $L$ therefore forms a connected graph with either of the two infinite nearest-neighbor matchings on $\mathbb Z$.

In each case the colored union is an infinite connected 2-regular multigraph, hence a single doubly infinite path; an edge doubled between the matchings would already be a separate two-vertex component, so in the limit there are none. Sampling the nearest-neighbor phase independently, with equal probability of its two values, produces the requested independent translation-invariant pair.

## 3. Edge-length law and the necessity of an infinite crossing count

The port at level $k$ has length $3^k$: its right endpoint has offset $d_0=1$ initially, and the first edge in (1) gives $d_{k+1}=N_k+d_k$. At the merge to level $k+1$, both non-port new edges in (1) also have absolute length $3^{k+1}$; their length differences are $N_k+d_k$ and $2N_k-d_k$, respectively. Both are permanent. Every limiting edge was retained at some such merge, because all ports are deleted at the next level. There are exactly two permanent edges created per level-$k$ block for $k\ge1$, so uniformity of the shift gives
\[
 \Pr\bigl(|L(0)|=3^k\bigr)=\frac{2}{3^k}\quad(k=1,2,\ldots).
\tag{2}
\]
In particular all edge-length moments of order below one are finite, whereas the first moment diverges.

In fact for *any* affirmative example with independent stationary matchings, at least one of the two matchings must almost surely have infinitely many edges crossing each fixed cut between consecutive integers. For a matching $M$, let $C_M(j)$ count edges $\{u,v\}$ with $u\le j<v$. Finiteness of this count is independent of $j$, because moving by a single vertex changes the count by exactly one when finite. Conditional on finiteness, its parity is a fair bit by translation invariance and this parity flip. Suppose both matchings had positive probability of finite crossing count. Conditional on the intersection of those events, the matchings remain independent and jointly stationary; the two parities are independent fair bits. If the union has exactly one double ray, its two ends must be on opposite sides of the cut eventually. Indeed, finite cut crossings imply each end is eventually on one side and hence tends to the corresponding signed infinity, since distinct vertices in a bounded interval are finite. If both ended on the right, the unique double ray would have a finite smallest vertex; this is impossible with positive probability by stationarity (the integer law of its minimum on that event would be translation-invariant). Similarly both cannot end on the left. Finite cycle components cross the cut evenly, while the unique double ray with opposite ends crosses oddly, so the sum of the two crossing counts must be odd. This contradicts independent fair parities. The argument counts shared edges with multiplicity, consistently with the alternating-component convention.

Finally, stationarity gives $\mathbb E C_M(0)=\tfrac12\mathbb E|M(0)|$ by summing over edge lengths (an edge of length $\ell$ crosses $\ell$ integer cuts). Hence at least one infinite first moment is necessary. Formula (2) attains this moment threshold with only one heavy-tailed marginal.
