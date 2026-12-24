# Exponentially many periods at one chip total, with bounded degree

**Research draft.** For a fixed graph, how large can the *number* of attainable periods be after [stabilization](../../results/graphs-and-algorithms/r119-chip-firing-maximum-periods/PROOF.md)? This question is an extension of [Ji, Li and Wang, §5](https://arxiv.org/abs/2407.15889v3). The construction here uses only the parallel update rule. Boolean gates and binary counting are standard. The proposed contribution is a bounded-degree realization with the following simultaneous properties.

**Theorem.** For each integer $b\ge2$ there is a strongly connected oriented simple graph on $O(b)$ vertices with maximum total degree bounded by an absolute constant, on which **every** period
$$
4b,\ 8b,\ 12b,\ \ldots,\ 4b\cdot 2^b
$$
is attainable at **each** sufficiently large fixed total of chips. The primitive balance vector has entries one and two only. In particular, even dividing all these periods by the minimum period at high chip counts leaves exponentially many distinct answers.

The growth order for the number of periods on bounded-degree graphs is sharp on the exponential scale. On $v$ vertices the [normalization bound](../../results/graphs-and-algorithms/r119-chip-firing-maximum-periods/PROOF.md) is $\binom{2|E|+v}{v}=2^{O(v)}$ for bounded degree. It bounds every period and therefore their number. The large periods in this construction come from the dynamics even though the balance equations have tiny primitive solutions.

The [timer variant](PROOF.md) improves the progression to every even period up to an exponential bound. For earlier uses of Boolean gates and computation in chip-firing see [Bitar and Goles](https://doi.org/10.1016/0304-3975(92)90316-8), [Goles and Margenstern](https://doi.org/10.1016/S0304-3975(95)00242-1) and the historical account in [Jiang](https://arxiv.org/abs/1003.0943). [Ndoundam, Tchuente and Tadonki](https://arxiv.org/abs/1007.0381) give intervals of even periods for a related sink-reversal process on hypercubes. Their cube has exponentially many vertices in its dimension.

## 1. Two alternating layers

Consider a synchronous Boolean map on a layer $A$, factored through a layer $B$ of auxiliary bits. Each gate of $B$ takes a threshold of bits in $A$, then each gate of $A$ takes a threshold of bits in $B$. Each gate has a positive number of distinct inputs and a threshold $1\le l_i\le a_i$ where $a_i$ is its number of inputs. All input and output degrees are bounded by a constant. Assume there is a periodic trajectory $x(k)$ of least period $L$ in $A$ with at least one coordinate constant along the trajectory. Write $y(k)$ for the corresponding output of $B$, so the second set of gates takes $y(k)$ to $x(k+1)$.

Use three identical copies, with the outputs from $B$ of copy $j$ going to $A$ of copy $j+1$ cyclically. This prevents opposite arcs on the same pair. We use the same trajectory in all three copies. On the gate vertices prescribe the following paired firing indicators for all integers $k$.

| Layer | Times | Indicators in order |
|---|---|---|
| $A$ | $2k,2k+1$ | $x_i(k),1-x_i(k)$ |
| $B$ | $2k+1,2k+2$ | $y_i(k),1-y_i(k)$ |

Choose a constant integer $u\ge2$ larger than all gate input and output degrees. Give each gate $u$ incoming arcs from vertices that always fire and increase its total outdegree to $d_i=a_i+2u$ by sending extra arcs to such vertices. We specify this wiring below.

At the first time of its pair let gate $i$ hold
$$
d_i-l_i+z_i
$$
chips, where $z_i$ is the number of its inputs that fired one step earlier. These are precisely the inputs determining the prescribed first bit $q_i$. At this first time its incoming gates fire the complementary bits. At the second time its chip count is therefore
$$
d_i-l_i+u+a_i-d_i q_i.
$$
This is nonnegative, and reaches threshold precisely when $q_i=0$. Thus the gate fires once in its pair. The next update gives $d_i-l_i+z_i'$ where $z_i'$ is the next first-bit input sum, since $d_i=a_i+2u$. These formulas define periodic nonnegative chip counts at all integer times and verify every gate update.

## 2. Closing the graph

Let $N$ be the number of gates per copy. Add a group of $uN$ support vertices for each copy. Each vertex of its group sends one arc to a gate of that copy, arranged to give each gate its $u$ incoming arcs. Join **all** support vertices in one directed cycle, giving each a second outgoing arc.

If gate $i$ has $o_i$ outgoing gate arcs, it needs $v_i=a_i+2u-o_i>0$ outgoing support arcs. These sum to $2uN$ per copy since $\sum a_i=\sum o_i$ there. Direct these arcs to the support group of the **next** copy. List their targets cyclically twice through the $uN$ vertices, using consecutive positions for each gate. As $v_i\le3u\le uN$ for $N\ge3$, no target repeats at a gate. This realizes a simple orientation with each support vertex receiving exactly two gate arcs. It is strongly connected because each gate both receives from and sends to the directed support cycle.

In $2L$ steps each gate fires $L$ times and each support vertex is to fire $2L$ times. The support vertices each receive $2L$ chips from the cycle and $2L$ from gates, balancing their $4L$ expenditures. Choose their initial counts large enough to keep them at or above two throughout these steps. The state returns after $2L$ steps. The constant coordinate in $A$ has alternating firings, so any period must be even. Reading the first bits of $A$ at even times shows that half any period is a period of $x$. Hence the least period is exactly $2L$. Any surplus chips may be placed at one support vertex. Division of the firing counts by $L$ gives the asserted primitive vector.

## 3. A linear size family with many cycle lengths

Take $b$ cells in a row. Cell $i$ stores one bit of a fixed integer $K\in[0,2^b-1]$, one bit of an integer $X$, and a finite head state. The lowest bits are in the leftmost cell. At the start of a sweep the head is at the left endpoint, moving right, with a carry bit and an equality flag both set to one.

* In a rightward step read the current bit of $X$ and compare its **old** value with the bit of $K$, clearing the equality flag on disagreement. Add the carry to that old bit, write the resulting bit and pass the new carry and flag to the next cell. At the right endpoint instead change to the leftward state in the same cell, keeping the final flag.
* In a leftward step, if the flag is set, erase the current bit of $X$ to zero. Otherwise leave it unchanged. Move left with the same flag, except at the left endpoint where the initial rightward head state is restored in place.

Each sweep lasts exactly $2b$ steps. It replaces $X$ by zero if $X=K$, and by $X+1$ if $X<K$. Starting from zero, the least period is $2b(K+1)$ because the head returns to its starting position and direction only at sweep boundaries, and all $K+1$ boundary values are distinct. The graph of this computation is independent of $K$.

For completeness this local update has the required two-layer realization. Use one bit for each possible state of each cell, with exactly one bit set there. Each next state depends only on the present states of that cell and its neighbors. This follows directly from the two rules, since a moving head enters a cell with data computed at the departing cell. Assign arbitrary outputs on invalid neighborhoods. For each neighborhood pattern use one AND gate in $B$ on its indicated state bits, then OR the appropriate patterns in $A$ to compute each new state bit. To allow for a bit with no producing pattern, give it an input from an AND of two distinct states of the same cell, which is always false. Include a separate fixed bit copied through the two layers for the even-period test. All gates are positive thresholds, and there are boundedly many gates and wires per cell since the alphabet and neighborhood size are constant. The number of gates is $O(b)$.

Applying Sections 1–2 and taking the maximum required starting total over the finitely many $K$ proves the simultaneous assertion. No universality or complexity assumption about chip-firing is used.
