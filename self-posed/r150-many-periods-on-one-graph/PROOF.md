# A timer for every even period up to an exponential bound

The [two-layer construction](spectrum.md) turns a local synchronous system of least period $L$ into a parallel chip-firing orbit of least period $2L$. Here is a single local system on $b$ cells, with fixed alphabet and radius one, whose least periods include every integer from $1$ to $12\cdot 2^{b-1}-7$. Only the initial state varies. In particular we can attain **every even period up to $2^{b+1}$** on one strongly connected simple oriented graph of bounded degree with $O(b)$ vertices, at each chip total above $2|E|$.

## Local rule

Number the cells $0,\dots,b-1$ from the root downward. The next cell down is the child. Fix a depth $0\le h<b$. Each cell has two permanent data fields, a digit $a\in\{0,1,2,3,4\}$ and a type. Cells above depth $h$ are internal and all others are leaves. These fields form part of the state and are copied at each step.

Each cell also has a control state. Initially the root is in $C(a)$ for its own digit and all others are idle. A leaf signals completion in state $C(0)$ and an internal cell signals completion in state $D$. An internal cell issues a start signal in states $C(0)$ and $S$. All signals are read from the old state. Apply the following rules simultaneously.

* An idle cell seeing a start signal from its parent enters $C(a)$ for its own digit.
* In $C(j)$ for $j>0$, decrement $j$ by one.
* An internal cell in $C(0)$ enters $W_1$. In $W_1$ it waits for its child to signal completion and then enters $S$. In $S$ it enters $W_2$. In $W_2$ it waits for its child to signal completion and then enters $D$.
* A cell signaling completion becomes idle, except that the root returns to $C(a)$.

In all other cases hold the state fixed. Cells below depth $h$ stay idle because leaves never issue start signals.

## Counting steps

A call starts in $C(a)$ with all descendants idle and ends with the update that processes the completion signal. A leaf takes $1+a$ steps. An internal cell spends $a$ steps counting down, starts its child twice, and spends one last step processing its own completion signal. Each start takes one step. The parent leaves the corresponding waiting state on the same update that returns its child to idle. Inductively all descendants are idle again at the end of each call. If the child takes $t$ steps, the parent therefore takes
$$
2t+3+a.
$$
The root's initial control state occurs once per call, so the call duration is the least period, including for a leaf of digit zero.

At depth $h=0$ the attainable durations are $1,\ldots,5$. If child durations fill the integer interval $[m,M]$, the parent durations fill $[2m+3,2M+7]$ since consecutive child durations give overlapping intervals as the parent digit varies. Thus for depth $h$ the interval is
$$
[4\cdot 2^h-3,\;12\cdot 2^h-7].
$$
Its upper endpoint exceeds or equals the next lower endpoint by $4(2^h-1)$. Taking the union over all allowed depths proves the assertion for the local system. [timer_check.py](timer_check.py) replays the synchronous rule for all depths and active digits on five cells.

## Chip counts and parity

Use the one-hot state encoding and constant coordinate of [spectrum.md](spectrum.md). All choices of digits and depth use the same graph. Normalize each resulting orbit as in the [stabilization proof](../../results/graphs-and-algorithms/r119-chip-firing-maximum-periods/PROOF.md). Its total is now at most $2|E|$, and adding arbitrary surplus to any always-firing support vertex preserves the least period.

Conversely, above $2|E|$ every periodic orbit has an always-firing vertex by the same bound. Its firing counts are an integer multiple of the primitive balance vector, with entries one on gates and two on support vertices. The largest count equals the period, so the period is even. This proves that the displayed construction realizes **all** periods permitted by parity throughout the stated range.

## Bounded bandwidth

The wiring in the two-layer construction can even be chosen so that all edges have bounded length in one ordering of the vertices. Group vertices from all three copies by cell, with the fixed bit at the first cell, and put $u$ support vertices next to each gate within its cell. Order gates identically in all copies. In the support list of the next copy divide the targets into consecutive blocks of sizes between $3u$ and $6u$ (merge a short remainder with the last block). List each block **twice** before moving on to the next one and allocate targets in this list consecutively in gate order. No gate receives a duplicate target since it takes at most $3u$ slots and equal entries are at least $3u$ positions apart.

For any prefix of the gate order, the sum of the excesses $v_i-2u=a_i-o_i$ is bounded independently of $b$. Indeed, identify the three copies and compute this difference in the original two-layer network. It counts net arcs crossing the prefix cut. Each cell has bounded size and wires reach at most one neighboring cell. Thus the cumulative target allocation stays within bounded distance of the allocation of exactly $2u$ slots per gate. Each extra arc reaches a cell at bounded distance. Finally run the directed support cycle through the even cells in increasing order and then the odd cells in decreasing order, visiting all support vertices in each. Consecutive cells on the cycle differ by at most two, also at closure. This proves bounded bandwidth of the underlying undirected graph.
