# Undecidability under a square-root backlog promise

Research draft. This is a corollary of the [positive-service priority construction](PROOF.md) and its [empty-start, unit-service, one-period strengthening](EMPTY-START.md), not a different counter simulation.

**Corollary.** For the one-parameter family of the empty-start theorem, every input yields either bounded total queue length or total queue length $\Theta(\sqrt t)$ for all sufficiently large times $t$. Deciding which case occurs is undecidable. In particular every queue is $o(t)$ on these specified empty-start trajectories. No assertion is made for all initial conditions or about deciding rate stability itself.

## Inventory within one turn

Use the frame recursion of the main proof. In a turn with parameter $B$ and command $\Delta$, let $S_j$ be the sum of its four high and local queues just before deposits at offset $j$. For offsets $1\le j\le 2B$,
$$
S_j=B+(j\bmod 2)-\min(1-\Delta,j-1)+d_j,\qquad |d_j|\le1.
$$
Indeed, the turn starts from $B-1$ jobs before the deposits. Summing the recurrence cancels every high-bound transfer and leaves only external deposits minus high services. Ordinary deposits before offset $j$ number $2\lceil j/2\rceil$, with the actual number altered by $d_j$ due to one advancement or postponement. The small side at the initial turn serves one high job in each of frames $1,\ldots,2B-1$; the opposite side does so in frames $1,\ldots,1-\Delta$, by the turn lemma. Subtracting these services before frame $j$ gives the formula. Thus $S_j=B+O(1)$ uniformly, including $j=0$. The finite boot may be omitted in eventual bounds.

## Time spent simulating the program

Fix an input $N$ and consider a nonhalting computation. Let $c_k$ be the frame for the $k$th increment command to the third, step-counting pair after boot and input loading. Its turn parameter there is $5+k-1$. The next such command cannot occur before the next turn of this pair, so
$$
c_{k+1}-c_k\ge 2(5+k-1).
$$
For an upper bound, from an increment of the step pair the controller waits for a turn of the addressed program pair. It may wait a second turn of that pair for a test, and then waits for a turn of the step pair. This accounts for at most three turn intervals plus a constant number of transition frames, including a wait already under way. The two program registers are at most $N+k+1$ throughout this time, since each instruction changes at most one by one. The step pair is at most $k+1$. The turn lemma therefore gives
$$
c_{k+1}-c_k\le C(N+k+1)
$$
with a constant independent of $k,N$. In particular $c_k=\Theta(k^2)$ as $k\to\infty$ for fixed input $N$. Between $c_k$ and $c_{k+1}$, the third pair is in a turn with parameter $5+k-1$ or $5+k$; the other two pairs have parameter $O(N+k+1)$. The inventory formula bounds the total at all intervening frame boundaries above and below by constant multiples of $k$ for sufficiently large $k$.

There are only boundedly many jobs outside the counter queues, by the finite gate, lane and delay bounds in the main proof. Between consecutive frame boundaries the total changes by at most a fixed constant: jobs are conserved on internal routes, and only boundedly many services and external arrivals are possible in a fixed-size frame. The clock conversion scales time by four, maintains the coarse data queues up to bounded relay and clock inventory, and likewise changes the total by only a bounded amount between samples. Unit subdivision preserves job counts by identifying stages of the same job. Hence the nonhalting trajectory has total queue length $\Theta(\sqrt t)$ at all sufficiently large physical times. The halting trajectory stays bounded by the original proof, and a correct decision under this promise would decide the same universal halting problem. $\square$
