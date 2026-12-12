# A reflected walk gives cutsets covered by few chains

Let $h_n(m,l)$ be the minimum width of a cutset in the Boolean lattice restricted to ranks $m$ through $l$, with $m\le l\le n-m$. The width is the largest antichain size. Use the notation of [the uniform threshold](PROOF.md). We show, for fixed $m$ and sufficiently large $n$,
$$
  h_n(m,l)=g_n(m,l)=\sum_{j\ge0}\Delta_n(m-jc)
       \quad (m\le l<n-m,\ c=l-m+1).
$$
Together with $g_n(m,n-m)=\Delta_{n-1}(m)$ this proves [Bajnok, Conjecture 3](https://arxiv.org/abs/1512.02978). It also proves Conjecture 1 except for the lower bound on $h_n(m,n-m)$. The upper bound below includes this endpoint. Every rank is an antichain, so the lower bounds follow from the uniform threshold.

For the construction suppose $2\le c\le m+1$ and $n>2m+c-1$. Read the membership bits of a set from left to right, starting at state zero. A 1 raises the state by one and a 0 lowers it by one, clamping after each step to $[0,c-1]$. Write $f(A)$ for the final state. This is nondecreasing under inclusion, since each update is nondecreasing in both state and bit.

Select all $A$ with $|A|=m+f(A)$. Along a chain from rank $m$ to rank $m+c-1$, the integer $|A|-m-f(A)$ starts nonpositive and ends nonnegative, increasing by at most one at each step. Hence the selected sets form a cutset.

For every $0\le j\le m$, let $U_i(j)$ comprise the sets of size $j+i$ with final state $i$, for $0\le i<c$. For $i<c-1$ we give a bijection from $U_i(j)$ to $U_{i+1}(j)$ adding a single element. In the walk of $A\in U_i(j)$, choose the last step satisfying either condition

* it starts at the top state $c-1$,
* it is a 0 at the bottom state 0.

Such a step exists. Otherwise all increments would be unclamped, giving $i=2(j+i)-n$ and thus $n=2j+i$, impossible. The chosen bit must be 0, since a 1 at the top would leave the next step starting there or the final state at the top. Change it to 1. Its new output is exactly one higher. The remaining original steps neither start at the top nor stay at the bottom on a 0. None ends at the top, since any such visit would either persist to the end or supply a later step starting there. Hence the unit difference persists to the end.

The inverse chooses the last step that starts at the bottom or is a 1 at the top, and changes it from 1 to 0. Such a step always exists by the starting state, and it must have bit 1 because the final state is positive. The same suffix argument with top and bottom exchanged shows the difference persists. After either operation the changed step meets the inverse rule, and no later step does, since the suffix has been shifted by one without clamping. This proves bijectivity.

Put $w_j=|U_0(j)|$, with $w_j=0$ for $j<0$. These bijections partition the selected family into $w_m$ chains. Since a walk never ends above its number of ones, counting all rank-$j$ sets by final state gives
$$
       \binom nj=\sum_{i=0}^{c-1}w_{j-i}\qquad(0\le j\le m).
$$
Subtracting the previous equation yields $w_j-w_{j-c}=\Delta_n(j)$ and hence the claimed count.

For $c=1$ use the whole rank. For $c>m+1$ use the cutset at $c=m+1$ since every longer chain contains a chain of the shorter type. If $m=0$ the empty set alone suffices.
