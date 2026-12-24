# A sharp-order mixed-count obstruction to the triangular-table route
Research note, 17 December 2026. This is a route obstruction for the unrestricted integer Erdős–Turán conjecture, not a disproof or proof of the conjecture.

[Asaka Astronage, A thin asymptotic basis with sublogarithmic representation function, Hexagon:2612.00888v1](https://hexagonmath.org/pdf/2612.00888v1), Proposition 4.4, constructs a complete uniformly bounded self-basis \(U\) of \(V=(\mathbb F_p^2)^{16}\) against an arbitrary old set \(D\) of size \(\le C_0p^{16}\), with \(r_{D,U}\ll_{C_0}\log p/\log\log p\). It uses \(U=G^{-1}T(F)\) from the triangular parabola tables of Lemma 2.2. A constant replacement **with the same arbitrary \(D\) and same family of \(U\)** would, following §§5–6, give an actual integer counterexample to the unboundedness conjecture. The result below shows that replacement cannot work even if the table is chosen nonrandomly or with full knowledge of \(D\).

**Theorem.** Fix \(d\ge1\), \(C_0>0\) and \(0<\theta<1\). For every sufficiently large prime \(p\) there is \(D\subseteq V=(\mathbb F_p^2)^d\) with \(|D|\le C_0 p^d\) such that for every \(G\in\mathrm{GL}(V)\), every nonempty slope list \(s_0\subseteq\mathbb F_p^\times\) of size at most three, and every triangular table \(F\), the set \(U=G^{-1}T(F)\) satisfies
\[
          \max_{v\in V} r_{D,U}(v)\ \ge\
                       \left\lfloor\frac{\theta\log p}{\log\log p}\right\rfloor.
\]
Precisely \(T(F)\) consists of all words in \(d\) planes for which, at each accepted prefix \(q\), the next plane belongs to \(\{(x,\alpha x^2+F(q)):x\in\mathbb F_p,\ \alpha\in s_0\}\). No assumption that the slope list yields a self-basis is needed for this obstruction. The same conclusion holds if the slope list may vary over prefixes while remaining nonempty of size \(\le3\), and for any predeclared family of sets of sizes between \(c_1p^d\) and \(c_2p^d\) with logarithmic size \(O(p^{d-1}\log p)\).

## 1. Number of candidate tables

A table's shift at a prefix not already accepted cannot affect its output. At level \(i\) the accepted prefix count is at most \((3p)^i\), and at least \(p^i\) because there are at least \(p\) child choices at each accepted prefix. Given the current prefix set, there are at most \(p^{O((3p)^i)}\) distinct assignments for the next plane, even if the slope list may vary at each prefix. Thus the logarithm of the number of resulting sets is \(O_d(p^{d-1}\log p)\) by multiplying bounds on the branching counts at each depth. Allowing \(\mathrm{GL}(V)\) still gives this bound: the number of matrices is at most \(p^{4d^2}\). Each set has size between \(p^d\) and \((3p)^d\).

## 2. Uniform random old set against a fixed candidate

Write \(N=p^{2d}\). Choose \(D\) by independent inclusion with probability \(\rho=c p^{-d}\), where \(0<c<\min(1,C_0/4)\). Its size exceeds \(C_0p^d\) with probability at most \(c/C_0<1/4\). Fix \(U\) of size \(s\asymp p^d\) as above. Let \(k=\lfloor\theta\log p/\log\log p\rfloor\). Use an event for each index \((v,E)\) with \(E\) a \(k\)-subset of \(v-U\): the event \(E\subseteq D\). Avoiding all events is precisely \(\max_v r_{D,U}(v)<k\). Their expected total is
\[
        \mu=N\binom{s}{k}\rho^k\ \ge\ \frac{N(s\rho)^k}{2k!}
\]
for large \(p\), since \(k^2/s\to0\).

Put \(R(t)=|U\cap(U+t)|\). Then \(R(t)\le s\) and \(\sum_tR(t)=s^2\), whence \(\sum_tR(t)^\ell\le s^{\ell+1}\) for every integer \(\ell\ge1\). For pairs of different event indices with \(|E\cap E'|=\ell\), the expected number of paired successes is bounded by
\[
 \Delta_\ell\le
 N\rho^{2k-\ell}\sum_t\binom{R(t)}{\ell}\binom{s-\ell}{k-\ell}^{\!2}
 \ \le\
 \frac{N s^{2k-\ell+1}\rho^{2k-\ell}}
      {\ell!((k-\ell)!)^2}.
\]
Indeed there are \(N\) ordered pairs of target translates with given difference \(t\), choose their common \(\ell\) events' elements in the intersection, then choose remaining elements in each separately. This only overcounts pairs when their exact intersection is prescribed. The term \(\ell=k\) includes repeated subsets from distinct translates. It follows that for \(\Delta=\sum_{\ell=1}^k\Delta_\ell\),
\[
    \frac{\Delta}{\mu^2}\le \frac{4s}{N}
          \sum_{\ell=1}^k\frac{(k!)^2}{\ell!((k-\ell)!)^2}(s\rho)^{-\ell}
      \le \frac{4s}{N} k!(1+(s\rho)^{-1})^k.
\]
The last inequality uses
\((k!)^2/(\ell!((k-\ell)!)^2)=k!\binom{k}{\ell}/(k-\ell)!\).
Similarly \(1/\mu\le (2s/N) k!(1+(s\rho)^{-1})^k\).

The standard [Janson no-event bound](https://arxiv.org/pdf/1406.1248#page=2) is \(\exp(-\mu^2/[2(\mu+\Delta)])\) with \(\Delta\) the sum over distinct ordered dependent indices. To avoid any duplicate-set convention, append one private independent Bernoulli variable of mean \(1/2\) to each event's required subset. The resulting subsets are distinct; the original no-event probability is at most the new no-event probability; the new \(\mu\) and \(\Delta\) become \(\mu/2\) and at most \(\Delta/4\). Thus, with an absolute constant loss, the failure probability is at most
\[
           \exp\!\left(-\,\frac{N}{C s\,k!(1+(s\rho)^{-1})^k}\right).
\]
Since \(s\rho\) is bounded above and below by fixed positive constants and \(k!\,(1+(s\rho)^{-1})^k\le p^{\theta+o(1)}\), the exponent is at least \(p^{d-\theta-o(1)}\). This beats the logarithm \(O_d(p^{d-1}\log p)\) of the whole triangular family. The simultaneous-success probability is \(1-o(1)\); combined with the size bound this gives the desired \(D\). The proof for the abstract family with that entropy bound is exactly the same.

## 3. What remains

This lower bound of order \(\log p/\log\log p\) matches the order of Astronage's d=16 upper bound for arbitrary \(D\) in this family. It does not constrain \(U\) ranging over *all* finite cyclic or finite-field bases. Also the random \(D\) here need not have bounded self-representation; actual old sets in a proposed bounded integer construction would have that additional property after modular reduction, up to the bounded number of ordinary lift sums/representatives. The missing unrestricted gate is either a larger candidate family of \(U\) with genuinely less predictable packing, or a uniform mixed-cap construction for the **structured old sets** generated by a controlled simultaneous stage invariant. The upper-bound proof does not supply either.
