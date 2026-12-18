# An independent proof of the known sharp all-times multiple-covering rate

Let \(S\) be simple symmetric random walk on \(\mathbb Z\) from \(0\), \(L_n(x)=\#\{0\le j\le n:S_j=x\}\), and \(J_n=\min_{x:L_n(x)>0}L_n(x)\). Then
\[
 \boxed{\displaystyle\limsup_{n\to\infty}\frac{J_n}{\log\log n}
       =\frac1{\log 2}\quad\text{almost surely}.}
\tag{1}
\]
This is strictly larger than the companion constant \(1/(2\log 2)\) at successive returns to the origin. The mechanism is that a long, still-unfinished excursion can search for many records relative to a high new baseline, while the opposite side remains fixed.

**Scope and priority.** [Erdős–Révész 1987, §2.4 Problem 12](https://renyi.hu/~p_erdos/1987-26.pdf#page=4) asks for infinitely many multiple-cover times for each fixed multiplicity. [Tóth, *Multiple covering of the range of a random walk on Z*, Studia Sci. Math. Hungar. 31 (1996), 355–359](https://research-information.bris.ac.uk/en/publications/multiple-covering-of-the-range-of-a-random-walk-on-z/) already answered that qualitatively, as recorded in [Shi–Tóth, §4.1](https://arxiv.org/pdf/math/0006173#page=11). The exact unrestricted-time rate (1) is also prior: [Feng–Hao, *Exact Limsup Growth of Rarely Visited Sites for One-Dimensional Simple Random Walk*, Theorem 1.1 (September 2025)](https://arxiv.org/abs/2509.19809) proves the same statement. This manuscript is an independent proof and is not counted as a new theorem. The companion return-time restriction gives the distinct constant \(1/(2\log 2)\); no matching result for that specific restriction was identified.

## 1. Excursion estimates and the unrestricted upper bound

Use the companion *The sharp return-time rate for multiple covering of a random-walk range*, §§1–2. In its notation a root excursion has independent fair sign and absolute height \(H\) with \(\mathbb P(H\ge h)=1/h\). Given \(H=h\), its positive-side upcrossing process \(Z\) is geometric-offspring critical Galton–Watson from \(Z_0=1\), with \(Z_{h-1}>0=Z_h\); local time at \(x\ge1\) is \(Z_{x-1}+Z_x\), using reflection for the negative sign. As proved there, conditionally on \(H=h\ge C R^3\) an excursion covers every site from \(R+1\) to \(h\) at least \(R\) times with probability at least \(c2^{-R}\); call this a good excursion at level \(R\). Also the top-site local-time tail conditionally on any \(h\) is at most \(4\,2^{-R}\). Uniqueness of each current extreme’s completed record excursion holds eventually because only finitely many strict records ever tie; the number of strict records up to \(m\) root excursions is \(O(\log m)\) on both sides. These facts include the full signs-and-heights conditioning of the top-site tail as in the companion.

We will also need an **easy** positive excursion. Given \(H=h\ge C R^3\), the probability of covering all sites in
\[
 [R+1,B],\qquad B=h-1-R,
\tag{2}
\]
at least \(R\) times is bounded below by an absolute \(c'>0\). To verify this, apply the same two-window argument of the companion §1, but impose \(Z_{h-1}=1\). In the reversed \(q\)-window from 1, use the same event as in the forward window from 1: after \(R\) steps the population is in \([2R,4R]\), then stays \(\ge\lceil R/2\rceil\) through \(J=\lceil C_0R^3\rceil\), and the endpoint is \(\le U=100(J+R)\). Both windows have probability bounded below. The splice density is \(2^{-1}p_b(x,y)/(x\mathbb P(H=h))\) with \(b=h-1-2J\), uniformly bounded below for \(b\ge4U\) exactly as there. The middle small-population bound uses \(p_{h-1-j}(z,1)\le z/(h-j)^2\), so summing over \(z<\lceil R/2\rceil\) and over middle \(j\) costs \(O(R^2/J)\), which may be made smaller than the window bound. The surviving high populations are \(Z_\ell\ge\lceil R/2\rceil\) for \(R\le\ell\le h-1-R\), proving (2). The last \(R+1\) sites are not required.

For the upper bound in (1), at any time strictly inside a positive (respectively negative) root excursion, the current negative (respectively positive) extreme is exactly that of the completed excursions. Eventually it is untied. At a root return use either side. Thus \(J_n\ge R\) implies *some one* of the current completed record excursions has top local time at least \(R\). If there are \(m\) completed excursions and \(e^{2^k}\le m\le e^{2^{k+1}}\), there are altogether at most \(C 2^{k+1}\) pertinent records, eventually almost surely in the signs-and-heights environment, including the ones already current at the left endpoint. Given that environment, apply the bound \(4\,2^{-R}\) to each one, and use \(R=\lceil(1+\epsilon)k\rceil\). The resulting probabilities sum over \(k\). Conditional Borel–Cantelli and \(\log_2\log m\ge k\) prove the upper constant \(1\) in base-two units. The companion shows \(\log\log \tau_m=\log\log m+O(1)\) for the \(m\)-th return \(\tau_m\); this compares all intermediate times by \(\tau_m\le n<\tau_{m+1}\).

## 2. Searching one side within a long excursion

Fix \(0<\epsilon<1\). For the main block index \(j\), write \(N_j=(j!)^2\), \(N=N_j\), and \(R=R_j=\lfloor(1-\epsilon)\log_2 j\rfloor\). Let \(A\in[2N,3N]\) be an integer and \(B=A-1-R\). A fresh walk from \(B\) has, with probability \(1-o(1)\) uniformly in \(A\), a return to \(B\) among its first \(\lfloor\sqrt N\rfloor\) excursions from \(B\) such that it has not hit \(0\), its positive relative maximum is \(>A-B\), and every site strictly above \(B\) that it has visited up to that return has been visited at least \(R\) times.

Here is a direct high-probability proof. Use independent full excursions of the fresh walk relative to \(B\). The probability any of the first \(\lfloor\sqrt N\rfloor\) hits original \(0\) is at most \(\sqrt N/(2B)=o(1)\). Partition the beginning into successive inner blocks of \(q_i=(i!)^2\) excursions and use indices \(\lceil j/8\rceil\le i\le\lfloor j/4\rfloor\). They fit in the prescribed horizon because \(\sum_{i\le j/4}q_i\ll j!=\sqrt N\). Uniformly for the selected \(i\), with total failure probability \(O(1/j)\), every excursion before inner block \(i\) has relative height \(<q_i\): a union bound gives \(O(i^{-2})\) per \(i\). Likewise with total failure probability \(o(1)\), before each selected inner block there have been at least \(R\) positive relative excursions of height \(\ge R\), by the binomial mean \((\sum_{\ell<i}q_\ell)/(2R)\) and Chernoff. All positive sites up to relative height \(R\) are then covered.

In a selected inner block, require exactly one excursion of height \(\ge q_i\), and require it positive and good at level \(R\). By §1 its probability is at least
\[
 q_i\frac{c2^{-R}}{2q_i}(1-1/q_i)^{q_i-1}\ \ge c_1 2^{-R}
\]
for all large \(j\), since all selected \(q_i\gg R^3\). These internal block events are independent and there are order \(j\) of them; since \(j2^{-R}\to\infty\), at least one occurs with probability \(1-o(1)\). Subtract the earlier failure probabilities without any conditioning on the internal events. At that block’s last return to \(B\), its positive good excursion dominates all earlier positive heights, covers the sites above relative \(R\), and reaches relative \(q_i>A-B\). Earlier excursions supplied the rest. This proves the assertion, using full fresh excursions for probability calculations and only the event that they finish before hitting original \(0\) for the application.

## 3. The three-excursion lower construction

Now partition the original full root excursions into independent successive main blocks of sizes \(N_j\); let \(M_j=\sum_{i\le j}N_i\). Almost surely, eventually all root excursions before block \(j\) have height \(<N_j\), by the summable \(O(j^{-2})\) union bound. Also each of the two signs has at least \(R_j\) earlier excursions of height \(\ge R_j\), by the same binomial argument. Thus before block \(j\) all sites with \(|x|\le R_j\) are already covered \(R_j\) times, including \(0\).

In block \(j\), require exactly three root excursions of height \(\ge N\). In increasing order require:
1. a negative good excursion at level \(R\), of height \(\ge N\);
2. a positive easy excursion of height \(A\in[2N,3N]\), covering (2);
3. a positive excursion that hits \(B=A-1-R\) and, after first hitting \(B\), makes the successful fresh search of §2 before returning to original \(0\).

The first two requirements have probabilities at least \(c_2 2^{-R}/N\) and \(c_3/N\) in a nominated excursion. Given the second height \(A\), the third has probability at least \(c_4/N\), uniformly: the chance of positive sign and reaching \(B\) is \(1/(2B)\), after which the fresh search has success probability \(1-o(1)\) by the strong Markov property and §2. All three necessarily have height \(\ge N\) for large \(j\). For any choice of the three positions require all other excursions to have height \(<N\). By independence of full root excursions, then by disjointness of the choices of positions, the block probability is at least
\[
 \binom N3\,\frac{c_2c_3c_4\,2^{-R}}{N^3}(1-1/N)^{N-3}
      \ \ge c_5 2^{-R}.
\]
The third event is measurable using just that full root excursion: if it returns to original \(0\) too soon, it fails. The main block events are independent (the baseline \(B\) is chosen strictly within the block). Their probabilities sum to infinity. They therefore occur infinitely often, simultaneously with the almost-sure eventually good old history.

At the successful internal return to \(B\) during the third excursion, all negative visited sites are covered by the first excursion and the preceding low-site coverage, since the third excursion is still positive and all other old negative heights are \(<N\). Every positive visited site up to \(B\) is covered by the second excursion and the preceding low-site coverage. Every positive visited site above \(B\) is covered by the fresh search, which reaches beyond \(A\), the previous positive maximum. Thus \(J_n\ge R_j\) at this random time \(n\) in block \(j\). Here \(n\le\tau_{M_j}\), and \(\log\log\tau_{M_j}=\log\log M_j+O(1)\sim\log j\). Letting \(\epsilon\downarrow0\) gives the lower bound in (1), completing the proof.