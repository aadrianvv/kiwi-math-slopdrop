# Increasing strictly positive empire merger rates can destroy hegemony

Research draft, 18 December 2026.

**Theorem.** There is a fixed periodic tessellation of the plane by simple polygons, and two geometry-dependent rate functions \(\lambda_1\le\lambda_2\) that are **strictly positive whenever two empires have a positive-length common boundary**, such that:
- under \(\lambda_1\), almost surely there is an infinite-area empire by a deterministic finite time;
- under \(\lambda_2\), almost surely every empire has finite area at every finite time.

The same initial tessellation is used for both rates. A uniform shift over a period cell gives statistical translation invariance. This is a counterexample to the rate-monotonicity implication (4) suspected to fail in [Aldous–Ong–Zhou, *Empires and percolation*, §2 and §2.1](https://www.stat.berkeley.edu/~aldous/Papers/me123.pdf#page=4) (also [arXiv:0911.0601](https://arxiv.org/abs/0911.0601)). Their §1 assumes positivity for adjacent regions: the proof below meets that assumption, without frozen interfaces. We use a periodic two-shape tiling, not the unmarked unit square tiling. Their stronger sufficient refinement assumption (5) is not contradicted, and the constant-rate-one conjecture is not settled here. Focused searches for the literal implication (4), faster rates and hegemony, including the EulerSolve public catalogue, did not locate a previous rigorous resolution; this is not priority certification.

## 1. Tessellation and rates

Choose irrational \(0<\alpha<1\). Divide the plane into macro squares of side \(s=\sqrt{1+\alpha}\). In each macro square the lower-left corner square of side \(a=\sqrt\alpha\) is one initial tile, and the complementary L-shaped region is the other. Call the latter the **frame** (area 1) and the former the **poison tile** (area \(\alpha\)); both are simple polygons. Two frames in nearest-neighbor macro squares share boundary length \(\ell=s-a>0\), in either axis direction. No other two frames share a nontrivial boundary. Each frame meets its own poison tile on two segments of length \(a\); select one such segment per macro square for analysis only, not as an input to the rates.

Every finite empire has area \(n+\alpha m\), where \(n,m\) are the numbers of original frames and poison tiles. This decomposition is unique. Thus it is **safe** (no poison tiles) exactly when its area is an integer, and **polluted** otherwise. In particular a safe empire of area 1 is exactly one original frame. The type needs no retained history, since area is a geometric descriptor. Polluted status is permanent under further merger. For arbitrary polygonal regions not arising from the tiling one can use the same integer-area definition; only reachable states matter.

For finite empires write \(L=L(A,B)\) for shared boundary length, \(P(A)\) for perimeter, and
\[
 r(A,B)=\max\{1,\lceil \max(\operatorname{diam} A,\operatorname{diam} B)/s\rceil\}.
\]
Choose constants \(K,\varepsilon>0\) later. The slower rate is
\[
 \lambda_1(A,B)=
 \begin{cases}
    L,& A,B\text{ both safe},\\
    \varepsilon\, L\, e^{-K r(A,B)^2}/(1+\max(P(A),P(B))),&\text{otherwise}.
 \end{cases}
\]
The faster rate is \(\lambda_2=\lambda_1+M L\) if one side is a single safe frame and the other is polluted, and \(\lambda_2=\lambda_1\) otherwise. The case \(L=0\) means zero rate. All stated rates are geometric, symmetric in the two regions, and strictly positive when \(L>0\).

## 2. A graphical construction, including finite-volume convergence

Use the locally finite graph of initial tiles, one edge per original shared boundary segment of positive length (several edges between one pair are allowed), whose length is \(\ell_e\). Any current boundary between two tile unions consists of their original crossing segments and has length the sum of those \(\ell_e\). Maintain open edges and connect tiles into their open components. Each tile carries a bit indicating polluted status; initially only the poison tiles have bit 1. Use the following independent clocks:
- A base rate-\(\ell_e\) clock on each frame–frame interface, opening it when both endpoints are safe. Redundant openings within one safe empire do not affect components.
- For every initial interface \(e\) and integer \(r\ge1\), a slow marked clock of rate \(\varepsilon \ell_e e^{-Kr^2}\). Accept its opening when the endpoints are in distinct finite empires with at least one polluted, the current \(r(A,B)\) equals its mark, and an independent uniform agrees with the thinning factor \(1/(1+\max(P(A),P(B)))\). Set the pollution bit on every tile in the new union to one.
- In the faster construction only, a rate-\(M\ell_e\) clock on each interface, opening it when one endpoint is an original frame that still forms a single safe empire and the other endpoint is polluted. Its new pollution bit can be set just on the singleton as all the other bits are already one.

These rules give exactly the merger rates while empires are finite; the conventions continue the graphs beyond any infinite safe cluster without being needed to prescribe merger rates between infinite regions. Singleton status is local (no incident open edge), and the safe-fast and extra-fast rules use only a bounded neighborhood. A slow update of mark \(r\) can inspect a ball of radius \(C(r+1)\) in macro lattice units about its interface. Search the open components of the two endpoints within the ball, treating connection to its outer boundary as a rejection. Choose the buffer constant so every component capable of having \(r(A,B)=r\) lies in its interior; reaching the boundary certifies a larger diameter. If both components are found inside, their geometry and all bits to be updated are local. Thus no knowledge of a distant component is needed. Pointwise conservation of the bits follows from the updates: each newly polluted component contains a poison tile, and a safe-to-polluted transition labels the whole previously safe component.

Here is one standard direct way to justify the unbounded-mark construction. Assign each event a deterministic finite inspection/update box of the indicated radius, of tile cardinality \(O((r+1)^2)\) for a slow mark, and constant for either fast clock. For any fixed tile, the sum over events whose boxes contain it of their rates times their box cardinalities is bounded by a common finite constant \(C_*\). Indeed there are \(O((r+1)^2)\) potential interface centers per \(r\) and the weight decays as \(e^{-Kr^2}\); fast clocks have a constant bound for every fixed \(M\). Any backward dependency starting with a tile at time \(T\) proceeds through time-decreasing event boxes, querying only tiles in each box. The expected number of length-\(k\) time-ordered chains is at most \((C_*T)^k/k!\) by Poisson factorial moments and the weighted box bound. The argument also covers the edge bits by adjoining the bounded set of edges incident to each tile. For each queried tile there are almost surely only finitely many relevant candidate clock events in bounded time, since the unweighted rate sum is also finite. Thus the backward history is finitely branching and has no infinite chain, hence is finite. This gives consistency, measurability and local convergence from finite boxes with the same clocks, by eventual containment of each finite backward history. Exact finite-state merger rates follow by summing the rates over segments on the current interface.

## 3. The slower process is hegemonic at a finite time

In the slower process open a *comparison* bond between each nearest pair of macro squares if their frame–frame base clock rings by a deterministic time \(T\), regardless of safe status. These independent bonds have failure probability \(e^{-\ell T}\). Independently put a **rain ball** of macro radius \(C(r+1)\) at every slow mark of index \(r\) occurring by \(T\), accepted or not, with \(C\) a fixed sufficiently large geometric constant. Any frame that loses safe status by \(T\) lies in one of these balls: at its first pollution the previously safe component is connected to the slow interface and has diameter at most \(sr\). In this slower process pollution of a safe frame occurs only at a slow accepted mark. Thus a comparison open edge between two macro sites outside all the rain balls is accepted (or the endpoints are already connected) at its first base ring. Its two endpoints, never polluted through \(T\), are both safe at that ring.

It suffices to make the comparison bond graph with ball-covered sites removed percolate. A Peierls bound needs no independence for its site mask. For a fixed self-avoiding dual circuit \(\mathcal C\) of \(k\) edges, if all \(k\) primal bonds it crosses are unusable then
\[
  k\le N_{\rm closed}(\mathcal C)+\sum_{\text{rain balls }B} w_B(\mathcal C).
\]
Here \(N_{\rm closed}\) counts failed independent base bonds, and \(w_B\) counts circuit bonds with at least one endpoint in \(B\). For mark \(r\), \(w_B\le C_1(r+1)^2\), and only \(C_2 k(r+1)^2\) potential initial interface centers can have positive \(w_B\). The constants include the finite number of interface types per macro cell and the bounded lengths \(\ell_e\). For \(\theta>0\), Poisson exponential moments and Markov's inequality give
\[
 \mathbb P(\text{all circuit bonds unusable})
 \le \exp\!\left(
   -\theta k+
   k(e^\theta-1)e^{-\ell T}
   + C_3 k\varepsilon T
      \sum_{r\ge1} (r+1)^2 e^{-Kr^2}
                (e^{\theta C_1(r+1)^2}-1)\right).
\]
The base failures and rain clocks are independent. Choose \(\theta\) sufficiently large, then \(K\) so the displayed series is finite, then \(T<\infty\) large, and finally \(\varepsilon>0\) sufficiently small (holding all former choices fixed). The last two exponential contributions can be made at most \(k\). With \(\theta\) large, the sum of these bounds over all dual circuits enclosing the origin is less than one: there are at most \(C_4 k^2 3^k\) at length \(k\). The standard dual boundary argument for a finite component of the origin applies also to an isolated removed site by keeping it as a vertex with no usable incident bonds. Thus with positive probability the origin is in an infinite usable component, and by translation ergodicity there is such a component almost surely. All its edges imply connectivity of safe frames by time \(T\), proving hegemonic behavior at finite time. The slow radii may be unbounded, but their full sum was controlled in the displayed estimate.

## 4. The faster process is not hegemonic, at any time

### Safe empires are confined

Work at the same \(K,\varepsilon\) as already chosen. Fix \(M\) large and put \(t_M=M^{-1/2}\). For each macro vertex \(v\), consider the incidence of its frame to the selected private segment with its original poison tile, and let \(J_v\) be the first extra-fast clock there. Independently across \(v\), \(J_v\sim\operatorname{Exp}(Ma)\), and these clocks are independent of base clocks. Put \(v\) in \(W_M\) if either some frame–frame base clock incident to \(v\) rang by \(t_M\), or \(J_v>t_M\). This is a one-dependent site field with probability at most
\[
                        q_M=4\ell M^{-1/2}+e^{-a\sqrt M}\longrightarrow0 .
\]

If \(v\notin W_M\), its frame cannot have grown safely by \(t_M\), since every safe merger of a singleton uses an incident base clock. At the ring \(J_v\le t_M\), either it is already polluted or it is still a single safe frame. In the latter case the adjacent empire across its private segment is polluted: the original poison tile remains in that empire and cannot be merged with the frame without polluting the frame. Thus the private clock necessarily pollutes \(v\) if that has not happened already. It follows that all safe empires at times at least \(t_M\) are subsets of \(W_M\). At times before \(t_M\), every safe empire with at least two frames is also in \(W_M\), since each of its original frames first left singleton status along an incident base ring.

For a prescribed self-avoiding macro path of \(k\) sites, at least \(\lceil k/2\rceil\) sites of one checkerboard color have disjoint sets of defining clocks. Hence the path has chance at most \(q_M^{\lceil k/2\rceil}\) to be in \(W_M\). With at most \(4\cdot3^{k-1}\) paths from a given root, any fixed \(M\) with \(3\sqrt{q_M}<1\) makes all components of \(W_M\) finite almost surely. Every safe empire is therefore finite simultaneously at all times.

### Polluted empires never explode

We use [Aldous–Ong–Zhou's Proposition 1(ii) perimeter-drift mechanism](https://www.stat.berkeley.edu/~aldous/Papers/me123.pdf#page=4) on the polluted roots only; the full faster model also has the safe–safe rule, so that proposition is not applied to all empires. First restrict the model to any finite set of macro cells, ignoring edges to the exterior. Follow the empire \(A_t\) of one original poison tile. It is always polluted. Perimeter is subadditive on unions, so the increase in \(P(A_t)\) when gaining a neighbor \(B\) is at most \(P(B)\). The total instantaneous positive drift bound from slow rates is at most
\[
    \sum_B \varepsilon L(A_t,B)\frac{P(B)}
                                    {1+\max(P(A_t),P(B))}
        \le \varepsilon P(A_t).
\]
The extra-fast rates attach only single frames of a fixed perimeter \(P_0\), so their drift bound is at most \(M P_0 P(A_t)\). There is no safe-fast term for a polluted empire. Summed interface lengths are at most \(P(A_t)\), even in a finite domain. Gronwall gives
\[
             \mathbb E P(A_t)\le P(\text{original poison tile})\,e^{(\varepsilon+M P_0)t}
\]
uniformly over finite volumes. For finite unions the planar isoperimetric inequality bounds area by a constant times squared perimeter. Thus for each fixed \(t\) the finite-volume probability that this rooted empire contains \(N\) or more tiles is \(O_t(N^{-1/2})\), since each tile has area at least \(\min(1,\alpha)>0\).

In the graphical limit, if a root belongs to a component with arbitrarily many tiles, every finite connected witness around it persists in all sufficiently large finite volumes by the local clock convergence in §2. Taking the preceding probability bound to the limit and then \(N\to\infty\) shows that an original poison tile is in no infinite empire at any deterministic finite time, almost surely. Countably many poison tiles and positive integer times suffice: rooted connectivity only increases, and every polluted empire contains some poison tile. This proves that the faster model is non-hegemonic at all finite times, completing the strict-positive counterexample.
