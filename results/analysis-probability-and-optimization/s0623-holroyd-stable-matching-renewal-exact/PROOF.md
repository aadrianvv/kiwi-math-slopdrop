# Exact partner-distance law for equal-colour stable matching on a renewal line

Research proof, 19 December 2026.

Let the Palm configuration on the line be the doubly infinite sequence of points with a point at zero and independent positive atomless gaps of common law \(F\). Give the points independent uniform colours in \(\{1,\ldots,q\}\), where \(q\ge2\) is fixed. Two points may match exactly when their colours differ, and every point prefers nearer compatible partners. Write \(X\) for the distance from zero to its stable partner, initially allowing infinity, and let \(S_m\) be a sum of \(m\) independent \(F\)-gaps. Then
\[
 \Pr(X>t)
   =\exp\left[-2(1-1/q)\sum_{\substack{m\ge1\\m\ {\rm odd}}}
                       \frac{\Pr(S_m\le t)}m\right] .                 \tag{1}
\]
In particular the matching is almost surely perfect. If the gap mean \(\mu<\infty\), then
\[
                  \Pr(X>t)\sim
                     \left(\frac{e^{-\gamma}\mu}{2t}\right)^{1-1/q}.  \tag{2}
\]
For a Poisson process of total intensity \(\lambda\), (1) is the explicit finite-distance formula
\[
              \Pr(X>t)=\exp\left[-(1-1/q)
                     \int_0^t \frac{1-e^{-2\lambda u}}u\,du\right].    \tag{3}
\]
There is also a finite-bridge law: with the two end colours specified and different in an interval of \(m\) gaps, the conditional probability, given its total length, that its two end points would match when the cutoff reaches the entire interval length is exactly \(1/m\) for odd \(m\), and zero for even \(m\).

This gives an exact equal-colour one-dimensional answer to the distance-tail clause of [Amir–Angel–Holroyd, arXiv §8, “Stable matchings” (2016 preprint, 2021 journal)](https://arxiv.org/pdf/1605.06485#page=38), including non-Poisson renewal inputs and the sharp Poisson exponent for every \(q\). [Holroyd–Pemantle–Peres–Schramm, Theorems 2, 5 and 6 (2009)](https://www.numdam.org/item/AIHPB_2009__45_1_266_0.pdf#page=4) already give the two-colour one-dimensional \(O(t^{-1/2})\) upper bound and infinite half-moment, and the one-colour \(O(t^{-1})\) upper bound and infinite mean; no exact two-colour law or equal-\(q\) generalization was found in the focused search. Unmarked renewal preservation and related scalar transforms for hierarchical triple mergers were already developed by [Faggionato–Roberto–Toninelli, Lemma 2.5 and §§2.2, 5 (2014)](https://arxiv.org/pdf/1112.4630#page=8). Here the marked matrix, the coincidence of its two eigenlimits and the colour-dependent exponent are essential. This is a companion to the [asymmetric nonperfect theorem](../s0579-holroyd-martin-peres-asymmetric-stable-matching-on-line/PROOF.md); it does not address unequal probabilities in Holroyd–Martin–Peres Open Problem (iii), or their high-dimensional tail question.

## 1. Cutoff matching and interval kernels

Process compatible edges in increasing length, accepting an edge when both endpoints are free. The cutoff at \(t\) processes edges of length strictly less than \(t\). This is well-defined almost surely also for bounded gap laws. All distances on distinct edges are distinct, since their gap sums differ in at least one independent atomless gap. The renewal sequence is locally finite. There is no infinite chain of edges of decreasing lengths with consecutive edges incident: for a bound \(H\) on their lengths, choose, for each possible limiting length \(\ell\in[0,H]\), a gap-support point \(a>0\) not belonging to \(\{\ell/j:j\ge1\}\). A sufficiently small interval about \(a\) and a sufficiently small rational-ended open interval \(I\) about \(\ell\) have the property that no sum of gaps from the first interval with total length \(\le H\) lies in \(I\). Indeed the gaps in that interval have a positive lower bound, so only finitely many multiples of \(a\) need be avoided. A sufficiently long run of such gaps therefore has a cut through its middle across which there is no edge of length in \(I\) and at most \(H\); an edge of length at most \(H\) crossing the cut would lie entirely in the run. There are almost surely infinitely many such runs in both directions for every one of the countably many rational bands with this property, by independence in disjoint runs. The eventual part of a putative descending chain lies in one of these bands and is trapped between two of its cuts. Local finiteness then contradicts strict descent. It suffices to do this for integer \(H\). Thus every edge has a finite dependency exploration of shorter incident edges by local finiteness and König's lemma. It also follows that increasing-length acceptance gives the unique cutoff matching with no blocking compatible edge of length \(<t\), and its limit is the unique stable matching.

There is exact cutting at a survivor. An edge straddling a still-free point \(z\) has at least one endpoint compatible with \(z\), since the edge endpoints have distinct colours. The shorter edge to \(z\) makes that crossing impossible. Conversely, if \(z\) survives in the two restricted cutoff matchings on its sides, their union is the full cutoff matching: any potential blocking edge crossing \(z\) would give a shorter such edge to \(z\) in one of the sides. Iterating this one-cut argument glues any finite number of pieces at surviving boundaries. In particular left and right half-line survival probabilities multiply. Write \(p(t)\) for the common one-sided survival probability, so that \(\Pr(X>t)=p(t)^2\); partner lengths have no finite atoms. At any finite cutoff \(t\), \(p(t)>0\) and an infinite half-line has infinitely many survivors: a sufficiently long monochromatic run with gaps bounded below by some \(a>0\) makes the points well inside it immune to every compatible edge of length \(<t\). Such runs have positive probability and occur infinitely often in disjoint blocks.

On a segment of \(m\ge1\) gaps with its two end colours fixed to \(i,j\), let \(A_{ij}(m,t)\) mean that at cutoff \(t\) both endpoints survive and all interior points are paired. Put
\[
 {\cal K}_{t,ij}^{(m)}(dx)=\frac1q
    \Pr\big(S_m\in dx,\ A_{ij}(m,t)\big),\qquad
 {\cal C}_{ij}^{(m)}(dh)=\frac{\mathbf1_{\{i\ne j\}}}{q}
    \Pr\big(S_m\in dh,\ A_{ij}(m,S_m)\big).
\]
The end-colour weight \(1/q\) pays for the **right** endpoint. The strict repeated cutoff \(S_m\) in the second event leaves the endpoint edge itself unprocessed. The probabilities are over the gaps and internal colours. All these measures are atomless; their sums over \(m\) are locally finite since \(\Pr(S_m\le u)\le e^u(\mathbb E e^{-G})^m\) for \(G\sim F\). Write \(c(dh)\) for the common off-diagonal entry of \({\cal C}(dh)=\sum_m{\cal C}^{(m)}(dh)\).

Conditioning on the first surviving point to the right of a surviving root, and cutting there, gives \(p(t)=p(t)\sum_{j,m}{\cal K}^{(m)}_{t,ij}((0,\infty))\). Each such row sum is therefore one. If the one-sided root is matched to its \(m\)-th point on the right at length \(h=S_m\), those two points survive just before \(h\) and each strictly interior point is already matched: a free interior point would be compatible with at least one endpoint at a shorter distance. The reverse cutting condition is sufficient, and the half-line to the right of that endpoint is independent. Summing over the potential partner gives the Stieltjes identity
\[
            -dp(t)=(q-1)p(t)c(dt),
      \qquad p(t)=\exp[-(q-1)c((0,t])].                                \tag{4}
\]

## 2. Two spectral coordinates determine the exact law

For \(z>0\) and \(0<v\le1\) set
\[
 K_t(z,v)=\sum_{m\ge1}v^m\int e^{-zx}{\cal K}_t^{(m)}(dx),
 \qquad C_v(dh)=\sum_{m\ge1}v^m{\cal C}^{(m)}(dh)=c_v(dh)(J-I),
\]
where \(J\) is the all-one matrix. If \(\widehat F(z)=\int e^{-zx}F(dx)\), then \(K_0(z,v)=v\widehat F(z)J/q\).

For empty interiors the event \(A\) is present initially. For a nonempty interior its first appearance occurs at the last interior matching edge, if both endpoints are still free then. Once present it persists forever for equal end colours and otherwise is lost precisely when the endpoint distance is processed. At a last interior pair of length \(h\), the two interior endpoints and the exterior endpoints are exactly the four remaining points just before \(h\). Cutting at the interior endpoints splits the event into three independent gap segments, the middle one with distinct end colours and cutoff its full length. Conversely the three interval events glue up to length \(h\), their middle pair is then matched, and there is no other undecided interior match. Each end-colour weight appears once in their matrix product, and gap lengths and gap counts add. All ties between edges of separate segments have probability zero. Summing over the cut indices and integrating, including the loss of a compatible endpoint edge, yields the exact Stieltjes equation
\[
       dK_t(z,v)=e^{-zt}
                    \{K_t(z,v)C_v(dt)K_t(z,v)-C_v(dt)\}.              \tag{5}
\]
For example, the positive term is obtained by the two flanking \(K_t\) factors and the conditional middle-segment measure at \(t\); the negative term is exactly the same endpoint event without flanks. Continuity at deterministic cutoffs follows from atomlessness. The row sums above and finite local mass justify the nonnegative sum for gains and the independent nonnegative sum for losses separately.

Colour permutation symmetry leaves two eigenvalues, \(R_t\) on the constant vector and \(D_t\) on its orthogonal complement. Positivity and the unweighted row sum give \(0\le R_t<1\) and \(|D_t|\le R_t\). Equation (5) gives
\[
\begin{split}
 \operatorname{artanh} R_t
     &=\operatorname{artanh}(v\widehat F(z))
                    -(q-1)\int_{(0,t]} e^{-zh}c_v(dh),\\
 \operatorname{artanh} D_t&=\int_{(0,t]}e^{-zh}c_v(dh).
\end{split}
\]
Indeed \(C_v\) has those two eigenvalues \((q-1)c_v\) and \(-c_v\); the chain rule applies to the continuous bounded-variation functions on each compact interval. A nondiagonal entry of \(K_t(z,v)\) is at most \(e^{-zt}\), since both compatible endpoints cannot survive a cutoff exceeding their distance and the unweighted row sum is one. Hence \(R_t-D_t\to0\). The first coordinate decreases and the second increases, with common limit bounded by \(v\widehat F(z)<1\). This identifies the transform:
\[
  \int e^{-zh}c_v(dh)=\frac1q\operatorname{artanh}(v\widehat F(z))
        =\frac1q\sum_{\substack{m\ge1\\m\ {\rm odd}}}
                    \frac{v^m\widehat F(z)^m}{m}.                     \tag{6}
\]
For \(v=1\), uniqueness of the Laplace transform gives
\(c=\frac1q\sum_{m\ {\rm odd}}F^{*m}/m\), and (4) proves (1). Alternatively compare coefficients of \(v\) first at \(0<v<1\), then use Laplace uniqueness for each coefficient. This gives
\({\cal C}_{ij}^{(m)}=F^{*m}/(qm)\) for distinct \(i,j\) and odd \(m\), and zero for even \(m\), exactly the stated conditional finite-bridge law. As \(t\to\infty\) the odd harmonic sum in (1) diverges by monotone convergence, so the Palm probability of an infinite distance is zero. Countably many point indices then give perfection almost surely.

## 3. Sharp asymptotics

For exponential gaps of rate \(\lambda\), the density of \(\sum_{m\ {\rm odd}} F^{*m}/m\) at \(u>0\) is
\[
 e^{-\lambda u}\sum_{m\ {\rm odd}}\frac{\lambda^m u^{m-1}}{m!}
       =\frac{1-e^{-2\lambda u}}{2u}.
\]
This proves (3). For general finite mean \(\mu\), let \(N_t=\max\{m:S_m\le t\}\). The sum in (1) equals the expectation of \(H_{N_t}-\frac12H_{\lfloor N_t/2\rfloor}\), with \(H_j\) the usual harmonic numbers and \(H_0=0\). Twice this difference minus \(\log(N_t+1)\) stays bounded and converges almost surely to \(\gamma+\log2\). Also \(\mathbb E\log((N_t+1)\mu/t)\to0\). To see uniform integrability, the lower tail at \(e^{-u}\) is at most \(e^{-u}\), since \(N_t+1\le k\) implies \(S_k>t\), and Markov bounds this by \(k\mu/t\). For the upper tail at \(e^u\) with \(u\) large, use \(m=\lfloor(t/\mu)e^u\rfloor\) and count among the first \(m\) gaps how many exceed a fixed \(a>0\) with positive probability. The event \(N_t+1>(t/\mu)e^u\) forces \(S_m\le t\), so this binomial count is at most \(t/a\), at most half its mean for sufficiently large \(u\). Its probability is bounded by \(\exp(-c e^u)\) for all sufficiently large \(t\). Together with \(N_t/t\to1/\mu\) almost surely, these bounds give the expectation limit and hence (2).
