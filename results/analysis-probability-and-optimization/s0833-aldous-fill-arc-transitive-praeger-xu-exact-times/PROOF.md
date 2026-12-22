# Exact hitting and relaxation times on Praeger–Xu graphs

Research draft, 18 December 2026. All three assertions in Aldous–Fill Open Problem 7.27 fail even on a fixed-degree twin-free arc-transitive family. We give exact formulas throughout the original Praeger–Xu parameter range \(m\ge2,\ r\ge3,\ 1\le s<r\).

## 1. The theorem and the 1994 problem

The graph \(C(m,r,s)\) has a fiber for each \(i\in\mathbb Z/r\), whose vertices are the colorings of \(I_i=\{i,i+1,\ldots,i+s-1\}\) by \(\mathbb Z/m\); two vertices in consecutive fibers are adjacent exactly when they agree on the common color positions. There are \(n=rm^s\) vertices and degree \(2m\). These are the graphs introduced by [Praeger and Xu, European J. Combin. 10 (1989), 91–102](https://www.sciencedirect.com/science/article/pii/S019566988980037X). For the binary window/bitstring model and its graph symmetries see [Jajcay–Potočnik–Wilson 2022, §§2–3](https://www.sciencedirect.com/science/article/abs/pii/S0095895621000769). We use simple discrete-time random walk, and allow even \(r\) with its resulting period two.

Put
\[
 C_{m,r,s}=r\left[(m^s-1)\frac{3m-1}{3(m-1)}-\frac{2s}{3}\right],
 \qquad
 B_{r,s}=\max\left\{\left\lfloor\frac{r^2}{4}\right\rfloor,
                         \frac{r(2s+1)}{3}\right\}.
\]
The mean stationary hitting time \(\tau_0\), maximum one-way mean hitting time \(H_*\), maximum mean commute time \(\tau^*\), and ordinary relaxation time \(\tau_2\) are exactly
\[
 \boxed{\quad
 \tau_0=\frac{r^2-1}{6}+C_{m,r,s},\qquad
 H_*=B_{r,s}+C_{m,r,s},\qquad
 \tau^*=2H_*,\qquad
 \tau_2=\max\left\{\frac1{1-\cos(2\pi/r)},\
                         \frac1{1-\cos(\pi/(s+1))}\right\}.
 \quad}
 \tag{1}
\]

[Aldous–Fill Open Problem 7.27 (chapter dated 31 January 1994)](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch7.S2.html) asks whether, on arc-transitive graphs other than cycles, (a) \(\tau^*=O(n\log n)\), (b) \(\tau_2=O(n)\), and (c) \(\tau^*/(2\tau_0)=1+o(1)\). Importantly, the book's [§4.1](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch4.S1.html) defines \(\tau^*\) as a **commute** maximum, twice the one-way maximum for this family; [§4.2](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch4.S2.html) defines \(\tau_0\). On \(m=s=2\), \(n=4r\), the graphs are 4-regular, arc-transitive and twin-free for \(r\ge5\), and (1) gives
\[
 \tau^*\sim n^2/32,\qquad \tau_2\sim n^2/(32\pi^2),
 \qquad \tau^*/(2\tau_0)\longrightarrow 3/2.
\]
This refutes (a), (b) and (c) respectively. The \(s=1\) cycle blow-up already supplies an elementary slow arc-transitive quotient; no novelty is claimed for that graph. The exact all-parameter hitting formulas also quantify when the ratio changes: for fixed \(m\) and \(r\to\infty\), if \(m^s/r\to z\in[0,\infty]\), the ratio tends to
\[
 \frac{1/4+\frac{3m-1}{3(m-1)}z}
      {1/6+\frac{3m-1}{3(m-1)}z}
\]
with the value 1 at \(z=\infty\). For finite \(z\) the parameter \(s=O(\log r)\), so \(B_{r,s}=\lfloor r^2/4\rfloor\) eventually; when \(z=\infty\) the correction \(C_{m,r,s}\) dominates both other terms.

The graphs, their arc symmetry and twin classifications are prior. Fourier reduction here is related to character decompositions for [finite lamplighter walks, Scarabotti–Tolli 2007](https://arxiv.org/abs/math/0701603) and [Diestel–Leader walks, Bartholdi–Woess 2004](https://arxiv.org/abs/math/0405182), but the state only remembers the current window and refreshes all colors reentering it. Searches by exact question number, Praeger–Xu along with hitting/commute/Kemeny/Green, and the alternative window-model names did not locate the three exact formulas together or a prior answer of this scope. The distinct maximum-relaxation problem on general regular graphs is not addressed.

## 2. Symmetries, spectrum, and diagonal Green block

Each forward or backward move walks one fiber, discards the departing position and assigns a uniform color to the new position. All fibers are accessible and the graph is connected: \(s\) consecutive forward moves permit arbitrary colors in the new whole window, and by continuing forward one may reach any prescribed final fiber and coloring, choosing the last \(s\) entering colors. The graph is simple because forward and backward fibers differ for \(r\ge3\), and the two endpoint colorings determine the undirected edge. Independent translations of the color labels at each cyclic position, base shifts, and reflection acting on positions give arc-transitivity: translations are transitive on all colorings of a union of two consecutive windows, and reflection exchanges forward and backward. For \(s\ge2,\ r\ge5\), distinct vertices in different fibers cannot have the same open neighborhood, since their pair of neighboring fibers differs; within a fiber, the forward-neighbor set recovers the suffix and the backward-neighbor set the prefix, jointly recovering the whole word. There are no closed-neighborhood twins either: adjacent vertices have different sets of neighboring fibers besides the two endpoint fibers when \(r\ge5\). Thus the witness is not a disjoint-twin blow-up.

Use the Euclidean normalization on the \(rm^s\) vertices. On the \(i\)-th fiber take the orthonormal character basis \(m^{-s/2}\chi_{\xi}\) for \(\xi\in(\mathbb Z/m)^{I_i}\), extended by zero elsewhere, and regard each \(\xi\) as an absolute cyclic label vector, zero off \(I_i\). For each fixed \(\xi\), \(P\) acts on its fiber-index basis as the nearest-neighbor walk with weight \(1/2\) between consecutive \(i\) such that \(A=\operatorname{supp}\xi\subset I_i\), killing a jump to any excluded index: averaging a genuinely new color kills its nontrivial character. For \(\xi=0\) this is the full \(r\)-cycle. For nonzero \(\xi\) the eligible indices give a union of intervals. Indeed the complement \(I_i^c\), a block of length \(r-s\), must lie in a run of zeros of \(\xi\); a run of length \(L\ge r-s\) yields an interval of \(L-(r-s)+1\) indices. Different runs have disconnected sets of eligible indices because a one-step shift changes only one end of the complementary block. The length is at most \(s\), and equals \(s\) for a singleton support. The killed walk on a line of length \(\ell\) has eigenvalues \(\cos(\pi j/(\ell+1))\), \(1\le j\le\ell\), by sine eigenvectors. This proves the asserted \(\tau_2\), including small \(r\) and without excluding a possible eigenvalue \(-1\) in the full cycle block.

Let \(Z\) be \((I-P)^{-1}\) on the orthogonal complement of constants, extended by zero on constants, and \(Z_\perp\) its restriction to the nonzero-character blocks, embedded back into the original coordinates. Its diagonal is constant by symmetry. If the support of a nonzero character in \(I_i\) has \(L,R\) leading and trailing zero positions, then the eligible interval containing \(i\) has length \(L+R+1\), and \(i\) is at distances \(L+1,R+1\), in some order, from the killing boundaries. The Green function of simple walk on \(1,\ldots,\ell\) killed at \(0,\ell+1\) is
\[
 G_\ell(p,q)=\frac{2\min(p,q)(\ell+1-\max(p,q))}{\ell+1};
\]
this follows from its two affine pieces and the unit second-difference source. The magnitudes of the normalized character basis at a vertex are \(m^{-s/2}\). Thus \(Z_\perp(x,x)=z_s\) is the expectation of \(2(L+1)(R+1)/(L+R+2)\) when each character coordinate is independently uniform on \(\mathbb Z/m\), with the zero character contributing zero.

Set \(a=1/m\) and \(p=1-a\). If \(2\le u=L+R+2\le s\), the two extreme nonzero locations are distinct and every such pair \(L,R\) has probability \(p^2a^{u-2}\). For \(u=s+1\), there is one nonzero coordinate and the probability of each position is \(pa^{s-1}\). The identity \(\sum_{j=1}^{u-1}2j(u-j)/u=(u^2-1)/3\) yields
\[
 z_s=\tfrac13\left[p^2\sum_{u=2}^s(u^2-1)a^{u-2}
             +p a^{s-1}((s+1)^2-1)\right]
 =\frac{3-a}{3(1-a)}(1-a^s)-\tfrac23s a^s .
 \tag{2}
\]
The last equality follows by evaluating the infinite geometric second-moment sum and its tail. Hence \(n z_s=C_{m,r,s}\).

The standard hitting identity on an \(n\)-vertex regular graph is \(E_xT_y=n(Z_{yy}-Z_{xy})\): the right side is 0 at \(y\) and satisfies the unit source equation off \(y\) because \((I-P)Z=I-\mathbf1\mathbf1^{\mathsf T}/n\). The cycle block is exactly \(m^{-s}Z_{C_r}(i,j)\) in the full matrix. If the target fiber is at cyclic distance \(d\), its hitting contribution is \(d(r-d)\), by the one-dimensional gambler's-ruin difference equation. The remaining contribution is \(C_{m,r,s}-n Z_\perp(x,y)\). Averaging targets kills the off-diagonal part of the remaining term (row sum zero), while the average cycle contribution is \((r^2-1)/6\). This proves \(\tau_0\). Symmetry of \(Z\) and its constant diagonal prove \(E_xT_y=E_yT_x\), hence \(\tau^*=2H_*\).

## 3. Exact extremal off-diagonal Green entries

Fix the source coloring and target fiber. Lift its index trajectory to a nearest-neighbor integer walk \(S\) starting at zero, with independent fair direction signs. Conditional on the directions through time \(t\), the original colors that survive are exactly the positions present in **every** window along the trajectory. Every other target color comes from a separate independent refresh. There is a surviving position if and only if \(\max_{u\le t}S_u-\min_{u\le t}S_u<s\). In one direction, a preserved position has an eligible arc of \(s<r\) consecutive fiber indices, and a lift of a trajectory continuously visiting that arc cannot move between its disjoint integer copies. Conversely when the lifted range is less than \(s\), choose a label in the nonempty intersection \([\max S,\min S+s-1]\) of the lifted windows and reduce it modulo \(r\).

Consequently the transverse part of the time-\(t\) kernel, which is the actual kernel minus \(m^{-s}\) times the projected cycle kernel, is at least \(-m^{-s}\) times the probability of the requisite terminal fiber and survival of an original color. Equality holds for all \(t\) simultaneously if the target word disagrees with the initial word in every common position: when a color survives the conditional target probability is zero, and when no color survives it is exactly \(m^{-s}\). This choice is possible for every target fiber; if the fibers coincide it chooses a different vertex. The transverse resolvent is the sum of these transverse kernels over \(t\ge0\) (all their eigenvalues have absolute value strictly below one). For \(d\) the shorter cyclic displacement, the eligible terminal lifts are \(d\) and \(d-r\), using only those of absolute size \(<s\). This counts both lifts if \(r\) is even and \(d=r/2\) and both are eligible; for \(d=0\) the second lift is ineligible. Reflection of the integer walk treats either displacement direction identically. Therefore
\[
 \min_{\text{target words in its fiber}} Z_\perp(x,y)
 =-m^{-s}\{g_s(d)+g_s(r-d)\},\qquad
 g_s(d)=\sum_{t\ge0}\mathbb P(S_t=d,\ \max_{u\le t}S_u-\min_{u\le t} S_u<s).
 \tag{3}
\]
Take \(g_s(d)=0\) for \(d\ge s\). Formula (3) remains valid when windows overlap by both cyclic routes, a case which matters for \(s>r/2\).

For \(0\le d<s\), sum the killed-walk Green functions over all length-\(s\) integer intervals containing 0 and \(d\), and subtract the corresponding sum for length \(s-1\). A path with range \(R<s\) is counted \(s-R\) and \((s-1-R)_+\) times respectively (other paths are counted zero), giving exactly \(g_s(d)\). With \(u=s-d\) the two sums, using \(G_\ell\) above, are \(u(u+1)(u+2)/(3(s+1))\) and \((u-1)u(u+1)/(3s)\). Their difference is
\[
 g_s(d)=\frac{(s-d)(s-d+1)(2s+d+1)}{3s(s+1)}
       =\frac{2s+1}{3}-d+\frac{d^3-d}{3s(s+1)},\quad 0\le d\le s
 \tag{4}
\]
(the right side also vanishes at \(s\)). From (3), \(H_*-C_{m,r,s}\) is the maximum over \(0\le d\le\lfloor r/2\rfloor\) of \(d(r-d)+r(g_s(d)+g_s(r-d))\).

If \(r\ge2s\), for \(0\le d\le s\) that expression is \(r(2s+1)/3-d^2+r(d^3-d)/(3s(s+1))\), since the second \(g_s\) vanishes. Its forward differences are \(r d(d+1)/(s(s+1))-2d-1\), which start negative and have exactly one positive zero as a function of \(d\ge0\), so the maximum on the interval is at 0 or \(s\). For \(d\ge s\) both \(g_s\) terms vanish, leaving the maximum \(\lfloor r^2/4\rfloor\) at opposite fibers. This gives \(B_{r,s}\).

If \(r<2s\), put \(b=r-s<s\). On \(0\le d\le b\) the same forward-difference argument gives the maximum at 0 or \(b\). On \(b\le d\le\lfloor r/2\rfloor\), use both cubic expressions in (4) and \(d^3+(r-d)^3=r^3-3rd(r-d)\). The result is a constant plus \((1-r^2/(s(s+1)))d(r-d)\), strictly decreasing in \(d\) on this range, so it is maximized at \(b\). The value there is strictly below the one at 0: their difference is \(-b^2+r(b^3-b)/(3s(s+1))<0\), since \(r b<2s^2\). Thus the maximum is \(r(2s+1)/3\), which already exceeds \(\lfloor r^2/4\rfloor\) in this regime. This proves (1) for all parameters.

## 4. Small reproducible fixtures

To replay, use vertices \((i,a_0,\ldots,a_{s-1})\), fix the target \(y=(0,0,\ldots,0)\), and for every other vertex \(v=(i,a)\) solve
\[
 h(v)=1+\frac1{2m}\sum_{b=0}^{m-1}
 \{h(i+1,a_1,\ldots,a_{s-1},b)+h(i-1,b,a_0,\ldots,a_{s-2})\},
 \qquad h(y)=0
\]
with indices modulo \(r\). The solution vector solves an invertible rational system. Then \(H_*=\max h(v)\), \(\tau_0=n^{-1}\sum h(v)\), and \(\tau^*=2\max h(v)\). Direct finite matrix inversions cross-check these values, including the one-fiber maximum for \(r<2s\).

| \(m,r,s\) | \(n\) | \(\tau_0\) | \(H_*\) | \(\tau^*\) |
|---|---:|---:|---:|---:|
| \(2,3,2\) | 12 | \(37/3\) | \(16\) | \(32\) |
| \(2,8,2\) | 32 | \(239/6\) | \(136/3\) | \(272/3\) |
| \(3,9,2\) | 81 | \(292/3\) | \(104\) | \(208\) |
| \(2,5,4\) | 80 | \(347/3\) | \(380/3\) | \(760/3\) |
