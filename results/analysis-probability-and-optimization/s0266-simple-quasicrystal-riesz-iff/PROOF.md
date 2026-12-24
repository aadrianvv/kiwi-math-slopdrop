# Riesz bases from simple quasicrystals: the bounded-remainder condition is necessary

Research draft, 16 December 2026. Proposed answer to the Riesz-basis question of [Grepstad–Lev, §10.1](https://arxiv.org/pdf/1602.00495#page=22). The proof has been independently checked; research priority remains provisional. This proof uses neither a stationary flag theorem nor the companion result on bounded remainder polytopes.

## 1. Statement

Fix \(d\ge1\) and vectors \(\alpha,\beta\in\mathbb R^d\) with both lists
\[
 1,\alpha_1,\ldots,\alpha_d
 \qquad\text{and}\qquad
 1+\beta\cdot\alpha,\beta_1,\ldots,\beta_d
\]
linearly independent over \(\mathbb Q\). Use the special-form lattice and its dual from [Grepstad–Lev, Definition 4.1](https://arxiv.org/pdf/1602.00495#page=9):
\[
 \begin{split}
 \mathcal L &=\{(m-\beta(n-\alpha\cdot m),\,n-\alpha\cdot m):m\in\mathbb Z^d,\ n\in\mathbb Z\},\\
 \mathcal L^*&=\{(m+n\alpha,\,n+\beta\cdot(m+n\alpha)):m\in\mathbb Z^d,\ n\in\mathbb Z\}.
 \end{split}
\]
Both have covolume one, and their coordinate projections are injective and dense. Let \(I\subset\mathbb R\) be a bounded half-open interval of length \(L>0\), and put
\[
 \Lambda=\{p_1\ell:\ell\in\mathcal L,\ p_2\ell\in I\}.
\]
Write \(E(\Lambda)\) for the system of real-frequency exponentials \(e^{2\pi i\lambda\cdot x}\).

**Theorem.** For every bounded Riemann measurable \(S\subset\mathbb R^d\) (that is, \(|\partial S|=0\)), the following are equivalent:
1. \(E(\Lambda)\) is a Riesz basis for \(L^2(S)\).
2. \(|S|=L\) and \(S\) is a bounded remainder set for \(\alpha\): writing \(\chi_S(x)=\sum_{m\in\mathbb Z^d}\mathbf1_S(x+m)\), one has
\[
 \left|\sum_{j=0}^{N-1}\chi_S(x+j\alpha)-N|S|\right|\le C
 \quad\text{for all }N\ge1\text{ and a.e. }x\in\mathbb T^d.
 \tag{1}
\]

In particular this answers the question under \(L\in p_2\mathcal L\) posed in their §10.1. The proof of necessity below does not need that additional arithmetic assumption. The special-form normalization is exactly their reduction in §4; for a different lattice one changes the physical coordinates of \(S\) accordingly, rather than testing the original \(S\) with an unrelated \(\alpha\).

Sufficiency is [Grepstad–Lev, Theorem 5.1](https://arxiv.org/pdf/1602.00495#page=12), proved there through duality and Avdonin's averaged-displacement theorem. The earlier necessity argument via Pavlov in that paper yielded a BMO condition on a discrepancy sequence. We do **not** deduce boundedness from BMO alone or decide their separate BMO question. Instead we compare the Riesz bases on the interval associated with nearby translates of the same window.

The proof has three ingredients. First, these dual bases have uniform bounds for every nonsingular translation. Second, their differing labels occur with uniformly small density on any finite list of sufficiently large scales if the translations are sufficiently close. Third, the transition isomorphism on the differing labels is then approximable by a uniformly finite-band operator. The last statement uses the explicit interval Gram kernel and a different averaging scale at each multiplication. A finite-band isomorphism gives the required local counting estimate by finite-dimensional injectivity.

## 2. Uniform bounds for all nonsingular translations

Assume 1. By the necessary density equality for exponential Riesz bases and the density formula \(D(\Lambda)=L/\det\mathcal L=L\), one has \(|S|=L\); see [Grepstad–Lev, §§1.2, 1.4](https://arxiv.org/pdf/1602.00495#page=2).

Call \(t\in\mathbb R^d\) nonsingular if
\[
 (\partial S+t)\cap p_1\mathcal L^*=\varnothing.
\]
This excludes a null set of translations by countability. Define
\[
 \Xi_t=\{n+\beta\cdot(m+n\alpha):m+n\alpha\in S+t,\ m\in\mathbb Z^d,\ n\in\mathbb Z\}.
\]
For a single nonsingular \(t_0\), the primal system still gives a Riesz basis on \(S+t_0\) by translation. Apply [Grepstad–Lev, Theorem 3.1 and Corollary 3.2](https://arxiv.org/pdf/1602.00495#page=6) **with the factors exchanged**, the lattice equal to the exchanged \(\mathcal L^*\), first domain \(I\), second window \(S+t_0\). The dual system in that corollary is precisely \(E(\Lambda)\) on \(S+t_0\). Its boundary hypothesis concerns \(S+t_0\) and is exactly nonsingularity; no avoidance assumption on the endpoints of \(I\) is needed here. Thus \(E(\Xi_{t_0})\) is a Riesz basis on \(I\).

For each \(\gamma\in p_1\mathcal L^*\), replacing \(t_0\) by \(t_0+\gamma\) translates the whole dual spectrum by the second coordinate of the unique lift of \(\gamma\). This preserves both synthesis and frame bounds. Given any nonsingular \(t\), choose \(t_j=t_0+\gamma_j\to t\) by density. On each bounded frequency interval, \(\Xi_{t_j}\) eventually agrees **exactly** with \(\Xi_t\): there are only finitely many candidate lattice points with first coordinate in the bounded union of windows and second coordinate in that interval, and their memberships stabilize by nonsingularity.

The synthesis inequalities pass to \(\Xi_t\) on finite coefficient lists. For completeness, test the frame inequalities on functions smooth and compactly supported inside \(I\). Their Fourier transforms decrease rapidly and the sample tails are uniformly summable, since all \(\Xi_{t_j}\) are translates of one separated set. Separation follows also from lattice discreteness, boundedness of window differences, and injectivity of the second projection. The same uniform local count bound passes to the limit. Hence the frame inequalities pass by tail truncation, then by density to \(L^2(I)\) (the bounded synthesis map has bounded analysis adjoint). Together these inequalities prove that the synthesis maps of all \(E(\Xi_t)\), \(t\) nonsingular, are isomorphisms with common bounds: fix \(0<a\le b<\infty\) so that
\[
 a\,\|c\|^2\le \|U_t c\|_{L^2(I)}^2\le b\,\|c\|^2
 \tag{2}
\]
and each \(U_t\) is onto.

## 3. A fixed ambient label space

From now on restrict translations to the closed unit cube \(Q=[0,1]^d\). Write \(\{n\alpha\}\) for the componentwise fractional part and \(r=m+\lfloor n\alpha\rfloor\). Then
\[
 x_{n,r}=r+\{n\alpha\},\quad y_{n,r}=n+\beta\cdot x_{n,r},
\]
and the chosen labels for \(\Xi_t\) are precisely
\[
 J_t=\{(n,r):x_{n,r}\in S+t\}.
\]
There is a fixed finite set \(F\subset\mathbb Z^d\) containing every \(r\) that occurs for \(t\in Q\), by boundedness of \(S+Q\). Take \(M=|F|\), \(\mathcal H=\ell^2(\mathbb Z\times F)\), and let \(P_t\) denote the coordinate projection for \(J_t\). Both lattice projections are injective, so for two windows their common labels are exactly their common frequencies. In particular \(U_t\) in (2) acts on \(P_t\mathcal H\) by the same exponential column for every occurrence of a label. All candidate offsets \(y_{n,r}-n\), even on unchosen labels in \(\mathbb Z\times F\), have an absolute bound \(B<\infty\).

For two translations define the mismatch times
\[
 D(t,s)=\{n:\exists\,r\in F,\ (n,r)\in J_t\mathbin{\triangle}J_s\}.
\]
For a subset \(D\subset\mathbb Z\) and integer \(R\ge1\) let
\[
 \rho_R(D)=\sup_{k\in\mathbb Z}\frac{\#(D\cap[k,k+R))}{R},
 \qquad D^{[w]}=D+\{-w,\ldots,w\}\quad (w\ge0\text{ integral}).
\]
We will use the following quantifier order:
\[
 \begin{gathered}
 \text{for each }\eta>0\text{ and fixed }w,\text{ there exist }R_0<\infty,\ \delta>0\\
 \text{such that all }R\ge R_0,\quad t,s\in Q,\ |t-s|<\delta
 \quad\Longrightarrow\quad \rho_R(D(t,s)^{[w]})\le\eta .
 \tag{3}
 \end{gathered}
\]
Indeed a membership change implies \(x_{n,r}-t\) is within \(|t-s|\) of \(\partial S\), since otherwise the straight segment to \(x_{n,r}-s\) cannot cross the boundary. The image \(C\) of \(\partial S\) on \(\mathbb T^d\) is compact null. Choose a nonnegative continuous majorant of the indicator of a sufficiently small \(\delta\)-neighborhood of \(C\), with integral less than \(\eta/(2(2w+1))\). Averages along the rotation by \(\alpha\) converge uniformly in the starting point to this integral, by uniform approximation by trigonometric polynomials and geometric sums for each nonconstant character. Applying this at \(k\alpha-t\) bounds \(\rho_R(D(t,s))\) by \(\eta/(2w+1)\) for all sufficiently large \(R\), uniformly even in \(k,t\). The union bound over the \(2w+1\) translates gives (3).

## 4. Sparse input makes the interval Gram operator approximately finite-band

An operator on \(\mathcal H\) has bandwidth \(w\) if its matrix entries vanish for time differences larger than \(w\), regardless of slots in \(F\). Denote by \(P_D\) the projection onto **all** slots with time index in \(D\).

Let \(G\) be the Gram matrix of the ambient labels, initially as matrix entries
\[
 G_{(n,r),(k,s)}=\int_I e^{2\pi i(y_{k,s}-y_{n,r})x}\,dx.
\]
With \(I\) having endpoints \(l<h\), let \(D_u\) denote diagonal multiplication by \(e^{2\pi i u y_{n,r}}\). Let \(H\) on \(\ell^2(\mathbb Z)\) have entries \(H_{n,k}=1/(k-n)\) for \(k\ne n\) and zero diagonal. It is bounded with norm at most \(\pi\): these are the Fourier coefficients, up to the sign convention, of the bounded sawtooth multiplier \(i\pi(2x-1)\) on the unit circle, as follows by one integration by parts. Let \(J\) be the \(M\times M\) all-ones matrix. Then
\[
 G=\frac{D_h^*(H\otimes J)D_h-D_l^*(H\otimes J)D_l}{2\pi i}+E,
 \qquad |E_{(n,r),(k,s)}|\le \frac{C}{(1+|k-n|)^2}.
 \tag{4}
\]
Indeed for \(|k-n|>4B+1\) replace \(1/(y_{k,s}-y_{n,r})\) by \(1/(k-n)\) in the exact integral formula. The difference is at most \(4B/|k-n|^2\). At the remaining finitely many possible separations use the trivial bound \(L\) for the Gram entries and the bounded model entries. This proves (4), including boundedness of \(G\) by the Schur test on \(E\). In particular it is legitimate to compress this one ambient matrix to any pair of label sets. The tails of \(E\) beyond any bandwidth tend to zero in operator norm, again by the Schur test.

**Lemma 1.** Given \(\epsilon>0\), there is \(\eta>0\) such that for each \(R\ge1\) there is a bounded finite-band \(G_R'\) satisfying
\[
 \|(G-G_R')P_D\|\le\epsilon\qquad
 \text{whenever }\rho_R(D)\le\eta .
 \tag{5}
\]
The approximant and its bandwidth can depend on \(\epsilon,R\), but not on \(D\).

**Proof.** Let \((A_R f)(n)=R^{-1}\sum_{j=0}^{R-1} f(n-j)\). On \(\ell^2(\mathbb Z;\mathbb C^M)\), Cauchy–Schwarz on the occupied indices gives
\[
 \|(A_R\otimes I)P_D\|\le\sqrt{\rho_R(D)} .
\]
Indeed the squared output at each \(n\) is at most \(\rho_R(D)\) times the average of the squared input norms over the same interval. On the other hand \(H(I-A_R)\) is convolution by an absolutely summable kernel: away from distance \(2R\) its coefficients are differences between \(1/j\), up to sign, and the average of its first \(R\) translates, bounded by \(2R/|j|^2\). Inside this distance there are only finitely many coefficients. Hence \(H(I-A_R)\) is approximable in norm by finite-band truncations for fixed \(R\).

In (4), removing \(HA_R\otimes J\) from each Hilbert term costs on \(P_D\) at most \(\pi M\sqrt{\rho_R(D)}\) before the scalar factors, since the modulating diagonal preserves time support. Choose \(\eta\) so that their combined cost is less than \(\epsilon/2\), and then, for the given \(R\), truncate the remaining summable kernels and \(E\) to make the total additional error less than \(\epsilon/2\). This proves the lemma. \(\square\)

**Lemma 2.** Fix a finite word consisting of factors \(G\) and arbitrary diagonal contractions on \(\mathcal H\), possibly depending on \(t,s\). Given \(\epsilon>0\) there are a bandwidth \(w\) and \(\delta>0\) such that for all \(t,s\in Q\) with \(|t-s|<\delta\), the word restricted on the right to \(P_{D(t,s)}\) is within \(\epsilon\) in norm of a bandwidth-\(w\) operator on that input space. This also holds for any fixed finite linear combination of such words.

**Proof.** Work from right to left. The empty word and diagonal contractions have bandwidth zero. Suppose a shorter word \(V\) has been treated and the next left factor is \(G\); for a diagonal factor one simply multiplies the approximant by it. Approximate \(V P_D\) to tolerance
\[
 \epsilon_1=\min(1,\epsilon/(2(1+\|G\|)))
\]
by \(V'P_D\) of some fixed bandwidth \(w_1\), for \(|t-s|<\delta_1\). Its range is supported in \(D^{[w_1]}\), and its norm on this input is at most \(C_V+1\), where \(C_V\) is any uniform norm bound for \(V\) obtained by multiplying the factor bounds. Now apply Lemma 1 at tolerance \(\epsilon/(2(C_V+1))\), obtaining \(\eta\). Only **after** \(w_1\) is fixed, apply (3) at this \(\eta,w_1\) and choose one such \(R\), decreasing the allowed closeness to \(\min(\delta_1,\delta_2)\). Then
\[
 \|(GV-G_R'V')P_D\|
 \le \|G\|\epsilon_1+
 \|(G-G_R')P_{D^{[w_1]}}\|\,\|V'P_D\|
 \le\epsilon .
\]
The new bandwidth is at most \(w_1+\mathrm{bandwidth}(G_R')\), independent of the translations. This closes the induction. For a finite sum take tolerances accounting for its fixed coefficients, the minimum of the closeness thresholds and the maximum of the bandwidths. \(\square\)

The order of scales is essential: the argument does not assert a small norm for the full Hilbert transform on a sparse set, nor sparsity of arbitrarily large thickenings at the original scale.

## 5. An isomorphism of the differing labels

For nonsingular \(t,s\in Q\), the change of coordinates
\[
 V_{s,t}=U_s^{-1}U_t:P_t\mathcal H\longrightarrow P_s\mathcal H
\]
and its inverse have norm at most \(\kappa=\sqrt{b/a}\) by (2). Split domain and range into the common coordinate space \(\ell^2(J_s\cap J_t)\) and the respective differences. Every common column is sent to **itself**. Thus the matrix is block upper triangular with upper-left identity and lower-left zero. Its lower-right compression
\[
 W_{s,t}:\ell^2(J_t\setminus J_s)\longrightarrow\ell^2(J_s\setminus J_t)
\]
is an isomorphism with inverse norm at most \(\kappa\): the inverse change of coordinates fixes the common columns too, and multiplying the two triangular matrices gives the inverse on the lower-right corners. This is valid for infinite common spaces.

In the ambient coordinates,
\[
 V_{s,t}=(P_s G P_s|_{P_s\mathcal H})^{-1}P_s G P_t|_{P_t\mathcal H}.
 \tag{6}
\]
Indeed \(U_s^* U_t=P_s G P_t\) in the indicated corners, and \(U_s^{-1}=(U_s^*U_s)^{-1}U_s^*\). The positive operator being inverted has spectrum in \([a,b]\). Approximate \(1/x\) on that interval by one fixed polynomial \(p\) so that replacing the inverse by \(p\) in (6) gives error less than \(1/(4\kappa)\), uniformly, using \(\|U_s^*U_t\|\le b\). After compression to differences, the replacement is a fixed finite sum of words in \(G\) and diagonal projections, with input contained in \(P_{D(t,s)}\). By Lemma 2 it is within \(1/(4\kappa)\) of a fixed-bandwidth operator, once \(|t-s|<\delta\) for some fixed \(\delta>0\). Compress the approximant to the same differing label spaces; this does not increase the bandwidth or the error.

Consequently there is an integer \(w<\infty\) such that for every such nearby nonsingular pair there is an **invertible** bandwidth-\(w\) map between the two difference spaces: its distance to \(W_{s,t}\) is less than \(1/(2\kappa)\), so use the Neumann series. The bandwidth and closeness threshold are independent of the interval of times to be counted.

For a finite consecutive integer interval \(J_0=[k,k+N)\) let \(C_t(J_0)=\#\{(n,r)\in J_t:n\in J_0\}\). Restrict this band map to inputs supported over \(J_0\). Injectivity forces the number of their differing labels to be at most the number of output differences over \([k-w,k+N+w)\), by ordinary finite-dimensional rank. Only \(2wM\) labels can be added in the two margins. Adding back the common labels gives \(C_t(J_0)\le C_s(J_0)+2wM\). The reverse inequality follows by swapping \(s,t\) and applying the same result (the original inverse need not have finite bandwidth). Thus
\[
 |C_t(J_0)-C_s(J_0)|\le 2wM
 \quad\text{whenever } t,s\text{ are nonsingular and }|t-s|<\delta .
 \tag{7}
\]

## 6. Uniform discrepancy

The nonsingular translations are conull and dense in \(Q\). Choose an integer \(q>2\sqrt d/\delta\). For any two nonsingular points of \(Q\), take \(q\) equal subsegments of the straight line between them and move each interior subdivision point by less than \(\delta/5\) to a nonsingular point of \(Q\). All consecutive distances are less than \(\delta\). Hence (7) gives
\[
 |C_t(J_0)-C_s(J_0)|\le 2qwM
\]
for **all** nonsingular pairs and all \(k,N\). But \(C_t(J_0)=\sum_{n\in J_0}\chi_S(n\alpha-t)\), and by integrating this identity over \(s\in Q\) in place of \(t\), the mean of \(C_s(J_0)\) is exactly \(N|S|\). It follows that \(|C_t(J_0)-N|S||\le2qwM\) for every nonsingular \(t\) and every \(J_0\). Take \(k=0\), \(x=-t\bmod\mathbb Z^d\), to obtain (1) on a common conull set. This proves necessity. \(\square\)

## 7. Boundaries of the conclusion

The theorem concerns a **fixed simple quasicrystal spectrum** and arbitrary bounded Riemann measurable domains. It does not assert that every exponential Riesz basis has simple-quasicrystal form, that arbitrary BMO discrepancy is bounded, or that nonsingular-translation conclusions apply pointwise at every exceptional translate. For polytopes the companion Hadwiger theorem gives an equivalent finite-face invariant criterion. The proof uses the one-dimensional interval in an essential way through the \(1/(k-n)\) decomposition (4).
