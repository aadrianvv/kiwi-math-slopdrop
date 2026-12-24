# Joint Smith laws at the disappearance of the last isolated vertex

**Research draft, 12 December 2026.** Proposed result, unrefereed. The graph supplies both its adjacency matrix and all of the diagonal perturbations below. The sampling time can depend on the entire edge process.

For the parity correction at the prime two see [Mészáros, §8, Lemmas 8.11–8.12](https://arxiv.org/abs/1806.03736): Lemma 8.11 gives the moments $2^{r(G)}|\bigwedge^2G|$ for Haar symmetric $2$-adic matrices with even diagonal, and Lemma 8.12, proved there by Wood, gives the limit law for odd size. Both parities appear as the endpoints $\alpha=\pm1$, $k=1$, $p=2$ of the family in [Fulman, Kaplan, Singhal and Warnaar, Theorem 1.10](https://arxiv.org/abs/2607.08607v1). The point here is the joint law of several pencils from one graph, including at the random hitting time.

> **Verification campaign (2026-12):** VERIFIED-AFTER-REPAIR — [report](../../review/reports/r003.md)

## 1. Statement

Attach independent uniform $[0,1]$ clocks to the edges of the complete graph on $n$ vertices. Include each edge when its clock rings. Stop at the first time $\tau$ with no isolated vertices. Let $A$ be the adjacency matrix at that time and $D$ the diagonal degree matrix. Fix finitely many triples $(p_i,a_i,b_i)$ with $p_i$ prime and $a_i,b_i$ integers. Impose two restrictions.

* At each prime the pairs $(a_i,b_i)$ are distinct modulo that prime.
* A pair congruent to $(1,0)$ must actually be $(1,0)$.

Write $M_i=a_iD-A-b_i I$. Over $\mathbb Z_{p_i}$ let $X_i$ be its cokernel, except for $(1,0)$ where we take the sum-zero module modulo the image (the sandpile convention).

**Theorem.** The joint distribution of $(\tau,(X_i)_i)$ has total variation distance $o(1)$ from the product of the actual law of $\tau$ and the following independent finite group laws, using isomorphism classes throughout.

* Usually the law at $i$ is the symmetric matrix law $P_p$ at $p=p_i$, given by
$$
 P_p(G)=\frac{\#\{\text{perfect symmetric pairings }G\times G\to\mathbb Q/\mathbb Z\}}
 {|G|\,|\operatorname{Aut}G|}\prod_{j\ge1}(1-p^{1-2j}).
$$
* When $p_i=2$ and both $a_i,b_i$ are even, use instead
$$
 \nu_{n\bmod 2}(G)=\mathbf1_{r(G)\equiv n\bmod 2}2^{r(G)}P_2(G),
 \qquad r(G)=\dim_{\mathbb F_2}G/2G .
$$

Thus at an odd prime the adjacency matrix, signless Laplacian and sandpile group give three independent limits. One may take all $p$ adjacency shifts modulo $p$ together. At two, adjacency alone has the parity correction because it is alternating modulo two. For instance, for even $n$ its limiting probability of invertibility modulo two is $\nu_0(0)=P_2(0)=\prod_{j\ge1}(1-2^{1-2j})\approx0.4194$, the same as for a uniform alternating matrix over $\mathbb F_2$ of even size, and for odd $n$ it is zero. The same theorem holds at the first connected time, as shown below.

**Fixed-time version.** Take any deterministic host of minimum degree at least $(1/2+\epsilon)n$ for fixed $\epsilon>0$. Retain each host edge independently with probability $q\le1/2$, assuming only $\lambda=\sum_v(1-q)^{d_v}=O(1)$ for host degrees $d_v$. Conditional on no isolates the same joint approximation holds for the groups. One may also attach one new leaf at a prescribed vertex **after** conditioning, using the new order $n+1$ for the parity.

The proof extends the [connectivity-window argument](p8a-connectivity-window.md). The principal additional steps are simultaneous splitting of label groups by two operators, cancellation for incompatible shifts, and the effect of prescribing the last edge.

## 2. Fourier labels

Choose any finite abelian $p_i$-groups $H_i$ and put
$$
 H=\prod_i H_i,\quad h=|H|,\quad
 h_L=\prod_{(a_i,b_i)=(1,0)}|H_i|,\quad h_b=\prod_i |H_i[b_i]|.
$$
Here $H_i[b]$ is the kernel of multiplication by $b$. For $T=H\times\widehat H$ write $x=(g,\phi)$, $Q_i(x)=\phi_i(g_i)$ and $Q=\sum Q_i$. Define $Q_a=\sum a_iQ_i$ and $Q_b$ similarly, $B$ the perfect polarization of $Q$, and $e(t)=\exp(2\pi i t)$. Use $a,b$ also for the coordinate multiplication operators on both factors of $T$, self-adjoint for $B$. The edge phase is
$$
 F(x,y)=Q_a(x)+Q_a(y)-B(x,y).
$$
By Fourier inversion, before conditioning the expected product of Hom counts into the $H_i$ equals
$$
 \frac1{h_L h^n}\sum_{x\in T^n}
 \prod_v e(-Q_b(x_v))
 \prod_{vw\text{ host edge}}(1-q+q e(F(x_v,x_w))). \tag{1}
$$
In fact the two off-diagonal entries give the negative polar term and the degree increments give the two $Q_a$ terms. For each Laplacian target all extensions of a map on the sum-zero module differ by a constant label, accounting for $h_L$. A prescribed new leaf at $u$ simply multiplies the summand by
$$
 W(x_u)=h^{-1}\sum_{y\in T}e(F(x_u,y)-Q_b(y)),
$$
bounded in modulus by $h$. In the version without the leaf set $W=1$. The case $h=1$ is immediate.

## 3. Large compatible sets

Call a set compatible if $F$ vanishes on all ordered pairs in the set, including repeats. We show that, up to exponentially small absolute contributions in (1), all assignments are within $\gamma n$ exceptional vertices of a compatible coset $C=z+U$, $U=U^\perp$ for $B$. Here $\gamma>0$ may be any sufficiently small fixed constant.

Use [the counting argument of §3 in the window proof](p8a-connectivity-window.md#3-concentration-near-a-single-coset), declaring a conflict whenever $F\ne0$. All its hypotheses persist. The loss per conflict is $\exp(-c_H q)$ or better for a positive constant depending on the finite labels. Double differences now cancel the two $Q_a$ terms and give $-B$, so the product bound for adjacent sets of possible labels is again $h^2$. In the triangle argument three full sets have the same self-orthogonal subgroup $U$. Subtracting $F(x+u,y)-F(x,y)$ and its version with $z'$ in place of $y$ gives $B(u,z'-y)=0$, so the three cosets agree. Every pair of labels in the common coset occurs among the possibilities across an edge, proving compatibility. These are the only phase properties needed for the counting argument. The vertex phases have modulus one and the leaf factor is bounded. Distinct coset neighborhoods again overlap negligibly.

For a compatible $C$ and $Y$ uniform on it,
$$
 \mathbb E e(F(x,Y))=\mathbf1_{x\in C}. \tag{2}
$$
Subtract $F(z,Y)=0$ to see that the varying term is the character $-B(x-z,Y-z)$ of $U$. This also rules out any label outside $C$ compatible with every point of $C$.

Call $C$ contributing if $Q_b$ is constant modulo one on it. We classify these cosets. From $F(z+u,z)=0$ and its value at $u=0$ we obtain
$$
 Q_a(u)+B((a-1)z,u)=0\qquad(u\in U).
$$
Polarization gives $aU\subset U$. From $Q_b(z+u)=Q_b(z)$ we similarly get $bU\subset U$. Hence
$$
 U=\prod_i U_i,\qquad U_i=U_i^\perp\subseteq H_i\times\widehat H_i .
$$
Indeed the primary components split automatically. At a fixed prime choose, for each $j\ne i$ at that prime, one of the two operators having distinct residues at $i,j$, and subtract its $j$th scalar. The product of these operators kills all other components and acts by a unit at $i$. An integer multiplier inverts this unit on that finite component.

For $u\in U_i$, $2Q_i(u)=0$ by self-orthogonality. Varying just that component gives
$$
 a_iQ_i(u)+(a_i-1)B(z_i,u)=0,\qquad
 b_i(Q_i(u)+B(z_i,u))=0. \tag{3}
$$
Here $B$ on a component denotes its restriction. If $b_i$ is a unit, substitution forces $Q_i(u)=0$ and $z_i\in U_i$. For $(1,0)$ we have $Q_i(U_i)=0$ with arbitrary translation. In all remaining cases $a_i-1$ is a unit and $b_i$ is divisible by $p_i$. At odd primes $Q_i(u)=0$. At two $a_i,b_i$ are then even, so $a_iQ_i(u)=b_iQ_i(u)=0$. In both cases $z_i\in U_i$. These conditions also suffice, by direct substitution into $F$ and $Q_b$. In particular $Q_b$ vanishes identically on every contributing coset.

For an ordinary component put $m_i(K)=|\bigwedge^2 K|$ for $K\le H_i$. For the exceptional even-even component put $m_i(K)=2^{r(K)}|\bigwedge^2 K|$. The number of contributing cosets is
$$
 h_L\prod_i M_i^*,\qquad M_i^*=\sum_{K\le H_i}m_i(K). \tag{4}
$$
Indeed as in §2 of the window proof, projection onto $K$ identifies each subgroup with the full lift of a biadditive form on $K$. Orthogonality means the form is skew-symmetric, while $Q_i(U_i)=0$ imposes zero diagonal. At two the diagonal of a skew-symmetric form is an additive character of order dividing two. Every such diagonal occurs, by taking a diagonal form on cyclic generators. This gives exactly the extra factor $2^{r(K)}$. The only translation choices are the $|H_i|$ cosets in each Laplacian component.

Finally the mean of $W$ on a contributing coset is one by (2), since $|C|=h$ and $Q_b$ vanishes there.

## 4. Defects and conditioning

Let $Z=\prod_i|\operatorname{Hom}(X_i,H_i)|$ in either version of the fixed-time experiment, before conditioning. We claim
$$
 \mathbb E Z=\left(\prod_i M_i^*\right)e^{(h_b-1)\lambda}+o(1). \tag{5}
$$
First suppose $q\le 4\log n/n$, so $qn\ge\log n-O(1)$ as in the window proof. In a coset neighborhood let $S$ be the exceptional vertices and $s=|S|$. For $n/\log^4 n<s\le\gamma n$ the large-set argument in §4 of that proof applies without change by (2). In detail each exceptional vertex has at least $n/3$ ordinary neighbors, whose independent uniform labels on $C$ give mean one to $1-\operatorname{Re} e(F)$. The resulting absolute bound after averaging and normalization is at most
$$
 \sum_s\binom ns(h-1)^s(ne^{-cn}+e^{-qns/12})=o(1)
$$
for $\gamma$ small. The factor $h$ allowed for $W$ cancels against the normalization or changes the displayed bound by a fixed constant.

For smaller $s$, fix the exceptional labels and average the others independently and uniformly on $C$. At each ordinary vertex the edge factors involving it and $S$ have product $1+O(qs)$ uniformly. If $Q_b$ is nonconstant on $C$, the modulus of its average vertex phase is strictly below one. Thus all but at most one ordinary vertex give independent averages bounded in modulus by a fixed number below one, even including those edges. This exponential loss absorbs the $\exp(o(n))$ choices for $S$ and its labels.

On a contributing coset the constant vertex phase is one. At an ordinary vertex with $j$ neighbors in $S$, the expected edge product is $1-qj+O(q^2j^2)$ by (2) and binomial expansion. At the leaf attachment vertex, when ordinary, the average including $W$ is $1+O_h(qs)$ by its mean. Exceptional-ordinary edges are counted once. Edges inside $S$ give $\exp(O(qs^2))$. Put $\pi_v=(1-q)^{d_v}$. Hence, apart from the phases at exceptional vertices, the averaged factor when $u\notin S$ or there is no added leaf is
$$
 \prod_{v\in S}\pi_v\ \exp(O_h(qs^2+nq^2s^2)).
$$
The complex exponent error is uniformly $o(s)$ and tends to zero at fixed $s$. For $u\in S$ the same bound on absolute values holds with a factor $h$, so those sets are negligible since $\pi_u=o(1)$ and $\lambda$ is bounded. In every case the absolute tail for $s$ beyond any fixed cutoff is controlled by the tail of a constant multiple of $\sum_s (2h\lambda)^s/s!$ for large $n$.

At fixed $s$, each exceptional label has normalized phase sum
$$
 h^{-1}\sum_{x\notin C}e(-Q_b(x))=h_b-1,
$$
by summing over all characters for each $g$ and subtracting the coset. The sum of $\prod_{v\in S}\pi_v$ over sets of size $s$ is $\lambda^s/s!+o(1)$. This gives $h_L^{-1}\exp((h_b-1)\lambda)+o(1)$ per contributing coset, proving (5). For higher $q$ up to $1/2$, the moduli of all edge factors decrease with $q$. As in §4 of the window proof, the absolute contribution of all nonempty exceptional sets at $q_0=4\log n/n$ tends to zero. This uses the same small-set calculation with the real part of the linear term for the expansion of the modulus. On exact cosets the vertex-phase calculation is unchanged, so (5) holds also here.

Let $J$ count isolated vertices of the sampled host **before** any leaf addition. Along $\lambda\to\ell$, for fixed $r$,
$$
 \mathbb E\left[\binom Jr Z\right]\to
 \left(\prod_i M_i^*\right)e^{(h_b-1)\ell}\frac{(h_b\ell)^r}{r!}.
$$
Indeed, isolating a specified set of $r$ vertices splits off $r$ copies of the scalar $-b_i$ at each ordinary matrix and $r$ free coordinates for each sandpile module. This multiplies the product of Hom counts by $h_b^r$. The remaining host satisfies the same hypotheses uniformly with expected isolate count $\lambda+o(1)$, and the sum of isolation probabilities is $\lambda^r/r!+o(1)$, as in §5 of the window proof. If the set contains the leaf attachment vertex, split off instead a two-vertex component and $r-1$ isolated vertices. The extra Hom factor is bounded by $h^{r+1}$, the remaining expectation is bounded by (5), and the sum of probabilities for such sets is $O_r(\pi_u)=o(1)$, with constants allowed to depend on the bound for $\lambda$.

Weighted Bonferroni inequalities now give
$$
 \mathbb E[Z\mid J=0]\longrightarrow\prod_i M_i^*,
$$
since the numerator tends to $e^{-\ell}\prod_i M_i^*$ and the conditioning probability tends to $e^{-\ell}$. The limit is independent of the chosen subsequence. Splitting Hom counts according to their images gives convergence of all mixed surjection moments to $\prod_i m_i(H_i)$.

## 5. Determinacy and the stopping time

For an ordinary component use [Wood, Theorems 1.2 and 8.3 and Corollaries 9.1–9.2](https://arxiv.org/abs/1402.5149) on each reduction modulo $p_i^j$, as in §5 of the window proof. For the exceptional component the rank modulo two has the parity of the matrix size, by alternating reduction. Pass to subsequences of constant parity. [Fulman, Kaplan, Singhal and Warnaar, Theorem 1.10](https://arxiv.org/abs/2607.08607v1) (with $k=1$, $p=2$; $\alpha=1$ gives $\nu_0$ and $\alpha=-1$ gives $\nu_1$) shows that both $\nu_b$ are probability laws with the required moments, and [the fixed-parity proof](p8d-bipartite-groups.md#4-determinacy-on-a-single-rank-parity) gives convergence. These statements imply total variation convergence in each marginal since every finite group is detected by a sufficiently high reduction and the limiting laws have total mass one on finite groups.

For clarity, the one-component arguments also give independence. Tilt the probability by the product of any chosen Hom counts on all but the first coordinate, divided by its expectation. Under this probability the first coordinate has the same limiting Hom moments, hence the same limiting law by the same arguments. Undoing the tilt gives the limiting mixed moments for the other components with an extra indicator of a fixed first group. For every first group of positive limiting probability, condition on that group and iterate. This proves convergence on each finite tuple, hence in total variation.

Finally take $t=(\log n+c)/n$ with $c$ in a fixed compact interval. For each ordered pair $v,u$ consider the event density that $vu$ rings at $t$, vertex $v$ was isolated just before, and this removes the last isolates. The graph on the other $n-1$ vertices has the independent Bernoulli law with parameter $t$, conditioned on no isolates except possibly $u$. This follows by independence of the clocks as the only other restriction is that all other edges incident to $v$ are absent. The density for this oriented edge is $(1-t)^{n-2}\Pr_{G(n-1,t)}(J=0\text{ or the isolate set equals }\{u\})$. The chance of an isolated $u$ under this conditioning is $O(1/n)$ uniformly, since the unconditional probability is $(1-t)^{n-2}$ and the probability of no isolates stays bounded below. Thus the event density counts the double-isolate case twice upon summation over ordered pairs, with relative error $O(1/n)$. Equivalently, one can weight each orientation of such an edge by $1/2$.

Outside that case the stopped graph is precisely the conditioned smaller graph with a prescribed leaf. The fixed-time result is uniform over this compact range by applying it to every sequence of parameters. This gives the claimed product approximation with the clock on the compact window. The distribution function of $n\tau-\log n$ tends to $\exp(-e^{-c})$ at $c$, by the no-isolates calculation, so the omitted probability tends to zero as the compact interval expands. The conditioned smaller graph is connected with probability tending to one by the [window result](p8a-connectivity-window.md). The first connected time therefore agrees with $\tau$ with high probability.

## Prior work and what is new

[Jung, Lee and Yu](https://arxiv.org/abs/2603.12879) give the Fourier and isotropic subgroup framework. Their Theorems 1.7 and 1.10 treat the sandpile group for complete hosts above the threshold by a fixed factor. Their introduction expects the method to apply to joint distributions of several cokernels. For non-symmetric matrices the analogue of the shifted joint law is known: [Lee, Theorem 1.5](https://arxiv.org/abs/2210.04278) proves that $\operatorname{cok}(A_n+t_jI_n)$ with residues $t_j$ distinct modulo $p$ are asymptotically independent with Cohen–Lenstra laws for $\alpha_n$-balanced non-symmetric $A_n$ with $\alpha_n\gg\log n/n$, and his Theorem 1.3 shows that mixed moments of moderate growth determine a joint law (the tilting argument of §5 is a direct version of this). The individual limit laws are Wood's ([sandpile](https://arxiv.org/abs/1402.5149)) and, at two with even diagonal, those of Mészáros §8 and FKSW Theorem 1.10 cited above. What this writeup adds is the joint law of several pencils $a_iD-A-b_iI$ of one sparse graph, including adjacency and Laplacian together, with the parity correction, at the isolated-vertex hitting time and jointly with $\tau$; no earlier statement of this was found. The fixed-time proof here uses the earlier branch result for the window and treats dependent pencils built from a single graph. We do not treat two pairs coinciding modulo one prime, shifts indistinguishable from the Laplacian modulo that prime, or simultaneous global control of all primes.

Related results include the [Addario-Berry–Eslava rank hitting theorem](https://arxiv.org/abs/1304.1779), [Lee on polynomial shifts of Haar matrices](https://arxiv.org/abs/2201.09572), [Lvov–Van Werde, §4.1 on a profinite symmetric model](https://arxiv.org/abs/2603.26932) and [Xiang on walk matrices of dense random graphs](https://arxiv.org/abs/2610.11047). The shared sparse graph and its stopping rule are important to the claim here.

[Finite check](supporting/algebranew/check_hitting.py) enumerates all self-orthogonal planes and their cosets for two cyclic targets of prime order at two and three, for all distinct residue pairs. It tests (2), (4) and vanishing of the shift phase on contributing cosets.

**Reproducibility.** The proof uses no computation; the finite check is `SANITY-ONLY`. It needs Python 3 only (standard library). From the repository root run `python3 projects/random-sandpiles-and-smith-laws/supporting/algebranew/check_hitting.py`; it takes under a second, exits 0 and prints `F_2: 60 cosets tested for each of 6 pencils` and `F_3: 72 cosets tested for each of 36 pencils` (every assertion passing). It covers only $H_1=H_2=\mathbb Z/p$ at one prime $p\in\{2,3\}$ with two pairs, as residues modulo $p$.

Checks of the two repositories, the cited sources, arXiv listings, Crossref, GitHub, DataCite and Zenodo did not identify this joint stopped law. Some searches were rate-limited. No priority guarantee is implied.
