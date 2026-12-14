# The sharp one-dimensional FA-1f spectral gap at low infection density

Research draft. Independent of the moving-front results.

## 1. Statement

On $\mathbb Z$ refresh each site from Bernoulli$(q)$, writing one for an infection, at a rate depending on its nearest neighbors. The rate is zero if neither is infected and is $a,b,c$ if only the left, only the right, or both are infected, respectively. Take fixed $a,b,c>0$, put $p=1-q$, $\pi=\mathrm{Bernoulli}(q)^{\otimes\mathbb Z}$ and
$$
                          \kappa=\frac{2ab}{a+b}.
$$
The process is reversible under $\pi$. Write $\mathcal D(f)=\sum_i\pi[c_i\operatorname{Var}_i(f)]$ for the Dirichlet form, $c_i$ the indicated rate, and $\lambda$ for the infimum of $\mathcal D(f)/\operatorname{Var}_\pi f$ over nonconstant local functions.

**Theorem.** As $q\downarrow0$,
$$
                     \lambda=\frac{\kappa}{4}q^3+O_{a,b,c}(q^4).     \tag{G1}
$$
In particular for the standard one-clock-per-site FA-1f model the coefficient is $1/4$. Doubling the refresh rate at sites with two infected neighbors does not change it.

The order $q^3$ in dimension one is classical; see [Cancrini–Martinelli–Roberto–Toninelli, p. 15](https://arxiv.org/pdf/0712.1934#page=15). The starting comparison with a coalescing and branching exclusion process is due to [Hartarsky–Martinelli–Toninelli, §1.2.1, (3)](https://arxiv.org/pdf/2006.01426#page=4), up to constants. For related reaction-diffusion symmetries and the distinction between no direct diffusion and the free-fermion diffusion ratio, see [Jack–Mayer–Sollich, §2.2](https://arxiv.org/pdf/cond-mat/0601529#page=13). The solvable comparison process is classical: see [Krebs–Pfannmüller–Wehefritz, Part I (periodic)](https://arxiv.org/abs/cond-mat/9402017) and [Hinrichsen–Krebs–Pfannmüller–Wehefritz, Part II (open), (1.2)–(1.5)](https://arxiv.org/pdf/cond-mat/9402018#page=2). Indeed in the bond process of §3 below diffusion and each coagulation have rate $p/(1+p)$ and branching has rate $q/(1+p)$, hence after time change their $D=1$, coagulation rate one and decoagulation parameter $q/p$. The empty-set calculation for this chain is not a novelty claim. The point is the sharp transfer to the original constrained flips, in particular the control of the overlapping two-neighbor charges. The upper bound separately accounts for the short-lived adjacent pairs in a long-gap test.

## 2. Upper bound by an empty run straddling a bond

Let $-A\le0$ and $B\ge1$ be the nearest infected sites on the two sides of the bond $(0,1)$. Write $U=\eta_{-A-1}$, $V=\eta_{B+1}$, the next sites outward. Set
$$
 \delta=\frac{a}{a+b},\qquad \delta'=\frac{b}{a+b},\qquad
 \theta=-\tfrac12\log p,\qquad
 W=A+B+\delta U+\delta' V .
$$
For a large integer $N$, take
$$
                  f_N=\mathbf1_{\{N\le A,B\le 2N\}}\exp(\theta W).
$$
This is local, taken as zero if a required endpoint is not found. For fixed $q$, $\pi(f_N^2)$ has order $N^2$ and $\pi(f_N)^2=o(\pi(f_N^2))$ as $N\to\infty$. In fact $A,B$ are independent with weights $q p^A$ and $q p^{B-1}$; the squared exponential cancels these geometric factors and the two outside tails remain independent with their first bits tilted by $p^{-\delta U}$ and $p^{-\delta' V}$. The first moment decays exponentially for fixed $q$.

Only the following flips affect the left contribution $A+\delta U$ when both distances are in range. Writing $U_2=\eta_{-A-2}$, the increments and rates are
$$
\begin{array}{c|c}
 \text{increment}&\text{rate}\\ \hline
 -1+\delta(1-U)& a q\\
 1-\delta(1-U_2)& a p U\\
 \delta(1-2U)&(b(1-U_2)+c U_2)(q(1-U)+pU).
\end{array}
$$
These are advance, retreat and the flip of the adjacent outside bit. The right contribution has the reflected table, with $a,b$ interchanged. In particular all distance changes from the support are by at most one. Layers with either distance at a cutoff, including transitions to the exterior counted by reversibility, cost $O_{q,a,b,c}(1/N)$ in the Rayleigh quotient: the squared-mass fraction there is $O(1/N)$ and all internal ratios across a relevant flip are bounded at fixed $q$.

Under the squared-mass tilt the first outside bit has mean $q+O(q^2)$, and the second is still independent Bernoulli$(q)$. The mean of the sum of rates times squared increments on the left is therefore
$$
              2q\{a(1-\delta)^2+b\delta^2\}+O(q^2)
                             =\kappa q+O(q^2),
$$
and the same holds on the right. For an interior jump of size $z$ in $W$, the squared relative change is $(e^{\theta z}-1)^2=\theta^2 z^2(1+O(q))$ uniformly. The Dirichlet form is half the mean rate-weighted squared change. Taking $N\to\infty$ at fixed $q$ and then $q\downarrow0$, using $\theta=q/2+O(q^2)$, proves the upper bound of (G1).

## 3. The comparison operator on a cycle

Use a cycle of $n$ sites with full product probability, taking $n$ arbitrarily large at fixed $q$. For each bond $(i,i+1)$, let $h_i$ be the orthogonal projection onto the fluctuations of that pair conditional on whether it is empty, keeping the other sites fixed. Thus $H=\sum_i h_i$ is the nonnegative generator (minus the Markov generator) of the rate-one bond process that resamples a nonempty pair conditional on nonemptiness, and leaves an empty pair unchanged. In $L^2$ of the product probability write $\langle\ ,\ \rangle$ for the real inner product. Put
$$
                 \rho=\frac{\sqrt p}{1+p},\qquad
                 \lambda_0=2(1-2\rho)=q^2/4+O(q^3).
$$
We need
$$
 \begin{gathered}
 H\ge\lambda_0 I\quad\text{on }(\ker H)^\perp,\qquad
 \ker H=\operatorname{span}\{1,\mathbf1_{\rm all\ empty}\},          \tag{G2}\\
 H^2\ \ge\ 2\sum_{\{i,j\}:\,\text{disjoint bonds}}h_i h_j .         \tag{G3}
 \end{gathered}
$$
The sum is over unordered pairs. The spectral lower bound uses the cycle, so a nontrivial empty-set boundary has **at least two** edges.

For (G2), take as a basis the indicators $F_S$ that all sites of a subset $S$ are healthy. If $x\notin S,y\in S$ form a boundary edge, its contribution to $H F_S$ is
$$
            F_S-\frac{1}{1+p}F_{S\cup\{x\}}
                  -\frac p{1+p}F_{S\setminus\{y\}} .
$$
Only boundary edges contribute. Adding or deleting the indicated site cannot increase the number of boundary edges. The block triangular matrix ordered by this number has a zero block of size two for zero boundary. In a diagonal block with $k\ge2$ boundary edges, using the rescaled basis $p^{-|S|/2} F_S$ gives diagonal $k$ and off-diagonal entries of absolute row or column sum at most $2k\rho$ (use columns for the images of basis vectors). Thus all its eigenvalues are at least $k(1-2\rho)$, proving (G2).

For (G3), disjoint projections commute and have nonnegative product. The adjacent projections satisfy
$$
                 h_i h_{i+1}+h_{i+1}h_i\ge-\rho(h_i+h_{i+1}).        \tag{G4}
$$
Here is the local angle calculation. On a single site the constant and the normalized empty indicator are unit vectors of inner product $\sqrt p$. Choose an orthonormal basis labeled $0,1$ in which they are $\sqrt{s}\,0\pm\sqrt{t}\,1$, for $s=(1+\sqrt p)/2$, $t=(1-\sqrt p)/2$. These are basis labels, not occupancies. The range of $h_i$ on its bond has orthonormal basis
$$
              A=(01-10)/\sqrt2,\qquad B=(t\,00-s\,11)/d,\quad
                           d=\sqrt{s^2+t^2}.
$$
On three sites split by parity of the number of labels $1$. In the even sector the overlap matrix between $B0,A1$ and $0B,1A$ is
$$
                  \begin{pmatrix}t^2/d^2&s/(\sqrt2 d)\\
                            -s/(\sqrt2 d)&-1/2\end{pmatrix}.
$$
In the odd sector interchange the labels (giving the same absolute determinant with $s,t$ exchanged). Each absolute determinant is $\rho$. Each sector contains a nonzero vector in the common kernel, the corresponding parity projection of the tensor cube of the constant vector. Thus the two rank-two ranges in that four-dimensional sector have a common direction. One singular value of the overlap is one and the other is $\rho$. Removing the common direction, inner products between the two ranges are bounded in absolute value by $\rho$ times the product of norms. Applying this to the two projections of a test vector proves (G4), since the common component contributes nonnegatively. Expanding $H^2$ leaves $(1-2\rho)H\ge0$ besides the disjoint products, which proves (G3).

## 4. An endpoint estimate and a second-order bound

On a path of $M\ge2$ sites, using just its internal bond projections, the following holds for every $\psi$, with $q\le1/2$:
$$
 \|\mathbf1_{\{\eta_1=1\}}\psi\|_2^2
 \le C(q+M^{-1})\|\psi\|_2^2+
                   C M\sum_{i=1}^{M-1}\|h_i\psi\|_2^2 .             \tag{G5}
$$
Other sites may be held fixed. To see this, from each pattern with a particle at site 1 perform one of two transports:
* If there is a second particle, let its position be $j$. Move the first particle by successive swaps to site $j-1$, then erase it against the particle at $j$.
* Otherwise move the unique particle to a uniformly chosen site of the path by swaps.

In the first case the terminal pattern has a unique possible original, obtained by restoring site 1, and the original to terminal weight ratio is $q/p$. In the second case the averaged terminal weight has factor $1/M$. Hence using $\psi(\mathrm{start})^2\le2\psi(\mathrm{end})^2+2(\psi(\mathrm{start})-\psi(\mathrm{end}))^2$ gives the first term of (G5). For the second term use paths of length at most $M$. Before an edge of either path the product weight is the original weight. From the pre-edge pattern and traversed edge we recover the original by restoring the moving leftmost particle to site 1, with the possible random destinations carrying total probability at most one. Each used directed swap or erasure is a transition of the bond process at rate $p/(1+p)$, bounded below. Thus Cauchy–Schwarz along each path and summation cost at most $CM$ times the bond energy, proving (G5).

Assume $n\ge 2M+4$. Applying (G5) to $h_i g$ on a length-$M$ block starting at $i+2$ and extending away from the bond, and likewise on the other side, gives
$$
 \begin{split}
 E(g)&:=\sum_i\big(\|\eta_{i-1} h_i g\|_2^2+
                                  \|\eta_{i+2}h_i g\|_2^2\big)\\
     &\le C(q+M^{-1})\langle g,Hg\rangle+C M\|Hg\|_2^2 .            \tag{G6}
 \end{split}
$$
Indeed the interior energies sum over disjoint bond pairs with bounded multiplicity, and $\|h_jh_i g\|_2^2=\langle g,h_i h_jg\rangle$ there, so (G3) applies. Crucially the second term involves $H^2$ and not $H$.

## 5. Transferring the sharp constant

On each bond let $B_i$ be the nonnegative generator of the two directed facilitated refreshes: update $i+1$ at rate $a$ if $i$ is infected, and $i$ at rate $b$ if $i+1$ is infected. These contributions summed over the cycle would use rate $a+b$ when both neighbors are infected. On the pair $B_i$ is the sum of $a,b$ times two rank-one orthogonal projections, one for each direction (their ranges are **not** mutually orthogonal). More explicitly each projecting vector has a normalized infected indicator on the facilitating site and a normalized centered Bernoulli variable on the updated site. Their inner product is $p$, since the one-site inner product is $\sqrt p$. The range equals that of $h_i$, and the smaller positive eigenvalue is
$$
              \lambda_*=\frac{a+b-\sqrt{(a-b)^2+4abp^2}}2
                                  =\kappa q+O(q^2).                \tag{G7}
$$
Let $B_i^+$ act by the inverse on this range and zero on its orthogonal complement, with other sites untouched.

For clarity let $V_{i,+}$ and $V_{i,-}$ be the two directed projections multiplied by $\sqrt a$ and $\sqrt b$, respectively, and $V_i$ the map to the direct sum of these two outputs. Then $V_i^*V_i=B_i$. On the output put a positive diagonal multiplier $W_i$ equal to one except as follows: for the update of $i+1$ it equals $c/(a+b)$ if $i+2$ is infected, and for the update of $i$ it equals $c/(a+b)$ if $i-1$ is infected. These are tests of the **other** neighbor, external to the projected bond. Writing $\mathcal D_n$ for the actual form on the cycle,
$$
                    \mathcal D_n(f)=\sum_i\|\sqrt{W_i}V_i f\|_2^2,
$$
since with both neighbors present the combined rate is now exactly $c$.

For arbitrary $f,g$, Cauchy–Schwarz in this weighted sum yields
$$
 \begin{split}
 |\langle f,Hg\rangle|^2
   &=\left|\sum_i\langle V_i f,V_i B_i^+ h_i g\rangle\right|^2\\
   &\le \mathcal D_n(f)\sum_i\|W_i^{-1/2}V_i B_i^+ h_i g\|_2^2\\
   &\le \frac{\mathcal D_n(f)}{\lambda_*}
                     \big(\langle g,Hg\rangle+C_{a,b,c} E(g)\big).  \tag{G8}
 \end{split}
$$
For the last inequality, $\|V_i B_i^+ h_i g\|_2^2=\langle h_i g,B_i^+ h_i g\rangle\le\lambda_*^{-1}\|h_i g\|_2^2$. Any excess from $W_i^{-1}$ is bounded by a constant times the same estimates with the two external infection indicators inserted; these commute with the local operators.

Now take $f\perp\ker H$ and $g=H^{-1}f$ on this subspace. Then $\langle g,Hg\rangle\le\lambda_0^{-1}\|f\|_2^2$ by (G2), and $\|Hg\|_2^2=\|f\|_2^2$. Use $M=\lceil1/q\rceil$ in (G6). The error in (G8) thus costs at most
$$
          C_{a,b,c}\big((q+1/M)\lambda_0^{-1}+M\big)\|f\|_2^2
                       \le C'_{a,b,c}q\lambda_0^{-1}\|f\|_2^2 .
$$
Cancelling $\|f\|_2^2$ gives for all such functions
$$
               \mathcal D_n(f)\ge
                       \frac{\lambda_*\lambda_0}{1+C_{a,b,c}q}
                                              \|f\|_2^2 .          \tag{G9}
$$
This inverse test handles all modes, not just candidate slow eigenfunctions. In particular no sharp pointwise comparison of the uncorrected forms is required.

Finally any fixed local function on the line embeds in sufficiently long cycles with unchanged product law and energy. Subtract its orthogonal projection onto the two-dimensional kernel in (G2); that projection has zero actual energy as well since the completely empty state is isolated. At fixed $q$ the remaining squared norm tends to the original product variance as $n\to\infty$, since the all-empty atom has mass $p^n$. Thus (G9) is a lower bound on the line, and expansion of (G2), (G7) proves (G1).
