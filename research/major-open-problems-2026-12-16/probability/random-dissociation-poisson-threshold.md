# The Poisson threshold for random distinct subset sums

Research manuscript, 17 December 2026. Independent proof check passed; external review and priority confirmation pending. This concerns a **random** model, not the deterministic Erdős distinct subset sums bound.

Let \(\mathcal D\subset\mathbb Z\) be a fixed finite symmetric alphabet containing \(0\), with \(\gcd(\mathcal D)=1\). Write \(b=|\mathcal D|\ge3\), \(\nu=b^{-1}\sum_{a\in\mathcal D}a^2\), and \(g_0=\sqrt{3/(2\pi\nu)}\). For independent uniform \(X_1,\dots,X_n\) from \(\{1,\dots,M\}\), count nonzero vectors \(\varepsilon\in\mathcal D^n\) only up to \(\varepsilon\sim-\varepsilon\), and let \(Z_j\) be the number of these classes with \(|\sum_i\varepsilon_iX_i|=j\).

**Theorem.** If \(M\sqrt n/b^n\to c\in(0,\infty)\), then for every fixed \(J\), the vector \(Z_0,\ldots,Z_J\) converges in law to independent Poisson variables of means \(g_0/(2c),g_0/c,\ldots,g_0/c\). Further, \(\mathbb P(Z_0=0)\to1\) if \(M\sqrt n/b^n\to\infty\), and \(\mathbb P(Z_0=0)\to0\) if \(M\sqrt n/b^n\to0\). For \(\mathcal D=\{-1,0,1\}\), this is the exact random dissociation threshold \(3^n/\sqrt n\): at \(M\sim c3^n/\sqrt n\), the limiting probability that all indexed subset sums are distinct is \(\exp(-3/(4\sqrt\pi c))\). The same limit holds for a uniform \(n\)-element subset of \(\{1,\dots,M\}\), since repeated samples have probability \(O(n^2/M)\) there.

The same rank mechanism yields a continuous near-relation law. If the \(X_i\) are iid uniform on \([0,1]\), the nonnegative energies
\[
 \frac{b^n}{\sqrt n}\left|\sum_i\varepsilon_iX_i\right|,
 \qquad \varepsilon\in(\mathcal D^n\setminus\{0\})/\{\pm1\},
\]
converge as a point process on \([0,\infty)\) to a homogeneous Poisson process of intensity \(g_0\). More precisely, counts in fixed disjoint bounded intervals converge jointly to independent Poisson variables of means \(g_0\) times their interval lengths. For the ternary alphabet the minimum rescaled difference between distinct subset sums consequently converges to an exponential variable of rate \(3/(2\sqrt\pi)\).

## 1. Counting matrices of deficient rank

Fix a factorial-moment order \(k\). An admissible \(k\times n\) matrix \(A\) has rows in \(\mathcal D^n\setminus\{0\}\), all distinct up to sign. If its rank is \(r<k\), its columns lie in an \(r\)-dimensional real subspace \(W\subset\mathbb R^k\) spanned by \(r\) elements of the fixed set \(\mathcal D^k\). There are only finitely many such \(W\), depending on \(k,\mathcal D\). Some \(r\) coordinate positions give an injective projection on \(W\), so \(|W\cap\mathcal D^k|\le b^r\). Equality would make that projection onto all of \(\mathcal D^r\). Every other coordinate on \(W\) is then a linear form \(L(x)=\sum_{\ell=1}^r c_\ell x_\ell\) taking \(\mathcal D^r\) into \(\mathcal D\). Taking inputs with one nonzero coordinate shows \(c_\ell a\in\mathbb Z\) for every \(a\in\mathcal D\), hence \(c_\ell\in\mathbb Z\) by the gcd condition. Choosing each coordinate to be the signed maximum modulus in \(\mathcal D\) shows \(\sum_\ell |c_\ell|\le1\). Thus every other coordinate is zero or one pivot coordinate up to sign, contradicting admissibility because \(r<k\). Consequently the number of admissible rank-\(r\) matrices is at most
\[
 C_{k,\mathcal D}(b^r-1)^n . \tag{1}
\]

For any individual matrix of rank \(r\), choose an invertible \(r\times r\) submatrix. Conditional on the variables outside its pivot columns, specified integer outputs determine the \(r\) remaining integer \(X_i\) uniquely if at all. So their conditional probability is at most \(M^{-r}\). For continuous variables with outputs constrained to intervals of lengths \(O(h)\), the analogous inverse linear map on \(r\) pivot equations has preimage volume at most \(C h^r/|\det|\le C h^r\), since the submatrix is integral. Prescribing absolute values instead means at most \(2^k\) such signed specifications. At the critical lattice scaling \(M\asymp b^n/\sqrt n\), or continuous interval scale \(h=\sqrt n/b^n\), (1) and these bounds show that all admissible deficient-rank matrices have total contribution tending to zero.

## 2. Typical matrices and uniform local limit

Average over the uniform random coefficient matrix, equivalently the \(n\) independent uniform columns \(a_i\in\mathcal D^k\). Call a matrix typical if every nonzero column type \(a e_j\), \(a\in\mathcal D\setminus\{0\}\), \(1\le j\le k\), occurs at least \(\gamma n\) times, where \(\gamma=1/(2b^k)\). A binomial exponential tail and a finite union bound put the atypical proportion at most \(C e^{-\eta n}\). A typical matrix is admissible and full rank (these one-coordinate column types already distinguish each row from zero and from every other row up to sign). For full-rank atypical matrices the bound \(M^{-k}\), or \(C h^k\) in the continuous setting, makes their total contribution \(O(n^{k/2}e^{-\eta n})\) at the respective critical/window scales. In contrast to counting by moments of arbitrary coefficient tuples, it is important here that duplicate or zero rows were actually excluded.

For the lattice variables let
\[
 \phi_M(s)=M^{-1}\sum_{x=1}^M e^{isx},\quad
 S_A=\sum_i a_i,\quad Q_A=n^{-1}\sum_i a_i a_i^\top,\quad
 \mu_M=(M+1)/2,\quad \sigma_M^2=(M^2-1)/12 .
\]
Inversion integrates \(\prod_i\phi_M(a_i\cdot\theta)e^{-iz\cdot\theta}\) over \([-\pi,\pi]^k\), with factor \((2\pi)^{-k}\), for any target \(z\in\mathbb Z^k\). We show the uniform localization to \(\theta=t/(M\sqrt n)\) near the single common peak. Write \(d(s)=\operatorname{dist}(s,2\pi\mathbb Z)\). If \(M d(s)\le1\), then
\[
 |\phi_M(s)|^2=\mathbb E\cos(s(X-X'))\le 1-c_0 M^2 d(s)^2
\]
for \(M\ge2\), since \(|d(s)(X-X')|\le1\), \(1-\cos x\ge c x^2\) there, and \(\mathbb E(X-X')^2=(M^2-1)/6\). Exponentiate to get a Gaussian bound. On fixed compact ranges \(0<\eta_0\le M d(s)\le C_0\), the sine quotient converges uniformly to \(|\sin(u/2)/(u/2)|\) at \(u=M d(s)\), so is bounded by some \(\rho<1\) when \(M\) is large. At all scales the sine quotient also gives \(|\phi_M(s)|\le\pi/(M d(s))\) whenever \(d(s)>0\).

Let \(B=\max_{a\in\mathcal D}|a|\). Bézout gives integers \(l_a\) with \(\sum_a l_a a=1\); put \(L=\sum_a|l_a|\). For \(|\theta_j|\le\pi\), some \(a\ne0\) has \(d(a\theta_j)\ge|\theta_j|/L\), by the triangle inequality for distance modulo \(2\pi\); all have \(d(a\theta_j)\le B|\theta_j|\). For each coordinate use the \(\gamma n\) columns of the typical matrix of type \(a e_j\) for such an \(a\). These sets of columns are disjoint for different \(j\); all other characteristic factors have modulus at most one. Therefore the absolute integrand is bounded by
\[
 \prod_{j=1}^k F(M|\theta_j|)^{\gamma n}
\]
where \(F(x)\le e^{-c_1x^2}\) for \(x\le1/B\), \(F(x)\le\rho<1\) for \(1/B<x\le C_1\), and \(F(x)\le\pi L/x\) for \(x>C_1\), with \(C_1>2\pi L\) fixed. After the \(t=M\sqrt n\,\theta\) change of variables, the first one-dimensional region is dominated by \(e^{-c_1\gamma t^2}\); the second has integral \(O(\sqrt n\,\rho^{\gamma n})\); the third is bounded by \(2\sqrt n\int_{C_1}^\infty(\pi L/u)^{\gamma n}\,du=o(1)\). Taking products gives a vanishing tail outside a growing fixed box in \(t\), uniformly over typical matrices. This explicitly controls possible Fourier peaks from non-unit alphabet coefficients; for the ternary alphabet it is enough to use the abundant \(e_j\) columns directly.

On compact \(t\)-sets, the logarithmic expansion of the centered one-variable characteristic function has error \(O(M^3|s|^3)\) for \(|s|=O((M\sqrt n)^{-1})\), by the bounded third moments of \((X-\mu_M)/M\) and Taylor's formula for the logarithm near one. Summing this error over columns gives \(O_k(n^{-1/2})\). Combining it with the tail estimates, for bounded \(z\) we have, uniformly on typical \(A\),
\[
 (M\sqrt n)^k\,\mathbb P(AX=z\mid A)
 =
 (2\pi)^{-k}\int_{\mathbb R^k}
 \exp\!\left(i\frac{\mu_M}{M}\frac{S_A\cdot t}{\sqrt n}
 -\frac{\sigma_M^2}{2M^2} t^\top Q_A t\right)\,dt+o(1). \tag{2}
\]
For the Gaussian term uniform large-box tails follow also from \(Q_A\ge c_2 I\) on typical matrices, using the same one-coordinate columns. The dropped target phase tends uniformly to one on compact sets. No boundedness condition on \(S_A/\sqrt n\) is needed for the error, because its phase has unit modulus.

If \(X\) is uniform on \([0,1]\) instead, use \(\phi(s)=\int_0^1e^{isx}\,dx\); the Fourier integral for the conditional density now ranges over \(\mathbb R^k\), with spatial Fourier change \(\theta=t/\sqrt n\). Typical matrices have integrable characteristic functions by the same one-coordinate column product; a single fixed nonzero \(a\) in the alphabet supplies Gaussian/compact-subunit/inverse-linear bounds in \(|\theta_j|\) with no lattice peaks. The displayed proof gives (2) for \(n^{k/2}\) times the conditional density at \(z\), with \(\mu_M/M\) and \(\sigma_M^2/M^2\) replaced by \(1/2,1/12\). Again the estimate is uniform for bounded \(z\) (more than needed near zero).

## 3. Average density and moment limits

The random columns have mean zero and covariance \(\nu I\). Hence \(Q_A\to\nu I\) in probability and \(S_A/\sqrt n\) converges in distribution to \(N(0,\nu I)\). The typical restriction has probability tending to one and the integrand is uniformly dominated by a fixed Gaussian there. Averaging (2) and using the characteristic function of the limiting normal shows that the conditional main terms converge on average to
\[
 (2\pi)^{-k}\int_{\mathbb R^k}
  e^{-\nu |t|^2/8}\,e^{-\nu |t|^2/24}\,dt
 =g_0^k .
\]
Here the first exponential is the random conditional mean, the second the conditional variance; the total covariance is \((\nu/3)I\), not \((\nu/12)I\).

For the mixed falling factorial moments of the lattice vector, order the selected relation classes according to their prescribed output magnitudes. Each admissible list of unoriented classes has exactly \(2^k\) representatives among the ordered rows. If \(s\) of the prescribed magnitudes are nonzero, their absolute-value specifications give exactly \(2^s\) distinct signed target vectors. The average typical contribution is thus \((b^n/(M\sqrt n))^k 2^{s-k}(g_0^k+o(1))\), with the atypical and deficient contributions negligible by §1–2. This is exactly the collection of mixed factorial moments of the asserted independent Poisson laws, proving convergence by the standard method of moments for these discrete distributions. In the ternary case \(\nu=2/3\), and the no-zero-relation event is exactly distinctness of the indexed subset sums.

For the continuous interval counts, an interval of rescaled length \(t_i\) specifies an absolute-value preimage of length \(2t_i\sqrt n/b^n\), up to endpoints of measure zero. The bounded-target conditional density limit is uniform across these shrinking windows. Integrate it over the signed windows and divide by the \(2^k\) representation multiplicity: the typical mixed factorial moment tends to \(\prod_i (g_0 t_i)\), with each interval repeated according to its moment order. The continuous bounds in §1–2 dispose of every exceptional term. Mixed factorial moments give independent Poisson limits. Bounded expectations on bounded intervals imply tightness there, and the interval-count limits characterize the claimed locally finite Poisson point process.

Finally, above the lattice threshold, the \(k=1\) estimate (the all-zero row is excluded) shows \(\mathbb E Z_0\sim (g_0/2)b^n/(M\sqrt n)\to0\). Below it, if \(nM+1<2^n\), ordinary subset sums already collide deterministically (multiply the resulting coefficients by any nonzero alphabet element if necessary). Otherwise \(M\to\infty\); the \(k=1,2\) full-rank typical estimates have the same relative asymptotics at this varying \(M\). The atypical full-rank contribution is negligible relative to them by the same \(M^{-k}\) bound. For \(k=2\) the rank-one defect, divided by the squared mean scale, is at most \(C n M (b-1)^n/b^{2n}=o(1)\) in this range. Consequently \(\mathbb E Z_0\to\infty\) and \(\operatorname{Var} Z_0=o((\mathbb E Z_0)^2)\); the probability of zero tends to zero.

## 4. Exact comparison and limits

The original distinct subset sums Erdős problem asks for a deterministic height lower bound on **all** dissociated sets; see [Dubroff–Fox–Xu](https://arxiv.org/abs/2006.12988) and [Lunnon (1988)](https://doi.org/10.1090/S0025-5718-1988-0917837-5) for the equivalent no-ternary-relation formulation. The theorem above does not improve that deterministic bound. [Borgs–Chayes–Pittel (2001)](https://doi.org/10.1002/rsa.10004) establish the integer random number partition threshold using configurations whose coefficients are all \(\pm1\), a different \(2^n/\sqrt n\) scale with parity. [Borgs–Chayes–Mertens–Nair (2009), §3](https://arxiv.org/abs/cond-mat/0501760) prove the binary continuous local REM with rank and factorial-moment techniques, clearly related to the continuous argument here; they do not consider ternary omission decisions in that paper. The novelty claimed is the distinct-subset-sums/omission alphabet threshold, its lattice structure and constants, and the general symmetric primitive alphabet statements. Targeted searches for random dissociated sets, distinct random subset sums collisions, ternary random partition and the local REM citation trail did not locate this exact result in the primary literature. This is provisional rather than certified priority.
