# A finite determinant for every joint threshold in the drift–jump Hammersley stationary law

In Aldous's drift–jump system, particles \(0<X_1<X_2<\cdots\) drift at speed \(dX_i/ds=X_i\). During unit-rate space-time Poisson rain on the positive half-line, each arrival moves the first particle to its right back to the arrival location. At any fixed \(k\) this defines a consistent \(k\)-particle system. The problem on [Aldous's primary page, February 2018](https://www.stat.berkeley.edu/~aldous/Research/OP/left_Hamm.html), with roots in Aldous–Diaconis unpublished notes (1993), is to give a fairly explicit stationary law.

Here is a single **ordinary finite determinant**, of size \((k-1)(k+2)/2\), for the joint survival of the first \(k\) stationary particles at arbitrary separate thresholds. Every entry is elementary or a modified Bessel function with a finite derivative. There is no infinite determinant, coefficient extraction, sum over partitions, or numerical truncation.

The stationary Poissonized patience-sorting representation itself is prior, [Aldous–Diaconis unpublished notes §4.1 (42), printed p. 36](https://www.stat.berkeley.edu/~aldous/Research/OP/patience.pdf#page=37); their §4.2 starts explicit calculations for two particles. General space-like Plancherel correlations are already explicit by [Borodin–Olshanski, Theorem 3.3](https://arxiv.org/pdf/math-ph/0402064#page=9), which can give the threshold law through tail Fredholm gap probabilities. A common threshold also has Gessel's classical single-time Toeplitz determinant (for example Aldous–Diaconis, *Longest increasing subsequences: from patience sorting to the Baik–Deift–Johansson theorem*). The distinct claim here is the finite ordinary determinant for all mixed thresholds, obtained by killing before the final row cap and converting earlier caps to finite occupancy constraints.

## 1. Formula

Given arbitrary thresholds replace \(u_i\) by \(\max(0,u_1,\ldots,u_i)\), so \(0\le u_1\le\cdots\le u_k=T\). This does not change the event \(\{X_i>u_i,\ 1\le i\le k\}\) since the particles are ordered. Set \(r=k-1\), \(x_j=r-j\) for \(j=1,\ldots,r\), and \(\Delta(x)=\prod_{i<j}(x_i-x_j)\). For nonnegative integer \(a,b\), let
\[
 \phi_t(a,b)=\begin{cases}
    \displaystyle\frac{a!}{b!}\frac{t^{b-a}}{(b-a)!},& b\ge a,\\[4pt]
    0,& b<a.
 \end{cases}
\]
At \(t=0\) this is the identity. For \(1\le j\le r\) set
\[
 H_t(a,j)=\sum_{b\ge0}\phi_t(a,b)b^{r-j}
   =(a+t\partial_t)^{r-j}
           \left[a!t^{-a/2}I_a(2\sqrt t)\right],                      \tag{1}
\]
where \(I_a\) is the modified Bessel function, the power \(b^0=1\) includes \(b=0\), and at zero use the convergent Taylor series.

Use the finite set of marked checkpoint nodes
\[
     \mathcal P=\{(i,b):\,1\le i\le r,\ 0\le b\le r-i\},\qquad
     m=|\mathcal P|=r(r+1)/2,
\]
ordered by checkpoint index, breaking same-checkpoint ties arbitrarily. Define matrices \(M,A,B,C\) of sizes \(r\times r,r\times m,m\times r,m\times m\) respectively:
\[
\begin{aligned}
 M_{j\ell}&=H_T(x_j,\ell),&
 A_{j,(i,b)}&=\phi_{u_i}(x_j,b),\\
 B_{(i,b),\ell}&=H_{T-u_i}(b,\ell),&
 C_{(i,b),(i',b')}&=\mathbf1_{i<i'}\,\phi_{u_{i'}-u_i}(b,b').
\end{aligned}
\]
For \(C\), the value is defined as zero when \(i\ge i'\), without evaluating a negative time. Then
\[
 \boxed{\displaystyle
 \mathbb P(X_i>u_i,\ 1\le i\le k)=
        \frac{e^{-T}}{\Delta(x)}
         \det\begin{pmatrix} M&A\\ -B&-C\end{pmatrix}.}                \tag{2}
\]
Empty determinants and products are 1. Thus at \(k=1\) this is the exponential survival \(e^{-u_1}\). At \(k=2\) it gives \(e^{-u_2}I_0(2\sqrt{u_2-u_1})\). Equal observation times cause no exception: \(\phi_0\) is the identity, the index order is used in \(C\), and redundant requirements are exactly repeated occupancy masks.

## 2. Stationary Hammersley and Plancherel growth

Start the ordinary quarter-plane Hammersley process from the empty configuration, and let \(Z_i(\tau)\) denote its ordered particles at time \(\tau>0\), or the least spatial coordinate \(z\) for which the longest increasing Poisson chain in \([0,z]\times[0,\tau]\) has length at least \(i\). The equivalence follows by maintaining the minimal possible last coordinate of an increasing subsequence of each length, with patience replacement at each arrival. Use \(s=\log\tau\), \(X_i(s)=e^sZ_i(e^s)\). The change of variables \((z,\tau)=(e^{-s}x,e^s)\) preserves the intensity element \(dz\,d\tau=dx\,ds\), and the paths have precisely the drift and jumps of the question. Area-preserving dilations \((z,\tau)\mapsto(e^{-c}z,e^c\tau)\) make this process stationary in \(s\). For uniqueness at any finite \(k\), couple by using the same rain for two systems. Once their first \(i-1\) particles coincide, before the smaller \(i\)-th one jumps its gap to the common lower neighbor grows at least as fast as the deterministic drift (that neighbor only jumps left). An arrival in this gap jumps both \(i\)-th particles to the same location, almost surely in finite time. Induct from \(i=1\), with lower neighbor zero. This also explains why the time-one rectangular Poisson rule gives the stationary law, not a special initialization of the drift process.

At this ordinary time \(\tau=1\), explore points in increasing \(z\). Their \(z\)-coordinates make a unit-rate Poisson process, and the vertical marks are iid uniform and independent of the arrival coordinates. The number of particles up to \(u\) is the first row \(\lambda_1(u)\) of the Robinson–Schensted shape of the marks through spatial \(u\). The shape is the unit-rate Poissonization of Plancherel growth from the empty partition. Indeed, a fixed recording tableau path to \(\lambda\) of size \(n\) has probability \(f^\lambda/n!\) by the RSK bijection, where \(f^\lambda\) counts standard tableaux. Conditioning on the complete path, a one-box extension \(\nu\) has probability \(f^\nu/((n+1)f^\lambda)\). Thus our joint event is \(\lambda_1(u_i)\le i-1\) for all \(i\). Each particle location is diffuse by the Poisson arrival law, so extending formulas through equality of thresholds does not require an extra boundary convention.

## 3. Killed kernel and determinant calculation

Transpose the growing shape to \(\mu=\lambda'\). The last constraint is \(\mu(T)\) has at most \(r\) rows. Since length is nondecreasing, kill the growth when it acquires a row beyond \(r\) and use strict particle coordinates \(a_j=\mu_j+r-j\). Earlier constraint \(i\le r\) is that the configuration contains all the sites \(0,\ldots,r-i\): length at most \(i-1\) leaves those staircase positions occupied, and having those smallest positions occupied forces the corresponding trailing coordinates to be the staircase. This is why the mixed restrictions become finite occupancy requirements rather than infinite tail gaps.

If the configuration moves from \(a\) to \(b\) during an interval of duration \(v\), the killed transition probability is
\[
           e^{-v}\frac{\Delta(b)}{\Delta(a)}
                       \det_{j,\ell}[\phi_v(a_j,b_\ell)].             \tag{3}
\]
Indeed the product of Plancherel one-step probabilities along a specified skew path from \(\mu\) to \(\nu\) telescopes to \((f^\nu/|\nu|!)/(f^\mu/|\mu|!)\). Multiply by \(e^{-v}v^{|\nu|-|\mu|}/(|\nu|-|\mu|)!\) and the number \(f^{\nu/\mu}\) of such paths. The standard hook and skew-tableau determinant identities are \(f^\mu/|\mu|!=\Delta(a)/\prod a_j!\) and \(f^{\nu/\mu}/(|\nu|-|\mu|)!=\det[1/(b_\ell-a_j)!]\), with negative factorial reciprocals zero. They give (3), also zero when no skew growth is possible. Every intermediate shape in such a path is under the final height cap.

Give node \(p=(i,b)\) a variable \(z_p\), and at its checkpoint multiply the configuration weight by \(1+z_p\) if \(b\) is occupied. In the product of (3) all intermediate Vandermondes cancel; the terminal Vandermonde is \(\det[b_j^{r-\ell}]\). Iterate Cauchy–Binet over the decreasing \(r\)-tuples, with these diagonal masks. The resulting weighted expectation is \(e^{-T}/\Delta(x)\) times the determinant of the \(r\times r\) single-particle composition with masks and terminal monomials. The sums are justified by finite truncations and absolute convergence: \(\phi_v(a,b)\le v^{b-a}/(b-a)!\) for \(b\ge a\), each checkpoint mask is bounded for bounded variables, and the terminal weights are fixed-degree polynomials. Expanding the masks, a term follows a chain of marked nodes at strictly increasing checkpoint indices. The semigroup identity \(\phi_v\phi_w=\phi_{v+w}\) is immediate from the binomial convolution and the cancelling factorials. Consequently the matrix of the composition is
\[
                    M+A Z(I-CZ)^{-1}B,\qquad Z=\operatorname{diag}(z_p).
\]
Here \((I-CZ)^{-1}\) is a finite geometric sum since \(C\) is strictly upper triangular. The coefficient of the product of all marked variables selects precisely the mixed survival event. Moreover \(M\) is invertible, since \(e^{-T}\det M/\Delta(x)\) is the probability of staying under the final cap and includes the event of no Poisson arrivals. By the matrix determinant lemma and \(\det(I-CZ)=1\),
\[
 \det(M+A Z(I-CZ)^{-1}B)=
        \det M\,\det\!\left(I_m+(B M^{-1}A-C)Z\right).
\]
The top coefficient equals \(\det M\,\det(B M^{-1}A-C)\), exactly the block determinant in (2). The empty cases follow either directly or from the same identities. This completes the mixed-threshold finite evaluation.
