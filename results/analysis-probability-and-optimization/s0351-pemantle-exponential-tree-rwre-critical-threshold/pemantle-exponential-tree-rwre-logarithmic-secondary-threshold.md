# Pemantle's exponential tree environment: the sharp logarithmic secondary threshold

*Research draft. Independently checked; no external peer review.*

This is a same-project extension of the [strict \(n^{1/3}\) phase boundary](PROOF.md). We use the same iid edge log-conductance increments, the same interior tilt \(\lambda\in(0,1)\) and finite right exponential moment beyond \(\lambda\), the same \(\beta>0\), and the same centered tilted law \(Q\) for the path increments of \(W=-\lambda S\). Write
\[
  C=\pi^2\operatorname{Var}_Q(W_1)/2,\qquad
  b=(6C)^{1/3},\qquad c_*=\tfrac32 b,\qquad
  D_j(t)=t^{1/3}/(\log t)^j \quad(t\ge3).
\]

**Theorem.** For arbitrary infinite locally finite \(T\):
- If for some \(a>c_*\), eventually
  \(\log|T_n|\le \beta n+c_*n^{1/3}-aD_2(n)\),
  then the network is recurrent almost surely.
- For any fixed \(0\le \gamma<11b\), positive boundary capacity for the kernel with value
  \[
                 \exp\{\beta k+c_* k^{1/3}-c_*D_2(k)-\gamma D_3(k)\}
                                                                         \tag{1}
  \]
  at large common depth \(k\) implies transience almost surely. Values at bounded depths may be filled in by any positive bounded increasing extension.

In particular, on spherically symmetric trees with
\[
             \log|T_n|=\beta n+c_*n^{1/3}-aD_2(n)+o(D_2(n)),
\]
the strict comparison \(a>c_*\) versus \(a<c_*\) now decides the phase. The exact leading-critical profile \(\beta n+c_*n^{1/3}+O(1)\) is transient. Also, the profile at **secondary equality** with remainder \(o(D_3(n))\) is transient, by (1) with any sufficiently small \(\gamma>0\). This last statement does not classify an arbitrary \(o(D_2(n))\) remainder at secondary equality, nor claim a sharp third coefficient. The unit-resistor normalization and arbitrary initial first-level factors do not affect qualitative recurrence.

**Prior and scope.** The target is the unresolved coefficient comparison in [Pemantle (1993), Theorem 1](https://arxiv.org/pdf/math/0404049#page=4) and [introduction](https://arxiv.org/pdf/math/0404049#page=2) for *electrical networks*, not the hard branching-random-walk barrier. The logarithmic moving tube is from [Roberts (2015), Theorem 1](https://arxiv.org/pdf/1210.0250#page=2), for continuous branching Brownian motion. We use the credited tube expansion and Riccati collapse ideas of the separate discrete hard-barrier results [critical survival](../s0191-branching-random-walk-jaffuel-full-critical/PROOF.md) and [sharpness](../s0191-branching-random-walk-jaffuel-full-critical/branching-random-walk-jaffuel-sharpness-and-nonuniversality.md). Here the additional steps are a uniformly sharp **weighted running-drawdown** estimate for the electrical cut, and a tilted-factor product on a general deterministic boundary measure. Hard-barrier extinction is not used as a recurrence argument. No density or lattice assumption is added.

## 1. Quantitative block estimates under the tilt

Because \(\lambda\) is interior and the original Laplace transform is finite strictly above \(\lambda\), \(E_Q e^{uW_1}=e^\beta E e^{\lambda(1-u)X}\) is finite for \(u\) in a neighborhood of zero. It has mean zero and the variance in \(C\), so [Komlós–Major–Tusnády, Part II, Theorem 1](https://www.renyi.hu/~tusnady/gtpapers/gt44b.pdf#page=1) applies, including lattice and singular laws.

Here is the quantitative estimate in the form needed twice below. Suppose on a time interval of interest starting at \(N\) that a positive width \(w=w(t)\) obeys
\[
 c_0\, t^{1/3}/\log^2t\le w(t)\le c_1t^{1/3},\qquad |w'(t)|\le c_2/w(t)^2 .
\]
Use blocks of length \(h=\lfloor w(s)^2(\log s)^5\rfloor\) from successive starts \(s\). A full block has \(h=o(s)\) and \(w(t)/w(s)=1+o(1)\) on it, because \(|(w^3)'|\le3c_2\). Consequently \(w(t)-w(s)=O((\log s)^5)\) there. The same variation bound holds for either moving wall if its derivative is bounded by a constant times \(1/w(t)^2\).

Let \(J(t)=\int_N^t C/w(u)^2\,du\). The walk survival probability for a full block, between such walls, is at most \(A\exp[-(J(s+h)-J(s))]\), uniformly in starts. It is at least \(A^{-1}\exp[-(J(s+h)-J(s))]\) if the start lies in the middle sixth and the endpoint must also be in the middle sixth of the true interval. In the upper bound we may widen each wall throughout the block by \(O((\log s)^{12})\) without changing \(A\) except by a fixed factor. For a terminal partial block \(\Delta J=O((\log s)^5)\).

Indeed couple the walk on the block to its variance-matched Brownian motion at the integers, with error at most \(K(\log s)^5\) except on an event of probability \(\exp[-A_1(\log s)^5]\), for any fixed \(A_1\) if \(K\) is chosen large. For the upper bound add independent Brownian bridges between integer positions, whose union tail above the same tolerance is at most \(O(h)\exp[-c(\log s)^{10}]\). On the good event, survival implies Brownian survival in a static interval of width \(w(s)+O((\log s)^{12})\), after translation as necessary. For the lower bound take the Brownian event in a static interval trimmed by \(O((\log s)^5)\), with endpoint in a fixed slightly smaller central fraction. Brownian starts and endpoints are uniformly separated from the trimmed walls, and that endpoint fraction is inside the true terminal middle sixth for large \(s\). The first Dirichlet exponent is \(C/w^2\) by the killed Brownian heat kernel. The widened/shrunken exponent differs from \(J(s+h)-J(s)\) by \(O((\log s)^{17}/w(s))=o(1)\), and \(J(s+h)-J(s)=O((\log s)^5)\). Choose \(A_1\) larger than the fixed latter exponent coefficient so coupling failure is negligible relative to the Brownian probability. This proves the claimed upper and lower bounds.

We will use widths for which \(J(t)\le A t^{1/3}\), with \(A\) independent of \(N,t\). Up to checkpoint or terminal time \(k\), the number of full blocks is then \(O(k^{1/3}/(\log k)^5)\): each full block uses a fixed positive amount of \(\int_N^k (\log t)^{-5}\,dJ(t)\), which by integration by parts and the bound on \(J\) is \(O(k^{1/3}/(\log k)^5)\). The last assertion follows directly by bounding \(\int_N^k t^{-2/3}/(\log t)^6\,dt\) by \(O(k^{1/3}/(\log k)^6)\). All constants in this paragraph can be chosen uniformly once the width bounds are fixed.

## 2. Secondary recurrence: Riccati collapse and weighted cut

Let \(G(t)=c_*t^{1/3}-aD_2(t)\), with \(a>c_*\), and fix \(0<\rho<a/(3b)-1/2\). Starting at a large integer \(N\), solve
\[
              w'=G'-C/w^2+\rho b\,t^{-2/3}/(\log t)^2,\qquad
              w(N)=2bN^{1/3}.                                           \tag{2}
\]
To see collapse by time \(N^{A_0}\) with \(A_0\) fixed, put \(s=\log t\), \(z=w/(bt^{1/3})\). Then
\[
 \frac{dz}{ds}
   = -\frac{(z-1)^2(2z+1)}{6z^2}
       -\frac{a/(3b)-\rho}{s^2}+\frac{2a/b}{s^3}.
\]
For \(s\ge\log N\) large this is bounded above by the first displayed term minus \(\alpha/s^2\) for some \(\alpha>1/2\). It decreases from 2 and reaches \(1+\eta\) in bounded \(s\)-time for any small fixed \(\eta>0\). On \(|z-1|\le\eta\) bound the first term by \(-q(z-1)^2\) with \(q<1/2\) sufficiently close to \(1/2\) that \(q\alpha>1/4\). Then \(y=s(z-1)\) obeys
\[
           \frac{dy}{d\log s}
               \le y-qy^2-\alpha
               =-q(y-1/(2q))^2-(\alpha-1/(4q)).
\]
The integral of the reciprocal of the positive quadratic on the right over all of \(\mathbb R\) is finite, bounding the time spent in the strip in the \(\log s\) clock. Thereafter the first term in \(dz/ds\) is bounded above by a negative constant on \(0<z\le1-\eta\), so collapse takes another bounded \(s\)-time. Local continuation as long as \(w>0\) justifies the claimed cutoff.

By (2), for some \(d_0>0\) and all large \(N\),
\[
 G(t)-w(t)-J(t)
   =G(N)-w(N)-\rho b\int_N^t u^{-2/3}(\log u)^{-2}du
   \le -d_0(N^{1/3}+D_2(t)).                                             \tag{3}
\]
Here \(G(N)-w(N)\le-bN^{1/3}/2\) eventually, and \(D_2'(t)\le\frac13 t^{-2/3}/(\log t)^2\) with \(D_2(N)=o(N^{1/3})\). Stop at the first real \(\tau\) when \(w(\tau)=\eta_0D_2(\tau)\), for a fixed sufficiently small \(\eta_0>0\), and put \(n=\lfloor\tau\rfloor\). Up to \(\tau\), \(w\) satisfies §1 (upper bound from \(z\le2\), derivative bound from (2)); (3) as an identity also gives \(J(t)\le A t^{1/3}\) uniformly. At the final integer \(n\), \(w(n)\le 2\eta_0D_2(n)\): the derivative bound on \([\tau-1,\tau]\cap[N,\tau]\) is \(O((\log \tau)^4/\tau^{2/3})\).

For each path retain the running maximum \(M_i=\max(0,W_1,\dots,W_i)\) from the root, and set \(r=1/\lambda-1>0\). For \(N\le k\le n\), we claim
\[
 E_Q[e^{-rM_k};\ M_i-W_i\le w(i)\ \text{for all }N\le i\le k]
            \le \exp\{-J(k)+o(D_2(k))\},                                  \tag{4}
\]
with a uniform little-oh as \(N\to\infty\). For \(M_k\ge H k^{1/3}\), the weight alone is sufficient if \(H\) is larger than \((A+1)/r\), where \(J(k)\le A k^{1/3}\). Otherwise bin \(M_i\) for \(N\le i\le k\) in multiples of \(B_k=(\log k)^{12}\). The number of possible bin changes is at most \(O(1+k^{1/3}/B_k)\) since \(M_i\) is nondecreasing. Their schedules, including the initial bin at time \(N\), have log-cardinality \(O((1+k^{1/3}/B_k)\log k)\); for example encode the first time each integer bin is reached or crossed, including bins skipped in one jump. For a fixed schedule, away from a bin change the walk must stay between \(B_k j-w(i)\) and \(B_k(j+1)\), with \(j\) constant on that block. Use the upper §1 bound on full blocks not touching a change. Since \(k\le N^{A_0}\), \(B_k=O((\log s)^{12})\) for every block start \(s\ge N\), a permitted widening. Conditioning on the time-\(N\) walk position does not change the uniform block bound; the preceding history can be discarded. For each change, omit at most two blocks, costing \(O((\log k)^5)\) per omission in \(J\), including the possibly partial last block. Full block constants contribute \(O(k^{1/3}/(\log k)^5)\), and discarded costs are \(O((\log k)^5+k^{1/3}/(\log k)^7)\). The schedule entropy is smaller. All are \(o(D_2(k))\) uniformly for \(k\ge N\). This proves (4).

Cut at the first integer \(k\in[N,n]\) when \(M_k-W_k>w(k)\), or at \(n\) if there is no such crossing. Equation (2) of the leading-phase note bounds \((1+R_\omega)^{-1}\) by the sum of \(e^{-M_k/\lambda}\) on this finite cut. Use tilted density \(e^{W_k-\beta k}\) to take expectations. At the time-\(N\) cut the tilted score after canceling the level factor \(e^{\beta N}\) is at most \(e^{G(N)-w(N)}\). At any first crossing \(k>N\), \(e^{W_k-M_k/\lambda}\le e^{-w(k)}e^{-rM_{k-1}}\); the preceding history is bounded by (4) at \(k-1\). The one-step error \(J(k)-J(k-1)=O((\log k)^4/k^{2/3})\) is negligible. Thus the annealed score at depth \(k\) is at most \(\exp[G(k)-w(k)-J(k)+o(D_2(k))]\), exponentially small in \(N^{1/3}+D_2(k)\) by (3). For uncut endpoints the expected score is at most \(\exp[G(n)-J(n)+o(D_2(n))]\), of the same order if \(2\eta_0<d_0/2\). The sum over at most \(N^{A_0}\) depths tends to zero. This proves electrical recurrence.

## 3. Secondary transience: exactly tilted weights

Now choose \(0<d<11b-\gamma\), and set
\[
    U(t)=-dD_3(t),\qquad
    w(t)=bt^{1/3}(1+1/\log t),\qquad L(t)=U(t)-w(t).
\]
Use the corridor \([L(t),U(t)]\) from a large integer \(N\) and the §1 full-block checkpoints \(m_0=N,m_{j+1}=m_j+\lfloor w(m_j)^2(\log m_j)^5\rfloor\). At checkpoints restrict to the middle sixth. Let \(q_j(x)\) be the \(Q\)-probability of a good block, with start \(x\) in that middle interval at \(m_j\); (uniformly there)
\[
                 q_j(x)\ge a_j=A^{-1}e^{-[J(m_{j+1})-J(m_j)]}            \tag{5}
\]
for a fixed \(A\ge1\). This width and both walls satisfy §1, and \(J(t)=O(t^{1/3})\). The initial states at all level-\(N\) vertices can be set within their middle interval on a finite positive-probability event by the two-support-point construction of the leading-phase note. Condition on such a fixed prefix.

On a ray, a good block from \(m\) to \(n\) receives factor
\[
                 \frac{e^{\beta(n-m)+W_m-W_n}\mathbf1_{\rm good}}
                      {q_j(W_m)}.                                      \tag{6}
\]
An earlier failed block makes the product zero. By the tilt identity these factors have conditional mean one under the original label law. Integrate their product through checkpoint \(m_l\) against a probability \(\mu\) on the boundary of finite (1)-energy to obtain \(Z_l\), with mean one.

To bound a pair, suppose the paths split at \(k\) inside a common block \([m_j,m_{j+1})\). Later complete blocks cancel in the conditional expectation, and the two split-block suffixes can be tilted separately. Let \(q_{k,m_{j+1}}(W_k)\in[0,1]\) be the tilted probability of the required suffix given the shared prefix. Squaring the two weight factors before \(k\) and tilting once on the common path \([N,k]\) leaves exactly the exponential
\[
                         e^{\beta(k-N)+W_N-W_k}.
\]
In the remaining tilted expectation, every fully shared block has factor \(\mathbf1_{\rm good}/q_i^2\). The split block has factor \(\mathbf1_{\rm good\ prefix}\,q_{k,m_{j+1}}(W_k)^2/q_j(W_{m_j})^2\). Bound one inverse \(q_i\) per block by \(a_i^{-1}\), and use \(q_{k,m_{j+1}}^2\le q_{k,m_{j+1}}\). The expectation of the residual product is one, by successive conditioning on tilted good-block probabilities, including the split prefix completed with \(q_{k,m_{j+1}}\). Pull out the exponential using \(W_k\ge L(k)\) on the constrained histories. This yields the uniform conditional pair bound
\[
                   e^{\beta(k-N)+W_N-L(k)}\prod_{i\le j}a_i^{-1}.         \tag{7}
\]
If the pair shares its entire observed prefix, omit the split factor and take \(k=m_l\). If its split precedes \(N\), the conditional pair expectation is one.

For every block containing \(k\), \(J(m_{j+1})-J(k)=O((\log k)^5)\) by §1. Summing (5), using the block count and the expansion obtained by differentiating the following expression, gives
\[
\begin{split}
 \log\prod_{i\le j}a_i^{-1}
   &\le J(k)+O\big(k^{1/3}/(\log k)^5+(\log k)^5\big),\\
 J(k)&= k^{1/3}\left[\frac b2-\frac b{\log k}
                 -\frac{3b}{2(\log k)^2}-\frac{11b}{(\log k)^3}\right]
                  +O(D_4(k))+O_N(1).
\end{split}
\]
For the second identity, \(C/w(t)^2=(b/6)t^{-2/3}
(1-2/\log t+3/\log^2 t-4/\log^3 t+O(\log^{-4}t))\), since \(b^3=6C\). Hence adding \(w(k)-U(k)=-L(k)\) gives
\[
                J(k)-L(k)
     = c_* k^{1/3}-c_*D_2(k)-(11b-d)D_3(k)+O(D_4(k))+O_N(1).
\]
As \(11b-d>\gamma\), the error budgets and the bounded conditioned \(W_N\) are absorbed by (1) times a fixed constant in (7). Thus \(E Z_l^2\) is bounded uniformly by a fixed multiple of \(I_{(1)}(\mu)\), conditionally on the chosen prefix. The second moment method and local finiteness produce a corridor ray with positive probability. Its resistance is finite because \(S(v_k)\ge (d/\lambda)D_3(k)\) eventually; transience is a tail event as before.

For a spherically symmetric tree the energy of its uniform boundary measure is the sum of consecutive kernel increments divided by \(|T_n|\), plus the root value. This converges at a strict smaller deficit coefficient by the \(D_2(n)\) gap, and at secondary equality with \(o(D_3(n))\) error by choosing \(\gamma>0\) and using the \(D_3(n)\) gap. This proves the stated scope without a claim about a further critical remainder.

