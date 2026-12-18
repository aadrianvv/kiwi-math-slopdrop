# Both principal moment parities fail at high order in \(M/G/K\)

Research companion to [the four-moment two-server counterexample](gupta-osogami-markov-krein-four-moment-counterexample.md). In [Gupta–Osogami (2011), Conjecture 1, printed p. 345](https://doi.org/10.1007/s11134-011-9248-8), Case 2(i) predicts that the lower principal representation maximizes mean \(M/G/K\) waiting for an even number \(n\) of prescribed service moments; Case 1(ii) predicts that the lower principal representation minimizes it for odd \(n\). The [authors' report, §6](https://home.uchicago.edu/~guptav/papers/CMU-CS-11-109.pdf#page=27) states both identities for mean sojourn time, equivalently here.

**Theorem.** For every \(K\ge2\), every even \(n\ge6\) admits a bounded-support counterexample to the claimed maximum, and every odd \(n\ge7\) admits one to the claimed minimum. Each is strict at every sufficiently small positive arrival rate for an individual fixed pair of service laws. In addition for \(K=2\) the minimum fails at \(n=5\); the separate four-moment note handles the maximum at \(n=4\). We do not assert \(n=4,5\) for \(K>2\), or conclusions about monotonicity or infinite-endpoint representations elsewhere in the conjecture. The odd case has strictly positive services in both laws.

## 1. Perturbation of the exact principal law

Take \(n+2\) ordered distinct nodes \(x_0<\cdots<x_{n+1}\) and put
\[
   \sigma_i=\frac1{\prod_{j\ne i}(x_i-x_j)}.
\]
Lagrange interpolation gives \(\sum_i \sigma_i p(x_i)=0\) for every polynomial of degree at most \(n\). For even \(n=2m\) the negative coefficients are at \(i=0,2,\ldots,2m\); take \(x_0=0\) and give \(\mu\) positive weights \(w_i\) at exactly those \(m+1\) nodes. For odd \(n=2m-1\) the negative coefficients are at \(i=1,3,\ldots,2m-1\); take all nodes strictly positive and put positive weights at exactly these \(m\) nodes. In either case \(\mu\) is the specified lower principal representation on every sufficiently large compact service interval: its index is \((n+1)/2\), with the left endpoint precisely in the even case. The moment vector is interior, since a supporting nonnegative polynomial would need at least \(n+1\) zeros with multiplicities (counting the left endpoint once and internal nodes twice). Equivalently \(\mu\) uniquely minimizes moment \(n+1\), by integrating the nonnegative monic polynomial vanishing doubly at its internal nodes and singly at zero in the even case.

For small enough \(\eta>0\), \(\nu=\mu+\eta\sum_i\sigma_i\delta_{x_i}\) is a probability law with the same first \(n\) moments. With \(H_\xi(t)=\mathbb E_\xi[(X-t)_+]\) and \(J_K(\xi)=\int H_\xi(t)^K\,dt\), the first variation is
\[
 \left.\frac{d}{d\eta}J_K(\nu)\right|_{\eta=0}
        =\sum_i\sigma_i\phi_\mu(x_i),\qquad
 \phi_\mu(x)=K\int_0^x(x-t)H_\mu(t)^{K-1}\,dt.                 \tag{1}
\]
It follows by differentiating the polynomial integrand on a bounded interval. A negative derivative gives decrease for small enough positive \(\eta\); a positive derivative gives increase for every feasible \(\eta>0\) by convexity of \(J_K\) along the segment.

## 2. Clustered knots give opposite signs

Fix \(a>0\), put \(x_i=a+i\epsilon\) for \(1\le i\le5\), and take \(x_0<a\) and the nodes \(x_i>a\) for \(i\ge6\) fixed as \(\epsilon\downarrow0\). Give the principal nodes uniform positive weights, or weights uniformly bounded away from zero at every nonzero principal node. A later principal node \(x_6\) exists for even \(n\ge6\); \(x_7\) exists for odd \(n\ge7\). The affine extrapolation \(H_{\rm left}\) from just before the cluster therefore has \(H_{\rm left}(a)\ge c>0\) uniformly. On the cluster
\[
 H_\mu(t)=H_{\rm left}(t)+
           \sum_{\substack{1\le j\le5\\\sigma_j<0}}w_j(t-x_j)_+ .
\]
Since \(\phi_\mu''=K H_\mu^{K-1}\), linearize the power in the added terms and integrate twice. Uniformly on the cluster,
\[
 \phi_\mu(x)=P_\epsilon(x)+
       c_\epsilon\sum_{\substack{1\le j\le5\\\sigma_j<0}}
              w_j(x-x_j)_+^3+O(\epsilon^4),\qquad
 c_\epsilon=\frac{K(K-1)}6H_{\rm left}(a)^{K-2}>c'>0,            \tag{2}
\]
where \(P_\epsilon\) is the degree-three Taylor polynomial at \(a\) of the twice-integrated affine-account power, matching the genuine value and slope at \(a\). Replacing the linearization coefficient \(H_{\rm left}(t)^{K-2}\) by its value at \(a\) costs \(O(\epsilon^2)\) before integration, as does the quadratic error in the added terms. The analytic-part Taylor error is \(O(\epsilon^4)\), and the coefficients of \(P_\epsilon\) stay bounded. For \(K=2\) (2) is exact since the power is linear and \(c_\epsilon=1/3\), with no need of a later atom, including odd \(n=5\).

Subtract \(P_\epsilon\) in (1), by moment cancellation. Outer-node contributions are \(O(1)\). Put \(D_{\rm out}=\prod_{j\notin\{1,\ldots,5\}}(a-x_j)\). Then
\[
 \sigma_i=\frac{\epsilon^{-4}}{4!D_{\rm out}}
                (-1)^{5-i}\binom4{i-1}+O(\epsilon^{-3}),
                \quad1\le i\le5.
\]
The remainder in (2) and this weight correction contribute only \(O(1)\) after subtraction. With coefficients \(1,-4,6,-4,1\), the sums of \((i-j)_+^3\) over \(i=1,\ldots,5\), at \(j=2,3,4\), respectively equal \(1,4,1\); at \(j=1,5\) they vanish. The first variation in (1) is thus \(1/\epsilon\) times a coefficient bounded away from zero with the sign of \(D_{\rm out}\), plus \(O(1)\). For even \(n\) the negative cluster knots are \(2,4\), and there are \(n-4\) outer nodes to the right, an even number. Hence \(D_{\rm out}>0\), giving increase. For odd \(n\) the negative cluster knots are \(1,3,5\), the middle one contributes, and \(n-4\) is odd. Hence \(D_{\rm out}<0\), giving decrease. This includes odd \(n=5,K=2\) by the exact linear formula (2).

The even competitor can be made strictly positive. Pick \(\eta=\eta_\epsilon>0\) so that \(\eta|\sigma_0|\le1/4\), and \(\eta|\sigma_i|\le1/(4m)\) at all other negative nodes. Give \(\mu\)'s zero atom weight \(w_0=\eta|\sigma_0|>0\) and divide its remaining mass equally among the \(m\) nonzero principal nodes. Their weights are at least \(3/(4m)\) uniformly, so the sign proof still applies. Then \(\nu\) has no zero atom.

## 3. Positive load

For bounded services of support \([0,B]\) and fixed \(K\), the Palm/busy-cluster proof in the base note gives \(\mathbb EW_\xi(\lambda)=(\lambda^K/K!)J_K(\xi)+O_{B,K}(\lambda^{K+1})\). Fix the nodes, laws and \(B\) after the construction. The strict sign of \(J_K(\nu)-J_K(\mu)\) determines the strict stationary mean-wait comparison at all sufficiently small positive rates. The common mean transfers this to the report's sojourn-time formulation. No exact literature overlap was found beyond the original conjecture and its credited light-traffic results for two and three moments.