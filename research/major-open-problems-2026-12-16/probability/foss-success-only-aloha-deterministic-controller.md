# A deterministic controller attains success-only ALOHA capacity

Foss, [*Some open problems related to stability* (2009), §6](https://arxiv.org/html/0909.0462#S6), asks for a stable slotted multiple-access protocol when every backlogged packet independently transmits at the same slot probability \(p_t\), the only public feedback bit \(J_t\) records exactly one transmission, and the next probability uses only \((p_t,J_t)\). Foss–Hajek–Turlikov, [*Doubly Randomized Protocols for a Random Multiple Access Channel with “Success–Nonsuccess” Feedback* (2016), Theorem 1](https://hajek.ece.illinois.edu/Papers/FossTurlikovHajek15.pdf#page=4), already solve the existence/capacity problem when the controller can use a fresh public random coin as well. They also record the known upper capacity \(e^{-1}\) for common-probability protocols. The result below removes that second randomization. It does not remove the independent transmission coins intrinsic to the model, and says nothing about stability at equality. Earlier [Turlikov–Foss (2010)](https://doi.org/10.1134/S0032946010020067) delayed-interval protocols use arrival-time information to let only selected packet cohorts compete; their [original source, §2.2](https://tvims.nsu.ru/oldSite/foss/Turlikov_Foss_2009.pdf#page=4) makes that distinct information model explicit. Targeted searches of success-only deterministic public controllers found no exact prior for the following two-slot construction.

**Theorem.** Given \(0<\lambda_0<\lambda_1< e^{-1}\), there is a deterministic Borel map \(p_{t+1}=F(p_t,J_t)\) giving the exact public-state chain \((N_t,p_t)\) one accessible positive recurrent aperiodic class, with total-variation convergence to its unique invariant law from every initial state for every iid law of nonnegative integer arrivals with mean \(\lambda\in[\lambda_0,\lambda_1]\). No variance assumption, packet age, auxiliary test packet, backlog observation, hidden state beyond the public \(p_t\), or fresh controller randomness is used. This includes Foss's Poisson input. The same \(F\) works throughout the given interval. The strengthening is the deterministic restriction, not an uncredited new solution of the randomized problem.

## 1. Public-state protocol

For irrational \(\beta\in(0,1)\) and positive integers \(C,D\) with \(D\ge2\), define
\[
  p^0_s=\beta/s,\qquad 
  p^1_{s,j}=1/(s+(1+j)/3),\qquad s\in\{1,2,\ldots\},\quad j\in\{0,1\}.
\]
The irrational first-slot states and rational second-slot states are disjoint, and in each family their labels are recovered uniquely from the probability. In a first slot with \(p^0_s\), after observing \(j\), normally go to \(p^1_{s,j}\). The sole exception is that at \(s=1\) a first-slot success returns immediately to \(p^0_1\). In a second slot with \(p^1_{s,j}\), after observing \(k\), go to \(p^0_{s'}\) where
\[
        s'=\max\{1,s+C(2-j-k)+CD(j-k)\}.
 \tag{1}
\]
Set \(F(p,j)=p^0_1\) for unlisted \(p\), permitting arbitrary \(p\in[0,1]\) initially. These prescriptions define a Borel map of the two public values alone; the second-slot state encodes the previous feedback, not an extra input. Physically each slot still uses independent Bernoulli transmission decisions at its exact public probability. The one-slot exception will ensure aperiodicity, and the other rounds have length two.

## 2. Uniform drift, including the two axes

Read the pair \((n,s)\) at first slots. Let \(\Delta N,\Delta S\) be the changes to the next first slot. Given backlog \(n\) and probability \(p\), the success probability is \(Q(n,p)=np(1-p)^{n-1}\), interpreted binomially at the endpoints. The within-round backlog after the first slot is \(n-j+A_1\), with \(A_1\) the next iid arrival count. Write \(z=n/s\), \(g(z)=ze^{-z}\), and define the continuous limiting rates
\[
 j_+(z)=\tfrac12g(\beta z),\quad j_-(z)=\tfrac12g(z),\quad j=j_++j_-,\quad
 a(z)=\lambda-j,\quad b(z)=C(1-j)+CD(j_+-j_-).
\]
These are precisely the per-slot fluid rates of the previously known randomized protocol; the new fact is that the ordered deterministic probes produce the same rates. Specifically,
\[
  \mathbb E[(\Delta N,\Delta S)\mid n,s]
       =2(a(n/s),b(n/s))+o(1)\qquad(n+s\to\infty).
 \tag{2}
\]
To verify the error uniformly, consider any diverging sequence and a subsequence on which \(n/s\) tends to \(z\in[0,\infty]\). If \(s\to\infty\) and \(z<\infty\), the first-slot success probability tends to \(g(\beta z)\). For the second slot, \((n-j+A_1)/s\to z\) in probability, independently of which of the two fixed offsets \((1+j)/3\) is used, so the unconditional success probability tends to \(g(z)\). If \(s\to\infty\) and \(z=\infty\), both success probabilities tend to zero: already \((n-1)/(s+1)\) tends to infinity, and \(\sup_{u\ge L}u e^{-u}\to0\) controls \(Q\) when \(np\) is large. If \(s\) remains bounded, necessarily \(n\to\infty\); both probabilities are bounded below away from zero, and both success probabilities again vanish. In particular the short round occurs with probability tending to zero, and if the clamp (1) acts with bounded \(s\), a success was required. Thus the effects of both conventions on the expected drift vanish, the possible skipped second arrival having finite mean. With the predictable arrival mean \(\lambda\), (1) gives (2) along every such subsequence, hence uniformly.

We give a direct smooth Lyapunov construction. Choose \(0<\ell<1<r\) so that \(g(z)>\lambda_1\) with a uniform margin on \([\ell,r]\); choose \(\beta\) sufficiently close to 1 that \(\beta r>1\) and \(j(z)>\lambda_1\) still holds with a margin there. Choose \(C\) large enough that \(C r(1-e^{-1})>\lambda_1\). For \(z\ge r\), \(g(\beta z)\ge g(z)\), hence \(a(z)-zb(z)<0\) by this choice. For \(0<z\le\ell\), \(g(\beta z)<g(z)\); on a sufficiently small fixed interval \(0\le z\le\zeta<\ell\), this gives
\[
             a(z)-zb(z)\ge\lambda_0-(1+C)z>0.
\]
On \([\zeta,\ell]\), the strictly negative \(j_+-j_-\) has a uniform margin, so taking the integer \(D\) sufficiently large makes \(a(z)-zb(z)>0\) throughout. All choices can be made from the prescribed interval alone.

Let \(u=n/(n+s)\). As functions of this coordinate (that is, at \(z=u/(1-u)\)), put \(H(u)=a+b\) and \(k(u)=(1-u)a-u b\). Extend to \(u=1\) by continuity, using \(a(\infty)=\lambda,b(\infty)=C\). The rates are smooth on the closed interval: the exponentials at \(u=1\) vanish to all orders after rational polynomial factors. Neither endpoint is a zero of \(k\), and any zero of \(k\) lies at \(\ell<z<r\), so there \(a<0\) and \(b=a/z<0\). It follows by compactness that \(H-M k^2<-\eta\) on the full interval, for some finite \(M\) and \(\eta>0\). Put \(G'(u)=-M k(u)\), \(G(0)=0\). The positive homogeneous function
\[
          L(n,s)=(n+s)\exp(G(n/(n+s)))
\]
is comparable to \(n+s\), and its directional derivative along the drift \((a,b)\) is \(e^G(H-M k^2)\), uniformly negative.

For the actual Markov chain, \(\nabla L\) is bounded and \(\|\nabla^2 L\|=O((n+s)^{-1})\) in the quadrant away from zero. The negative parts of both coordinates' round jumps are bounded; the whole jump norm is dominated by a fixed constant plus two iid arrival counts. To verify vanishing mean Taylor remainder under only a finite first moment, on jumps of norm at most \(\sqrt{n+s}\) the Hessian bound gives an error at most \(O((n+s)^{-1/2})\) times the norm. On larger jumps use the global Lipschitz bound, and uniform integrability of the dominating integrable variable. Thus (2) gives strictly negative mean change of \(L\), bounded away from zero, outside a finite set of first-slot states. The first-slot chain hits that finite set in finite expected time from every state by the stopped Foster inequality. The slot cost is at most twice the first-slot transition count.

## 3. One accessible atom and total-variation convergence

Since \(0<\lambda<1\), there is positive probability of zero arrivals, and some integer \(m\ge1\) has positive arrival probability. Every listed probability is strictly between 0 and 1. Thus a failure can always be forced with positive probability, and a success can be forced when the backlog is nonzero. At \(s>1\), a round with first failure and second success decreases \(s\) by \(C(D-1)\) down to the clamp at 1. Request \(m\) arrivals after the first slot of each such round to keep the second backlog positive. At \(s=1\) and nonzero backlog, one-slot successes followed by zero arrivals drain the queue to the atom \((N,p)=(0,p^0_1)\). Consequently from every state there is a finite positive-probability path to the atom. Over the finite Foster set one can bound the path length and its positive success probability uniformly. If a path trial fails, the expected \(L\) at the end of the bounded trial is bounded uniformly, because arrivals have finite mean and estimator increments are bounded. The Foster inequality then gives uniformly bounded expected time to regenerate in the finite set. Repeated trials show finite expected time to reach the atom, and finite expected return from the atom. This also applies to second-slot initial states, which reach a first slot after one step; unlisted initial probabilities enter the prescribed state space immediately.

For aperiodicity, a two-slot round from the atom with \(m\) arrivals after the first failure and a second-slot success followed by zero arrivals ends at \(s=1,n=m-1\). If \(m\ge2\), returning to the atom by one-slot successes with zero arrivals gives a cycle of length \(m+1\); allowing \(m\) arrivals after the first such success and then draining gives length \(2m+1\). These lengths are coprime. If \(m=1\) the same two-slot return has length 2, and using one arrival instead of zero after the second success and then draining gives length 3. Therefore the positive recurrent communicating class containing the atom is aperiodic, and every initial state reaches it almost surely. Standard countable-state Markov convergence gives the stated total-variation limit. All genuine states with a position in a two-slot round are included because position and the stored bit are exactly part of \(p\).
