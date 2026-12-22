# Three simultaneous favorite sites occur infinitely often for persistent walks

For every \(0<\lambda<1\), the symmetric nearest-neighbor walk whose direction stays unchanged with probability \(\lambda\) has exactly three favorite sites infinitely often almost surely. They can be taken to be consecutive, and at those instances the walk arrives at the left endpoint from its left. Count visits after time zero, as in the original problem.

This complements [Ghosh–Noren–Roitershtein, JMAA 501 (2021), Introduction](https://pmc.ncbi.nlm.nih.gov/articles/PMC8057711/#S1), who discuss the two- and three-favorite problems for the persistent model. It extends [Ding–Shen, Ann. Probab. 46 (2018), three favorites for the simple walk](https://arxiv.org/pdf/1612.01983), from whom we use the height-by-height second moment and local profile surgery strategy. The [persistent favorite-site transience proof](ghosh-noren-roitershtein-persistent-favorite-sites-sharp-escape.md) supplies the prerequisite for the tail argument. This note does not prove that four favorites are eventually absent.

There is a literal discrepancy in [Ghosh–Noren–Roitershtein, equations (8)–(9)](https://pmc.ncbi.nlm.nih.gov/articles/PMC8057711/#S2): their intermediate left-side process assigns the first episode the same offspring law as subsequent episodes. For example, take first hitting site \(2\) (\(k=0\)); the probability of zero downcrossings from \(1\) to \(0\) is \(\lambda\), since the first arrival at \(1\) is from the left. The printed intermediate process gives \(1-\lambda\) at that transition. The correct first-episode law is geometric with success probability \(\lambda\), as derived below. This observation concerns that representation, not a counterexample to their conclusion about four favorites.

## 1. Exact local episodes and the estimates needed on their kernels

Write \(q=1-\lambda\), \(\kappa=q/\lambda>0\). An arrival at a site with velocity \(+1\), followed up to its eventual exit to the left, makes a number \(\zeta\) of right excursions from that site, with
\[
  \mathbb P(\zeta=0)=q,\qquad
  \mathbb P(\zeta=j)=\lambda^2q^{j-1}\quad(j\ge1).
\tag{1}
\]
Indeed the first step goes left with probability \(q\); upon a right excursion the return direction is \(-1\), so thereafter the probability of exit left on each trial is \(\lambda\). If the initial arrival velocity is already \(-1\), the number of right excursions instead has law \(I\) with \(\mathbb P(I=j)=\lambda q^j\), \(j\ge0\). Reflect to exchange directions. These laws are not identical unless \(\lambda=1/2\). Their means are \(1,\kappa\), and their variances are \(2\kappa,\kappa(1+\kappa)\), respectively.

One can realize the walk by independent instruction stacks at each site, with a fresh \(\operatorname{Bernoulli}(\lambda)\) coin for whether to keep the incoming sign on each departure. Each return direction within one of the above episodes is forced by the excursion side. Thus the episode counts are measurable in consecutive disjoint pieces of the *one site's* stack, cut at a local stopping index; they are independent with the stated laws, and stacks at distinct sites are independent. Recurrence, established by the Brownian embedding in the [transience proof, §3](ghosh-noren-roitershtein-persistent-favorite-sites-sharp-escape.md), makes all the requisite recurrent excursions return. For clarity all probabilities through the second moment below use the law conditioned on the first step being to the right; the remaining stack entries stay independent.

Stop at the \((k+1)\)-st upcross into \(x\ge1\). Let \(d(y)\) count downcrosses \(y+1\to y\) up to this stop. Then \(d(x-1)=k\). To the right, at each \(y\ge x\), the \(d(y-1)\) completed episodes are arrivals from the left followed by an eventual left departure, so conditionally
\(d(y)=\sum_{j=1}^{d(y-1)}\zeta_j\). The final arrival into \(x\) starts no completed episode. Between \(x-1\) and 1 we instead reveal \(d(y-1)\) from \(d(y)\) for \(1\le y<x\): there are \(d(y)\) episodes started by arrivals from the right and one initial episode started from the left, all followed by a right departure. Thus
\[
 d(y-1)=I+\sum_{j=1}^{d(y)}\zeta_j .
\tag{2}
\]
At \(y=0\) the initial right departure is fixed, so the first-episode addition is zero. At negative sites continue with ordinary critical branching as at \(y=0\), by revealing farther to the left. Independence of the right and left fields from the determined boundary \(k\) follows directly from disjoint stacks. In terms of \(d\), the local time at a site \(y\) at this stop is \(d(y-1)+d(y)+1_{\{0<y\le x\}}\).

Let \(P(i,j)=\mathbb P(\sum_{\ell=1}^i\zeta_\ell=j)\); include \(P(0,\cdot)=\delta_0\). For all \(i,j\ge1\),
\[
 P(i,j)=q^{i+j}\sum_{\ell=1}^{\min(i,j)}
       {i\choose \ell}{j-1\choose\ell-1}(\lambda/q)^{2\ell},
               \qquad P(i,0)=q^i.
\tag{3}
\]
For \(i_1<i_2\), the likelihood ratio \(P(i_1,j)/P(i_2,j)\) is nonincreasing in \(j\). To see this for \(j\ge1\), write it as \(q^{i_1-i_2}\) times the average of the decreasing ratio \({i_1\choose\ell}/{i_2\choose\ell}\) (zero beyond \(i_1\)) under the weights of the sum for \(i_2,j\). Increasing \(j\) increases those weights in likelihood-ratio order, since the ratio \({j\choose\ell-1}/{j-1\choose\ell-1}=j/(j-\ell+1)\) increases in \(\ell\) on the shared support and any new \(\ell\) is larger. The \(j=0\) ratio is \(q^{i_1-i_2}\), an upper bound on the others, and \(i_1=0\) is immediate. The same decreasing-ratio statement holds when \(I\) is added to both sums: the ratio at \(j\) equals the weighted average of \(P(i_1,\ell)/P(i_2,\ell)\) over \(\ell\le j\) with weights \(P(i_2,\ell)q^{-\ell}\), so adding higher indices can only decrease it.

Use the lattice local central limit theorem for the span-one law (1): for \(i,j=h/2+O(\sqrt h)\), \(P(i,j)\asymp_\lambda h^{-1/2}\), uniformly in each fixed central strip. Also
\[
  P(i,j),\quad \mathbb P\big(I+\textstyle\sum_{\ell=1}^{i-1}\zeta_\ell=j\big)
        \le \frac{C_\lambda}{\sqrt{1+i+j}}
\tag{4}
\]
for the defined arguments (second bound \(i\ge1\)). The second bound also holds after adding one to that random variable. A global \(C/\sqrt{i}\) bound for the sum follows from the same local CLT or Fourier inversion; convolution does not increase its maximal atom. For \(j>2i+O(1)\), Chernoff's bound at a fixed small positive parameter gives \(O(e^{-cj})\) for both laws. This proves (4), absorbing bounded \(i\).

For the process \(Z\) of (2) started at \(z=H-\Theta(\sqrt H)\), let \(\tau=\inf\{j\ge0:Z_j\ge H\}\). Then
\[
 \mathbb E_z\sum_{j<\tau}(1-Z_j/H)\ \ge c_\lambda\sqrt H
\tag{5}
\]
uniformly when \((H-z)/\sqrt H\) is in a fixed compact subset of \((0,\infty)\). Indeed the overshoot has \(\mathbb E_z (Z_\tau-H)^2=O_\lambda(H)\): by the ratio order above, the one-step conditional overshoot given crossing \(H\) is stochastically maximized at input \(H-1\), whose crossing probability is bounded below by the CLT and whose centered variance is \(O(H)\). The stopped exit time has a geometric tail for each fixed \(H\), since \(I\) alone can cross. The two exact single-step drifts are
\[
 \mathbb E(Z_{j+1}-Z_j\mid Z_j)=\kappa,\qquad
 \mathbb E(Z_{j+1}^2-Z_j^2\mid Z_j)=4\kappa Z_j+2\kappa^2+\kappa.
\]
Stop these identities by truncation, using the overshoot moment to dominate the terminal state and the geometric tail to dominate the occupation sum. Consequently the left-hand side of (5) equals
\[
 \left(1+\frac{2\kappa^2+\kappa}{4\kappa H}\right)
   \frac{\mathbb E(Z_\tau-z)}{\kappa}
     -\frac{\mathbb E(Z_\tau^2-z^2)}{4\kappa H}
   =\frac{\mathbb E(Z_\tau-z)}{2\kappa}+O_\lambda(1).
\]
The last equality uses the \(L^2\) overshoot and \(H-z=O(\sqrt H)\); \(\mathbb E(Z_\tau-z)\ge H-z\) gives (5). For ordinary critical branching started at \(z<H\), the probability to stay below \(H\) forever is at least \(1-z/H\), by the nonnegative martingale maximum inequality.

## 2. First moment and fixed-height surgery

For sufficiently large integers \(h\) use the window \(k\in J_h=[(h+\sqrt h)/2,(h+2\sqrt h)/2]\cap\mathbb Z\). Let \(A(h,x,k)\) be the event that at the stop just used the only favorites are \(x,x+1,x+2\), all of height \(h\). Write \(j=h-k-1\). The three specified right transitions are from \(d(x-1)=k\) to \(d(x)=j\), \(d(x+1)=k+1\), \(d(x+2)=j\). Each transition has probability at least \(ch^{-1/2}\). For the rest on that side force the critical process from \(j\) to stay below \(H=\lfloor h/2\rfloor\), costing at least \(c/\sqrt h\).

On the left, for \(x\ge2\) force the first step of the process (2) to some \(z\in[H-4\sqrt h,H-3\sqrt h]\), an event of probability bounded below: sum the local CLT over this initial range and use \(I=0\). It ensures \(k+z+1<h\). For the next \(m=x-2\) steps require the process to stay below \(H\); from its terminal state \(Z_m<H\) force the remaining critical left process to stay below \(H\), costing at least \(1-Z_m/H\). Every other site then has local time strictly less than \(h\), because the sums of two such counts plus any unit offset are at most \(2H-1<h\) or \(2H-1=h-1\). Summing over \(x\ge2\) is exactly the expected weighted occupation (5). Thus \(\sum_x\mathbb P(A(h,x,k))\ge ch^{-3/2}\); there are \(\asymp\sqrt h\) possible \(k\). If \(N_M\) counts all the \(A(h,x,k)\) up to height \(M\), then \(\mathbb E N_M\ge c\log M\).

To control joint events, fix a profile \(d\) from \(A(h,x,k)\). Lower each of \(d(x+1),d(x+2)\) independently by an integer between \(1\) and \(\lfloor\sqrt h\rfloor\), changing nothing else. The modified profiles stop at the same upcross count and have only \(x\) at height \(h\); all others are strictly lower. Their events over all original profiles, \(x,k\) and decreases, for the fixed \(h\), are disjoint: such a modified stop is necessarily the first global attainment of height \(h\), and the modified profile uniquely determines its original \(x,k,d\) (the two deleted values follow from the three tie constraints). In the probability ratio only three right kernels change. The first two have a uniform positive lower ratio by the central local CLT. For the last, its unaltered output \(d(x+3)\) is at most \(k\), since the old profile at \(x+3\) had height less than \(h\). If its input \(j\) is lowered to \(j'\), the decreasing likelihood-ratio property above gives
\[
 \frac{P(j',d(x+3))}{P(j,d(x+3))}
     \ge \frac{P(j',k)}{P(j,k)}\ge c_\lambda .
\]
This handles also output zero or \(d(x+3)>j'\). The total probability of the modified cylinders is thus at least \(ch\) times the original profile probability. Disjointness by height shows in particular \(\sum_{x,k}\mathbb P(A(h,x,k))\le C/h\), so \(\mathbb EN_M<\infty\).

## 3. Second moment and restart

At each height at most one of the original triple events occurs on a path: the new arrival raises \(x\)'s local time from \(h-1\) to \(h\), and the number of favorites at a fixed maximum height is nondecreasing. Order a pair of different heights as \(h<h'\), with locations \(x,x'\), so the lower-height event occurs first.

For \(|x-x'|>3\), apply the surgery of §2 to the earlier stopped profile and keep its future path increments unchanged. By the strong Markov property of the position-direction chain, the post-stop law is unchanged: both stops are at \(x\) with incoming sign \(+1\). The future increments in downcross counts add to the first profile. Surgery changes neither the later upcross count at \(x'\) nor the three local times at \(x',x'+1,x'+2\), since the only affected sites are \(x+1,x+2,x+3\); all other later local times can only go down. Thus the later event survives. All the repaired first-stage cylinders are disjoint for fixed \(h\), and the unchanged future sets for a single repaired cylinder aggregate exactly as in the original conditional future law. For each fixed later event, the sum of its earlier joint-event probabilities at height \(h\) with \(|x-x'|>3\) is therefore at most \(C/h\) times the later event probability. Summing yields \(C(\log M)\mathbb E N_M\).

For \(|x-x'|\le3\), condition on the earlier stopped path. Write \(m=x'\). The possible later triple occurs only on the unique \(h'\)-th visit to \(m\), and only if this visit is an upcross. In the suffix, collapse each excursion right of \(m\) into one return marker at \(m\), recording its incoming sign and counting the visit. The collapsed walk until this visit, its upcross status, and its number of completed rightward excursions from \(m\) are determined by the instruction stacks in \((-\infty,m]\). If the suffix starts above \(m\), its first entrance to this half-line has incoming sign \(-1\) regardless of its duration. This projection ignores durations, not visit counts. On the upcross event, the added downcross count \(u_m\) into \(m\) equals that number of completed excursions plus one if the suffix started above \(m\), accounting for its initial entrance. Thus \(u_m\) is likewise determined without revealing the higher stacks. Reveal the higher stacks successively at \(m+1,m+2\). Given input \(u_{y-1}=i\) at site \(y\), the added count \(u_y\) has law \(P(i,\cdot)\) if the suffix started below \(y\), or started at \(y\) with the known incoming \(+1\); if the suffix started above \(y\), its one initial episode has incoming \(-1\), and the initial crossing into \(y\) itself contributes one to \(u_y\). Its law is therefore \(1+I+\sum_{\ell=1}^{i-1}\zeta_\ell\), the second kernel of (4) shifted by one. These descriptions follow from the same complete local episodes as in §1: the stop is strictly below \(y\), so all its episodes terminate by a leftward departure. No conditioning on the higher stacks occurred when identifying the candidate stop or \(u_m\).

The two tied local times \(h'\) at \(m+1,m+2\), together with \(u_m\), specify unique outputs of these two kernels. For either site \(y>m\), the sum \(u_{y-1}+u_y\) needed is at least \(h'-h\), since the later local time there is the sum of the two cumulative downcross counts, and the sum of the earlier counts is no greater than the earlier local time. Each atom in (4) therefore costs at most \(C/\sqrt{h'-h}\). This bounds the conditional probability of any later triple at the fixed site and height by \(C/(h'-h)\), without counting possible later upcross indices. There are at most seven choices of a nearby site, so summing again yields \(C(\log M)\mathbb E N_M\). Including the diagonal,
\[
   \mathbb E N_M^2\le C(1+\log M)\mathbb E N_M.
\]
Cauchy–Schwarz (or Paley–Zygmund) and the first moment now give positive probability of infinitely many of the specified triple events, even conditional on the first step being right.

Finally, discard any finite prefix. It changes counts only on a finite set of sites and only decreases the counts there. Since all full-walk favorites eventually escape from this set, the truncated suffix has exactly the same favorite set for all sufficiently late times. For the event of three favorites infinitely often, the suffix's initial position and its initial direction do not matter as labels: translation and reflection leave its favorite cardinalities invariant. Thus the event is, modulo null sets, measurable with respect to the independent direction-persistence flags after every cut, so has probability one rather than merely positive. The raw conclusion about consecutive favorites entered from the left also has probability one: for a cut, conditional suffix law is one of two orientations. Transience gives eventual identical full and suffix events for this spatially translation-invariant conclusion, and the positive-probability proof is available uniformly for both orientations by first forcing its next sign to \(+1\) (probability at least \(\min(\lambda,1-\lambda)>0\)). Martingale convergence of conditional probabilities then gives probability one. In either version each counted triple is a transition from exactly two favorites to exactly three, because the arriving site was at height \(h-1\) just before the stop and all other sites kept their counts.
