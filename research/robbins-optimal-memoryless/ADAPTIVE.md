# A deterministic gap of more than 0.01 in Robbins' problem

This is a companion to [*The optimal memoryless rule in Robbins’ expected-rank problem*](PROOF.md). The unrestricted limit is **not** determined here.

We give an adaptive strategy in the unit-intensity Poisson problem whose expected rank is below $2.31651$. In particular, if $V_n$ denotes the unrestricted finite problem,
$$
 \sup_n V_n\le 2.31651,\qquad
 \liminf_{n\to\infty}(V_n^{\rm mem}-V_n)>0.01008 .
$$
The second claim uses the companion's memoryless lower bound $2.32659907645$. The first holds by simulating successive Poisson cells conditional on their observed minima, as in the companion's Section 4, now keeping the simulated history across cells. This is feasible because cell configurations are independent and rank among minima is no worse than the rank of the point accepted in the selected cell. An independent seed can be eliminated by taking the infimum over its deterministic realizations.

[Gnedin (2007), Proposition 8](https://arxiv.org/pdf/0705.2976#page=9) already proved strict improvement over memoryless rules. The policy below is motivated by the additive continuation accounting and one-step policy improvement in recent work by Mazzella and [Meng (2026), §2 and §4](https://hexagonmath.org/pdf/2611.01462v1#page=4). This gives a rigorous quantitative result on [Bruss’s question about beating the memoryless benchmark](https://aixiv.online/problems/brusss-question-on-beating-memoryless-bound-in-robbins-problem). Recent statistical estimates around $2.307$ are numerically better; our aim is a **deterministic** quantitative guarantee without any sampling or confidence qualification. We make no priority claim for the idea of policy improvement.

## 1. Strategy

Use
$$
 M=12,\quad T=40,\quad a=61/50,\quad r=16/15,\quad h=1-1/r=1/16,
 \quad m=1-h/2.
$$
Write $y_j=a r^j$ for $0\le j\le M$, $Y=y_M$, $\delta_j=y_{j+1}-y_j$, and $b_j=(y_j+y_{j+1})/2$ for $0\le j<M$.

At the start of stage $i$, the time is $1-r^{-i}$. Use normalized coordinates $s=r^i(t-1+r^{-i})$ and $p=r^{-i}x$ for time and score. Thus the remaining strip has unit time duration and unit intensity; the next slice is $0\le s<h$. At the next stage the old scores are divided by $r$.

For $i=0,\ldots,T-1$, decisions are made from the $M$ occupancy bits $z_k$ indicating whether at least one earlier point has current normalized score in $[y_k,y_{k+1})$. All prior scores are observable; the bits are the only summary needed **for the decision at this stage**, not a claim that only $M$ bits suffice for maintaining the history. Given the bits choose $l\in\{0,\ldots,M\}$ by the formula below. Accept the first point of the slice with $p<y_l$; if none qualifies, proceed to the next stage. At stage $T$, switch permanently to the memoryless rule $p<2/(1-s)$ in the remaining normalized strip. This last rule stops almost surely.

Here is the complete deterministic choice table in formula form. The particulars are just a choice of rule; the bound does not require that any approximations used to suggest it be accurate. Define
$$
 K(p)=\begin{cases}
 1-p/3,&0\le p\le2,\\
 4/(3p^2),&p>2 .
 \end{cases}
$$
With $H=r^i-1$, $x_j=m b_j$, set
$$
 \begin{split}
 C_{j,-1}&=x_j-4/3-K(x_j)-4H/(3Y)
        +\frac{m r^i}6(a-2r^{-i})_+^2,\\
 C_{jk}&=(1+H\delta_k/2)
  \left({\bf1}_{k<j}+\tfrac12{\bf1}_{k=j}-K(x_k)\right),\quad 0\le k<M,\\
 D_j&=\left\lfloor2^{60}\delta_j C_{j,-1}\right\rfloor
       +\sum_{k=0}^{M-1}z_k\left\lfloor2^{60}\delta_j C_{jk}\right\rfloor .
 \end{split}
$$
Take the *smallest* minimizer of $\sum_{0\le j<l}D_j$, including $l=0$ with empty sum. All floors are rational arithmetic. The rule compares a representative immediate cost to an approximate continuation cost; the verification below instead computes a rigorous bound on its actual cost.

## 2. Exact finite forward accounting

For every surviving mask, keep the following **unconditional weighted** entries: expectation of the listed quantity times the event of survival to this stage with this mask.
$$
 w:1,\qquad
 u:\#\{p<a\},\qquad v:\sum_{p<a}(a-p),\qquad
 n_j:\#\{p\in[y_j,y_{j+1})\}.
$$
At the beginning $w=1$ at the zero mask, and all other entries vanish. Old points above $Y$ have not entered any earlier decision or recorded band: in original units the upper band edge increases with $i$. They form an independent Poisson process of intensity $H$ in current score units. Conditional on the bin counts and past occupancy and survival events, points in any current active bin have uniform position in that bin for purposes of their expected sum. This follows by partitioning past slices by the fixed geometric original-score grid $[a r^j,a r^{j+1})$: decisions and survival depend only on counts of full cells, never on a position inside a cell. In particular the active-bin score sums have weighted means $b_j n_j$.

Fix a mask choosing $L=y_l$ and set $P=e^{-Lh}$. For a realized history, the density of the first accepted point $(s,p)$ in the slice is $e^{-Ls}ds\,dp$ on $[0,h)\times[0,L)$. Rejected points earlier in the same slice cannot be smaller. The conditional expected rank is $1+(1-s)p$ plus the number of smaller scores from previous slices. Integration in $p$ gives $L+(1-s)L^2/2$ plus the sum of $(L-p_{\rm old})_+$ over old scores. Integrating in $s$ and averaging over the mask gives this contribution to the unconditional cost:
$$
 \frac{(1+L)(1-P)+hLP}{2}\,w+
 \frac{1-P}{L}\left[(L-a)u+v+\sum_{j<l}(L-b_j)n_j\right].
 \tag{1}
$$
For the surviving part multiply the whole state vector by $P$. There are no new scores below $L$; in each active bin $j\ge l$ add an independent Poisson number of mean $h\delta_j$. The following operation performs each addition on a weighted vector, with arbitrary Poisson mean $\rho$:

* If bit $j$ is already set, keep the vector and add $\rho w$ to $n_j$.
* Otherwise split into a zero-arrival vector $e^{-\rho}$ times the old vector, keeping the bit clear, and a positive-arrival vector $(1-e^{-\rho})$ times the old vector, setting the bit. Add $\rho w$ to $n_j$ of the latter, using the *unsplit* mass $w$.

The identity used in the second case is $\mathbb E[N{\bf1}_{N>0}]=\rho$. These updates are linear and can be added when masks merge. Group masks by their initial decision $l$ until the appropriate bin updates are complete.

Now change scale. Bin zero enters the low region and all other active bins move down one index. Shift the mask right and replace
$$
 (w,u,v,n_0,\ldots,n_{M-1})\ \mapsto\
 (w,u+n_0,ah u+v/r+(a-b_0/r)n_0,n_1,\ldots,n_{M-1},0).
 \tag{2}
$$
In the newly revealed top bin use the same Poisson-addition operation with mean $(r^{i+1}-1)\delta_{M-1}$, covering the whole past up to the new stage. This is independent of every preceding update. The stage is complete.

## 3. Terminal contribution and certificate

For the terminal rule $p<2/(1-s)$, the remaining time fraction $z=1-s$ at selection has density $2z$ on $[0,1]$, and the selected score conditional on $z$ is uniform on $[0,2/z]$. Its tail probability above a given old score $p$ is exactly $K(p)$ as in Section 1. Its mean rank considering only points in this remaining strip is $7/3$: in the companion's formula (3) the rule has $c=1/2$ and $A_c=1+z/3$. Thus add for each final mask
$$
 \left(\frac73+(r^T-1)\frac4{3Y}\right)w+(1-a/3)u+v/3+
 \sum_j n_j\,\frac{I(y_{j+1})-I(y_j)}{\delta_j},
 \tag{3}
$$
where $I(x)=x-x^2/6$ up to $2$ and $I(x)=2-4/(3x)$ thereafter. In fact $I'=K$, and the first coefficient uses $\int_Y^\infty K(p)\,dp=4/(3Y)$ for the unobserved high scores. This completes the exact expression.

Run **python3 check_adaptive.py** (standard library). The decision table uses exact rational coefficients and integer floors; the Gray-code traversal merely flips the indicated occupancy bit and updates the increment sums. The evaluator uses upper bounds rounded upward in units $10^{-24}$ for every nonnegative coefficient and product, comparing neither approximate costs nor approximate masses to choose actions. All coefficients in (1)–(3) and the mass transfers are nonnegative, so entrywise upper bounds remain valid after adding contributions or merging masks. For $\rho\in[0,4]$ (checked at each call), bound $\exp(-\rho/8)$ by its alternating Taylor sums of degrees 19 and 20, raise both bounds to the eighth power, and use the lower bound for the complementary probability. This uses only rational arithmetic. The reported upper bound is
$$
 \frac{2316505440060689135492503}{10^{24}}<2.31651.
$$
No claim of optimality is made for this rule.

