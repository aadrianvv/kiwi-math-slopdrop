# STATUS: closing the last factor $\log H$ for $\nu(H)$ (work in progress)

*AI-generated research draft. It has not been peer reviewed. PROOF.md, which proves
$cH^2/\log H\le\nu(H)\le24(H+1)^2$, is unaffected by anything here.*

Source: Fox–Kravitz–Zhang, [arXiv:2506.05691](https://arxiv.org/abs/2506.05691),
§4, which asks for the growth of $\nu(H)$.

**Verdict on the remaining factor: NOT SOLVED.**

The coordinator asked for two things:

1. Referee the parts of `partials/r120-sumset-races/PROOF.md` (the planar
   construction, which claims $\nu(H)\ll H^2/\sqrt{\log H}$) that I had left
   unchecked: the upper-endpoint description, the cap transitions, and the claim
   that pairs are swallowed together. **Result:** after a careful line-by-line read
   I found no error, only minor imprecisions (§A). That draft's bound is therefore
   plausible. I have not re-derived it in a fully self-contained form, so I do not
   move it into PROOF.md.

2. Remove the $\sqrt{\log H}$ coding loss, for example by multi-level batching.
   **Result: this is impossible inside that planar family whenever the number $q$ of
   slices is $O(\log H)$, whatever the coding scheme.**
   * Theorem O below shows that a single explicit sign pattern forces at least
     $\approx\sqrt{q/2}$ cost-carrying positions per time value. So any member of the
     family realizing it has diameter at least $(1-o(1))\,H^2/\sqrt{2q}$. This is
     proved from the family's own slice formula.
   * With $q\asymp\log H$ that is exactly the $\sqrt{\log H}$ loss. Batching, using
     different supply strings for $A$ and $B$, or any other assignment of costs and
     bits cannot avoid it.
   * Inside the family, the only way left to reach $H^2/\log H$ is
     $q\asymp(\log H)^2$ slices with about $\log H$ positions per time value. That
     regime needs a new sign-coding lemma that works near information capacity (§C).
     It is stated precisely below and is open.

---

## A. Referee report on the planar construction (§4–§5 of the draft)

I checked every item below by hand against the draft's definitions: $q=s^2$,
$b=2^{8q}$, $w=\lceil H/q\rceil$, $\Delta=w+1$, $C=100q$, $M=300qk$, $m=qM$,
$n=100q$, $\alpha=\Delta/(200qk)$, $P=\lceil10\alpha k\rceil$.

* **Lower endpoints.** The formula
  $L_{j,i}=-\lfloor(i+j)/M\rfloor+g_{v-1}$ (or $0$ if $v=0$) is correct. A shift by
  one makes the indices nonnegative. One nonzero shifted index costs $g_{v-1}\le2$;
  two cost at least $2$; increasing the carry costs at least $3$.
* **Gap formula.** The gap between slice $(j,i)$ and its successor $(j+q,i-1)$ is
  $(q-j)w+g_{i+j+q-2}+f_i-1-h$. I re-derived it: the top of slice $(j,i)$ is
  $2jw+U_{j,i}+h$ and the bottom of the successor is $(j+q)w+L_{j+q,i-1}$.
  Formula (1), $\mathbf 1\{h<\max(j+q,(q-j)w+a+g)\}$, is correct, including the
  "last slice in its chain" case $h<j+q$.
* **Item 2 for $j\ge2$ and $i>3jk$.** Small indices alone reach at most
  $3jk\le M$, so an ordinary index is needed. A word with $l$ ordinary indices has
  lift at most $l-1$, since lift $l$ would force $i\le3jk-3lk-2l$. The two
  estimates (E2) and (E3) then give optimality.
  * (E3): $(l-1)(P-2\alpha k)\ge(l+1)(3b+1)$ holds because $P\ge10\alpha k$ and
    $\alpha k\gg b$. A capped term already suffices because $P-1\ge30q$.
  * (E2), cap transitions: the cap $\Delta-D_x$ drops by $3$ per $k$ until $D_x$
    reaches $30q$ at $x\approx10qk$. All prefix corrections sit at
    $x\le6qk+20<10qk$.
  * The parity change from an even prefix position $y$ (cost
    $\Delta-9r-2$) to an odd $i$ (cost $\Delta-1$) is paid for by the odd small
    index, since $C=100q\ge9r+1$ for $r<2q$.
* **Words with $-1$ indices.** Their cost of $\Delta-1$ dominates any gain; the
  only possible outcome is a tie.
* **$k\le i<2k$.** This includes the coded small positions in $[1.40k,1.45k]$,
  whose costs are at most $P$. A lift-one competitor needs an ordinary index of
  cost at least $P$ plus, by parity, either an odd small index (cost $C$) or an even
  plateau index (cost $P+C$). Here parity works because $M$ is even ($k$ is a
  multiple of $1000$). So nothing beats $-f_i$. This parity step is essential and
  it holds.
* **$1\le i<k$ and $i\in[2k,3jk]$.** The values are fixed, as claimed: a tail
  plateau index plus an untouched small index give lift one, and untouched small
  intervals cover $[2k,3jk]$ with the right parity.
* **Item 1 ($j>n$).** The representative of each residue in $[3jk-M+1,3jk]$ is at
  least $3k+1$ and is reachable at cost $0$ or $C$. An ordinary index gains at most
  one unit of lift at cost $P>C+1$.
* **Simultaneous swallowing.** Ordinary runs sit strictly between consecutive
  multiples of $3k$, so for each $j$ the threshold $3jk$ is never inside a run. The
  small run lies below $2k$ and is never swallowed. Pair partners lie in the same
  run.
* **Prefix corrections.** $D_x$ is constant on $[3rk-20,3rk+20]$ because
  $60/k<1/2$. Through $j<r$ both members read $g=1$, since they are far from the
  coding runs. At $j=r$ exactly the left member is swallowed. The telescoping bound
  (total contribution at most $3$ for $h\ge2q$) is correct.
* **Slice ordering (§5).** Lower endpoints increase by $qw-O(s)$. Upper endpoints
  increase by at least $2qw-\Delta-2$. So "count minus positive gaps" is valid.

**Minor imprecisions.**
* (E1) says "within $3b$ of $F$". For even indices the extra $+C$ is also within
  $3b$, since $C\ll b$.
* The variance bounds in the coding lemma are crude, but they suffice.
* The interval property of slices for $j\ge3$ (grouping by first letter) is only
  sketched. It is supported by the draft's exhaustive small check (2,250 cases),
  which I reran and which passes.

None of these affects the conclusion.

**Status.** No error found. The claim $\nu(H)\ll H^2/\sqrt{\log H}$ is plausible
but rests on a single careful read of an intricate argument. It needs $H\ge2^{360}$
and cannot be tested at scale.

## B. Theorem O: an obstruction inside the planar family

**Model.** Fix $q\ge3$ and $w\ge200q$. Let $\mathcal V$ be a set of positions
contained in an integer interval of length $M$. Each set $X\in\{A,B\}$ carries
* costs $f^X_x\in\mathbb Z_{\ge0}$ for $x\in\mathcal V$, and
* a bit sequence $\beta^X:\mathbb Z\to\{0,1\}$ (the bits $g-1$),

subject to $f^X_x+\beta^X_y\le w$. Put
$T^X_{x,j}=(q-j)w+f^X_x+\beta^X_{x+j+q-2}$. Suppose that for $h\in[h_0,qw]$,
$$
D(h):=|hA|-|hB|=c_0+\sum_{x\in\mathcal V}\sum_{j=1}^q\big[(T^B_{x,j}-h)_+-(T^A_{x,j}-h)_+\big]+\mathcal E(h),\tag{S}
$$
where $c_0$ is a constant and $\mathcal E$ collects the terms of a set $\mathcal X$
of exceptional positions. An exceptional position $x$ enters only through slices
$j\in S_x\subseteq[1,q]$ (with the same summand form).

*The draft's construction satisfies (S)* with $h_0=n+q+1=101q+1$. Here
$\mathcal V$ consists of the coding positions and $\mathcal X$ of the $O(q)$
prefix-correction positions. This holds by its §4–§5, even if $g^A\ne g^B$, because
$g$ enters only through the next lower endpoint and through first lower endpoints
that are constant in $h$. Positions on which $A$ and $B$ agree contribute nothing.
Slices with $j>q$ contribute nothing that depends on costs for $h>n+q$.

**Pattern.** Let $L=2^k$ be maximal with $2L\le q-1$, and let $u$ be the
Rudin–Shapiro sequence of length $L$. Put $v=(u,-u)$ on the consecutive slices
$J=[2,2L+1]$. Then $\sum v=0$ and $\sup_\theta|\hat v(\theta)|^2\le8L$, because
$|\hat v|=|\hat u|\,|1-e^{iL\theta}|$ and $|\hat u|^2\le2L$. For
$h=(q-j)w+r$ with $1\le r\le w$, let
$$
\epsilon_h=\begin{cases}(-1)^r v_j & j\in J,\\ +&\text{otherwise.}\end{cases}
$$

**Theorem O.** If $\operatorname{sgn}D(h)=\epsilon_h$ for all
$h\in[h_0,qw]$, then
$$
M+2q\ \ge\ \sqrt{2L}\,\big(|R|-1-2|\mathcal X|\big),\qquad R=[h_0,w-2].
$$
Hence $M\ge(1-o(1))\sqrt{(q-1)/2}\;w$ when $h_0,|\mathcal X|=O(q)=o(w)$. In the
draft's family the sets contain $0$ and $1+qx+m(w+y)$ with $y\ge1$, so their
diameter is at least $qM(w+1)\ge(1-o(1))\,H^2/\sqrt{2q}$.

*Proof.*

*Step 1: the first difference sees one slice.* Write
$\Delta D(h)=D(h+1)-D(h)=\sum[\mathbf 1\{T^A>h\}-\mathbf 1\{T^B>h\}]$. Fix
$h=h_j(r)=(q-j)w+r$ with $r\in[1,w-1]$. Since $T_{x,j'}\in[(q-j')w,(q-j'+1)w]$,
slices $j'<j$ give $1-1$ and slices $j'>j$ give $0-0$. So only slice $j$
contributes, with $\mathbf 1\{f+\beta>r\}=\mathbf 1\{f>r\}+\mathbf 1\{f=r\}\beta$.

*Step 2: the signs force large projections.* For $r\in R$ and $j\in J$, $D(h)$ and
$D(h+1)$ are nonzero integers of opposite signs, with
$\operatorname{sgn}\Delta D(h)=(-1)^{r+1}v_j$. So
$\mathcal T(r):=\sum_{j\in J}v_j\,\Delta D(h_j(r))$ satisfies
$(-1)^{r+1}\mathcal T(r)\ge2|J|=4L$. Hence
$|\mathcal T(r)-\mathcal T(r+1)|\ge8L$.

*Step 3: only cost events contribute.* By Step 1 and $\sum v=0$, the regular part of
$\mathcal T(r)$ is
$$
\mathcal T_0(r)=\sum_{x:f^A_x=r}\langle v,W^A_x\rangle-\sum_{x:f^B_x=r}\langle v,W^B_x\rangle,
\qquad W^X_x=(\beta^X_{x+j+q-2})_{j\in J}.
$$
The constant parts $\mathbf 1\{f>r\}\sum_Jv_j$ vanish. Each exceptional position
changes $\mathcal T$ only at four values of $r$, by at most $4L$ each.

*Step 4: summing over $r$.* Every $x$ has one $A$-cost and one $B$-cost. So
$$
8L(|R|-1)\ \le\ 2\sum_{x\in\mathcal V}\big(|\langle v,W^A_x\rangle|+|\langle v,W^B_x\rangle|\big)+16L|\mathcal X| .
$$

*Step 5: Parseval.* Let $\gamma=2\beta-1$, restricted to the $M+2q$ indices that
the windows use. Since $\sum v=0$, $\langle v,W_x\rangle=\frac12(v\star\gamma)(x)$.
Parseval on $\mathbb Z$ gives
$\sum_x|(v\star\gamma)(x)|^2\le\sup|\hat v|^2\,\|\gamma\|_2^2\le8L(M+2q)$.
Cauchy–Schwarz then gives
$\sum_{x\in\mathcal V}|\langle v,W^X_x\rangle|\le\frac12\sqrt{8L}\,(M+2q)$ for each
$X$. Combining with Step 4 proves the inequality. $\square$

**Consequences.**
* **(a)** The draft can only take $q\le\log_2H/40$: its coding lemma needs every
  $q$-bit string to occur in a bin of size $2^{8q}\le H^{1/5}$. So in its parameter
  range, Theorem O gives diameter $\gg H^2/\sqrt{\log H}$. The draft's bound is
  optimal for its own family. In particular the coordinator's batching idea, or any
  other coding with $O(1)$ masks per request, cannot work there.
* **(b)** For the flat alternating pattern, each step $r\to r+1$ needs
  $\sum_{\text{events}}|\langle v,W\rangle|\ge8L\approx2q$. A random window gives
  $|\langle v,W\rangle|\approx\sqrt q$. Strongly correlated windows are rare in any
  single string: the number of windows with $|\langle v,W\rangle|\ge cq$ is at most
  $O(M/(c^2q))$ by Step 5. So $O(1)$ events per step is impossible, and about
  $\sqrt q$ are needed. This is exactly the draft's overhead $s=\sqrt q$.
* **(c)** Combining Theorem O with the information bound of PROOF.md (the family
  has about $M\log H$ bits of freedom): inside the family, diameter
  $O(H^2/\log H)$ forces $q\gtrsim(\log H)^2$ and about $\log H$ positions per time
  value. At that point both bounds are tight up to constants.

## C. What would close the gap inside the family (open)

Take $q\asymp(\log H)^2$, bins of $d\approx H^{\delta}$ consecutive cost values, and
a run of $n=C_0Kd$ positions per bin with $K=C\sqrt q$. The geometric slack
conditions of §4 survive this change, because $b$ is replaced by $d=H^{\delta}$:
* $d\ll\alpha k\approx H/(200q^2)$;
* $C=100q\ll d$;
* $P=o(\Delta)$.

The missing ingredient is the following.

**Sign-coding lemma (needed, unproved).** For every family of targets
$\tau_1,\dots,\tau_d\in\{\pm\}^q$, there should be:
* a bit string $\beta$ of length $n+2q$, which may depend on the targets, and
* pairwise disjoint sets $X^\pm_a$ of $K$ positions each, where every used position
  carries bit $0$,

such that, with windows $W_x=(\beta_{x+j+q-2})_{j\le q}$,
$$
\tau_a(j)\Big(\sum_{x\in X^+_a}W_x(j)-\sum_{x\in X^-_a}W_x(j)\Big)\ \ge 4\qquad\text{for all }a,j .
$$
The margin $4$ absorbs the prefix corrections.

Given this lemma, the draft's §3–§6 with these parameters would give
$\nu(H)\ll KH^2/q\asymp H^2/\log H$, matching PROOF.md.

**Why it is plausible.** For a single request, the number of signed $2K$-subsets of
a random pool of size $n$ is $n^{2K}=2^{2C\sqrt q\log n}\approx2^{2C' q}$. This far
exceeds the $2^{q}$ needed for an orthant event of probability about $2^{-q}$. The
projection obstruction (b) is also satisfied with room to spare when $C$ is large.

**Why it is hard.**
* The pool is shared by $d$ adversarial requests, which is a hypergraph matching
  problem. "For every large subpool" union bounds fail by a factor
  $K^2e^{O(q/K)}=H^{O(1/C)}K^2$ in the Janson exponent.
* Approximate string matching (replacing exact rows by nearby windows) fails
  outright: the nearest window to a demanded $q$-string is at distance
  $(1/2-o(1))q$.
* Localizing windows to blocks of $q_0\asymp\log H$ coordinates only reproduces
  the $q_0$-slice problem, giving diameter $H^2/\sqrt{\log H}$ again.

A proof would probably need a nibble or random-greedy analysis showing that the
remaining pool stays "random-like" under adversarial demand.

**Small-scale numerics** (exploration only, `signcode.py` and `signsat.py` in the
scratch folder). These runs use $q=64$, all targets equal to the flat vector $v$,
and a random supply string.
* An exact CP-SAT search finds no group for $K=3,4$, as information counting
  predicts. For $K=6,12,16$ the solver returned no answer within its 20–60 second
  limits.
* A crude local search succeeds on about half the requests at $K=12$ and on almost
  none at $K\le8$.

These scales say nothing about the asymptotic regime.

## D. Dead ends recorded

* **Batching or multi-level residual coding with $O(1)$ masks per request at
  $q=O(\log H)$.** Ruled out by Theorem O, for every scheme and every pair of
  supply strings.
* **Long cost intervals** (positions with $|f^A-f^B|>1$) and the common offset
  $\Phi$. They change nothing in Theorem O, since only cost events enter.
* **Sign-only targets instead of exact values.** They do not help at
  $q=O(\log H)$, again by Theorem O. They are essential at $q\asymp(\log H)^2$: exact
  representation would need $\frac q2\log_2 s$ bits per request, which exceeds the
  available $K\log n$.
