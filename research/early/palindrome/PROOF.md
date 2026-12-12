# Fluctuations of distinct palindromes and squares in a random word

Let $P_n$ count distinct nonempty palindromic factors of a uniform length $n$ word on $q\ge2$ letters, and $S_n$ distinct square factors $ww$ with $w$ nonempty. Factors are contiguous. [Rubinchik and Shur (2015)](https://arxiv.org/abs/1505.08043) analyzed the oscillatory expectation of $P_n$ and discussed the extension to squares in §6. We obtain variance equivalents and normal limits for both counts. These are refinements of the expectation problem.

Put $u(x)=1-e^{-x}$ and define
$$
 v_P(x)=u(x)\left(e^{-x}+2\sum_{d\ge1}e^{-q^{2d}x}\right),\qquad
 v_S(x)=e^{-x}u(x)+2\sum_{d\ge1}e^{-2x}(e^{x q^{-d}}-1).
$$
For $t\in\mathbb R$ use the transforms
$$
 B_f(t)=\sum_{j\in\mathbb Z} q^{j-t} f(q^{2(t-j)}),\qquad
 A_f(t)=B_f(t)+\sqrt q\, B_f(t-1/2).
$$
These define continuous positive one-periodic functions for the three displayed choices $f=u,v_P,v_S$, by geometric tail bounds (at zero $v_P(x)=O(x(1+|\log x|))$). With $t=\tfrac12\log_q n$,
$$
\begin{aligned}
 \mathbf E P_n&=\sqrt n\, A_u(t)+O((\log n)^C),&
 \operatorname{Var}P_n&=\sqrt n\, A_{v_P}(t)+o(\sqrt n),\\
 \mathbf E S_n&=\sqrt n\, B_u(t)+O((\log n)^C),&
 \operatorname{Var}S_n&=\sqrt n\, B_{v_S}(t)+o(\sqrt n).
\end{aligned}
$$
In each case, subtracting the displayed leading mean and dividing by the square root of the displayed leading variance gives convergence in distribution to a standard normal. Here and below $q$ is fixed, and $C$ denotes a finite constant that may change. The two normalized statistics converge jointly to independent standard normals. Both variance profiles are nonconstant. See [sources and scope](PRIOR.md).

## 1. Rare marks

Use the radius parameter $k$ for lengths $2k$ and $2k+1$ for palindromes, and for half the length of a square. Set
$$
 l=\lfloor t-3\log_q\log n\rfloor,\qquad h=\lceil 16\log_q n\rceil.
$$
Restrict to $l\le k\le h$, adding the deterministic total number of possible shorter factors of the specified kind. This changes either count by $o(1)$ in second norm. Every specified shorter factor occurs except with superpolynomially small probability, by testing disjoint positions and using $n q^{-2l}\ge(\log n)^6$. The probability of any longer factor is $O(n q^{-h})$ by summing over radii and positions. There are at most $n^2$ distinct factors.

For palindromes use a site at each center for each parity (half-integer centers for even lengths and integer centers for odd lengths). At the site test the palindrome of radius $l$. If present, mark its exact word and every successive extension through radius $h$ until the first failure. The probability of a mark is $q^{-l}$ away from boundaries. Two different centers have joint success probability $q^{-2l}$ when the tests fit. In fact their equality constraints form two matchings with $l$ edges each. Their union has no cycle, since alternating two distinct reflections acts as a nontrivial translation, and each edge in a forest costs a factor $1/q$.

For squares use a site $(i,k)$ for a shift $k$ and start $i$. Success means the $k$ comparisons between positions $i+j$ and $i+j+k$, $0\le j<k$, all agree and the immediately preceding comparison fails if it exists. Mark $ww$ and all subsequent consecutive successes of the square test at this shift, up to $h$ further starts. Advancing one step rotates $w$ one place to the left. The chance of any missed continuation is $O(nh q^{-h})$, because the comparisons along a fixed shift are edges of a forest and hence independent (their equality indicators are jointly independent by testing subsets). The truncation cost is again negligible in second norm.

Different sites with the same shift have joint success probability at most $q^{-2k}$, since start distances at most $k$ are excluded and otherwise the mandatory successes are disjoint comparisons. For two shifts $k<b$, the mandatory square tests are independent. Indeed their two edge matchings cannot form an alternating cycle. On any such cycle the endpoints of every $b$-edge must be in the shorter test's $2k$-interval, hence in its opposite halves, with the smaller endpoint in the first. Traversing a $k$-edge forward and then a $b$-edge backward translates a first-half vertex by $k-b$, precluding a cycle. Thus the joint site probability is at most $q^{-k-b}$.

For either model we may supply independent uniform letters outside the word and use $n$ sites per parity or per shift, at starts or centers indexed from $1$ to $n$ in the extended word. Only $O(h^2)$ boundary sites are affected, changing the result by $O(h^3)$ deterministically apart from the already bounded truncation errors. Here one may first use the original boundary rule and then replace every site whose entire test or continuation window does not fit.

## 2. Poisson replacement

Write $X$ for the number of distinct factors supplied by the marks in the extended model. Replace every possible mark at every site by an independent Poisson variable of mean its original probability, obtaining $Y$ by taking the cardinality of the union of supplied factors, ignoring multiplicity. For every real 1-Lipschitz function $F$,
$$
               |\mathbf E F(X)-\mathbf E F(Y)|=O((\log n)^C).        \tag{1}
$$
Here are details. For each site $i$ couple the original mark process $\Xi$ with its conditional law given any particular positive mark there, by resampling the window of letters for that site conditionally, leaving outside letters unchanged, and deleting the conditioned mark. Denote the latter process by $\Xi^{i,a}$ for mark $a$. The weighted sum of expected edit distances is at most
$$
 \sum_{i,a}p_{i,a}\mathbf E\|\Xi-\Xi^{i,a}\|_1
 \le\sum_i\sum_{j\sim i}(p_i p_j+\mathbf1_{i\ne j}\Pr(i,j\text{ successful})),
$$
where $p_{i,a}$ is the mark probability, $p_i=\sum_a p_{i,a}$, and $j\sim i$ includes all intersecting windows and $i$ itself. This is polylogarithmic by §1, since there are $O(nh)$ sites, $O(h^2)$ neighbors per site and $q^{-l}=O(n^{-1/2}(\log n)^3)$.

For clarity, the Poisson estimate used here follows by running the immigration-death chain on counts of each coordinate $z=(i,a)$, with immigration rate $p_z$ and unit per-particle death rate. Its stationary law is the stated independent Poisson law $\Pi$. For a function $G$ Lipschitz with constant $K$ in edit distance, set
$$
 g(\xi)=-\int_0^\infty(\mathbf E_\xi G(\Xi_s)-\mathbf E_\Pi G)\,ds.
$$
Coupling by common immigrants, each initial difference survives with probability $e^{-s}$, so the integral exists and $g$ is $K$-Lipschitz. Applying the generator gives $G-\mathbf E_\Pi G$ by integrating the semigroup derivative (equivalently apply the semigroup for time $r$ and differentiate at zero). Taking expectation at the original process gives
$$
 \sum_z p_z\mathbf E[\Delta_z g(\Xi)-\Delta_z g(\Xi^{z})],
$$
where $\Delta_z$ adds one particle and takes the forward difference. This is bounded in absolute value by $2K$ times the edit estimate. Apply this to $F$ of the union count, with $K=h+1$, proving (1).

We shall also use
$$
               \mathbf E|X-\mathbf EX|^4\ll n(\log n)^C.           \tag{2}
$$
Resample one letter at position $i$, obtaining $X^{(i)}$. The change is bounded by a polylogarithmic factor times $I_i+I_i^{(i)}$, where $I_i$ indicates any successful site whose window contains $i$, and the second indicator is after resampling. Thus $\mathbf E I_i\ll n^{-1/2}(\log n)^C$ and the indicators are independent at separations greater than $O(h)$. In particular $\|\sum_i I_i\|_2\ll \sqrt n(\log n)^C$. For the filtration revealing letters in order, the martingale difference $D_i=\mathbf E[X-X^{(i)}\mid\mathcal F_i]$ has square bounded by a polylogarithmic factor times
$\mathbf E[I_i\mid\mathcal F_i]+\mathbf E[I_i\mid\mathcal F_{i-1}]$.
The sum of either kind of conditional expectations has second norm at most twice that of $\sum_i I_i$, by testing against a unit $L^2$ variable and applying Doob's maximal inequality to its conditional expectations. The fourth-moment martingale square-function inequality $\mathbf E|\sum D_i|^4\ll\mathbf E(\sum D_i^2)^2$ gives (2).

## 3. Palindromes

Use $\eta=0,1$ for the parity. In the Poisson model a particular word of length $2k+\eta$ that is palindromic receives a Poisson count of mean $x=n q^{-2k-\eta}$. Its occupancy indicator has expectation $u(x)$. The indicators for two words are independent unless one is a central subword of the other, since disjoint sets of marks are independent. If the shorter word has radius $k-d$, its indicator is at least the longer word's, and their covariance is exactly $u(x)e^{-q^{2d}x}$. Summing over the $q^{k+\eta}$ possible longer words gives the sums defining $A_u$ and $A_{v_P}$ after multiplication by $\sqrt n$, with the cutoffs on both radii. Removing the cutoffs, including the deterministic shorter contribution in the mean, incurs $O(1)$ error. Indeed lower radii have missing probabilities exponentially small in $(\log n)^6$ and the upper tail is bounded by geometric summation of $O(n(1+k)q^{-k})$ for $k>h$. For the omitted covariance terms with ancestor radius below $l$ and descendant at most $h$, the same exponential bound applies even after polynomially many terms.

For normal convergence, group the indicators by their central word of radius $l$, separately for each parity. These groups are independent. Each group contributes at most $(h+1)$ times its number of marks, which is Poisson with mean $n q^{-2l-\eta}=O((\log n)^6)$. Thus each group has polylogarithmic fourth moment and there are $O(\sqrt n)$ groups. The variance has order $\sqrt n$. The Lyapunov condition holds, and expansion of the fourth power gives $\mathbf E|Y-\mathbf EY|^4\ll n(\log n)^C$.

## 4. Squares

Fix $k$, put $r=q^{-1}$ and $x=n q^{-2k}$. In the extended model, a single start with specified initial root $w$ has probability $(1-r)q^{-2k}$, since the preceding letter must differ from the last letter of $w$. The number of subsequent successful advances, capped at $h$, has tail $r^j$ for $0\le j\le h$ even conditional on that start, by revealing fresh letters. Thus the Poisson process has independent families of marks for every initial word, of mean $(1-r)x$. Each mark covers a forward interval of rotations beginning at that word.

Group the words into orbits under cyclic rotation, independent across orbits and radii. For an orbit of size $m\le k$, the intensity of marks covering a given word is
$$
          \lambda_m=(1-r)x\sum_{j=0}^{m-1}r^j=x(1-r^m).
$$
For two words at forward distance $1\le d<m$ the intensity of marks covering both is
$$
          \mu_{m,d}=x(r^d+r^{m-d}-2r^m).
$$
Indeed, split starting positions according to which target is reached first. The distances to the second then range from $d$ to $m-1$ and from $m-d$ to $m-1$ respectively. All distances are below $h$. The occupancy mean is $u(\lambda_m)$ and the covariance of the two indicators equals the covariance of their vacancy indicators,
$$
             e^{-2\lambda_m}(e^{\mu_{m,d}}-1).
$$

We justify replacement by the infinite-orbit formulas in the theorem. The error in the mean per word is at most $x r^m e^{-\lambda_m}$, and there are at most $q^m$ words with orbit size $m$. Summing over $m\le k$, then $l\le k\le h$, costs only a polylogarithmic error since $x=O((\log n)^6)$ throughout. The short and long tails are handled as in §3.

For the variance, words with $m<k$ number $O(q^{k/2})$ since $m$ divides $k$. Their contribution, including their covariances and their proposed replacements, is $O((k+1)q^{k/2}\min(x,1))$ at this radius. This sums to $O(n^{1/4}\log n)$. For $m=k$ the per-word variance including covariances is
$$
 e^{-\lambda_k}u(\lambda_k)+
        \sum_{d=1}^{k-1}e^{-2\lambda_k}(e^{\mu_{k,d}}-1).
$$
For $1\le d\le k/2$, changing $\lambda_k$ to $x$ and $\mu_{k,d}$ to $x r^d$ costs $O(x r^{k-d})$ per summand, by bounded derivatives on $0\le \mu\le\lambda$. Use symmetry for $d>k/2$ and extend each half to the infinite series. The missing terms and any midpoint adjustment cost $O(xr^{k/2})$ by geometric summation. The diagonal error is $O(xr^k)$. The total error after multiplying by $q^k$ and summing over radii is $O(n q^{-3l/2})=o(\sqrt n)$. This proves the claimed variance formula for $Y$, since the removed tails of $v_S$ decay exponentially at infinity and are $O(x)$ near zero.

Each independent orbit count lies in $[0,h]$. Thus the sum of centered fourth moments is at most $h^2\operatorname{Var}Y$, which proves the Lyapunov condition and again gives $\mathbf E|Y-\mathbf EY|^4\ll n(\log n)^C$.

## 5. Returning to the word

Estimate (1) gives the claimed mean precision and transfers distributional convergence at scale $n^{1/4}$ by bounded Lipschitz tests. To transfer variance, center each variable by its own mean, at most doubling the bound in (1). Test against $\min(z^2,n^{3/4})$, Lipschitz with constant $2n^{3/8}$. The comparison error is $o(\sqrt n)$, and each truncation error is at most the centered fourth moment divided by $n^{3/4}$, also $o(\sqrt n)$ by (2) and §§3–4. This proves variance transfer. Adding back the deterministic short counts and restoring the original word instead of the extended sites changes the centered variables by $O((\log n)^C)$ in second norm, negligible on the fluctuation scale. This proves all assertions.

## 6. The two limits are independent

Use the same extended letters for the two models of §1. Denote the two mark processes by $\Xi_P,\Xi_S$ and their counts by $X_P,X_S$. We can replace the palindrome process by an independent Poisson process while keeping the square process unchanged, with $o(1)$ error in the joint characteristic function at the fluctuation scales.

Indeed a palindrome test and a square test with intersecting windows have joint success probability at most
$$
             q^{-3(l+k-1)/4},
$$
where $k$ is the square shift. Ignore the preceding failure. The two matchings of required equalities share at most one edge, since its endpoints would have both specified sum and specified difference. After removing duplicates their union has maximum degree two, and each cycle has even length at least four. Thus the number of independent equalities is at least three quarters of the number of distinct edges. Summing this bound over overlapping site pairs costs $O(n^{1/4}(\log n)^C)$.

For fixed real $a,b$ write
$$
 U(\xi)=e^{ia X_P(\xi)/n^{1/4}},\qquad V(\zeta)=e^{ib X_S(\zeta)/n^{1/4}},
$$
where the counts denote the sizes of the corresponding unions. Their edit Lipschitz constants are $O(h n^{-1/4})$. Apply the immigration-death argument of §2 to $U$ on the palindrome process alone, multiplying its generator identity by $V(\Xi_S)$. In the conditional resampling for a palindrome mark $z$, let $\Xi_S^z$ be the resulting square process, without deleting any square mark. The error in replacing $\mathbf E[UV]$ by $\mathbf E_\Pi U\cdot\mathbf E V$ is bounded by the sum over $z$ of
$$
 p_z\mathbf E\left|
 V(\Xi_S)\Delta_z g(\Xi_P)-V(\Xi_S^z)\Delta_z g(\Xi_P^z)
 \right|.
$$

Changing the argument of $\Delta_z g$ alone costs $O(n^{-1/4}(\log n)^C)$ after summation by §2. For the other change use $|\Delta_z g|\ll h n^{-1/4}$ and the Lipschitz bound on $V$. The cost is at most
$$
 O(h^2 n^{-1/2})\sum_z p_z \mathbf E\|\Xi_S-\Xi_S^z\|_1
      =O(n^{-1/4}(\log n)^C).
$$
Indeed, the sum is bounded by the overlapping joint probabilities above plus the products of individual probabilities, just as in §2. Hence the characteristic functions factorize up to $o(1)$, uniformly for $a,b$ in compact intervals. This persists after centering and rescaling by the positive bounded variance profiles, and restoring the original sites by §5. The marginal limits prove the joint assertion.

## The variance profiles are nonconstant

Both variance profiles have nonzero first Fourier coefficient. Put $\omega=\pi/\log q$ and $z=1/2+i\omega$. Integrating $B_f(t)$ against $e^{-2\pi i t}$ on $[0,1]$ and unfolding gives
$$
      \frac1{2\log q}\int_0^\infty f(x)x^{-1-z}\,dx .
$$
Each difference $e^{-ax}-e^{-bx}$ with $0<a<b$ contributes $\Gamma(-z)(a^z-b^z)$ inside the transform, by integration by parts. Interchange of series and integrals follows from integrability with the absolute power weight and nonnegativity of the differences. For $v_P$, after removing the common gamma factor the sum is
$$
 1-2^z+2\sum_{d\ge1}\left((q^{2d})^z-(q^{2d}+1)^z\right).
$$
Its imaginary part is strictly negative since $\omega\log 2\le\pi$ and $0<\omega\log(1+q^{-2d})<\pi$. Passing to $A_{v_P}$ multiplies the coefficient by $1-\sqrt q\ne0$. For $v_S$ the corresponding sum is
$$
 1-2^z+2\sum_{d\ge1}\left((2-q^{-d})^z-2^z\right).
$$
After division by $2^z$ its imaginary part is strictly negative since $0<\omega\log(2/(2-q^{-d}))<\pi$. Thus neither variance divided by $\sqrt n$ has a limit, as $t$ approaches every phase modulo one along suitable integer subsequences.
