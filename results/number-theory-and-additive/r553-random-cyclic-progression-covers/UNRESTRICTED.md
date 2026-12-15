# A near-quadratic lower range for unrestricted random cyclic covers

*This result is for arbitrary translating sets, not just arithmetic progressions. It gives a partial answer to Bollobás–Janson–Riordan Question 7.4. The new argument is needed when the group order approaches the square of the random set size.*

## 1. Statement

Let $S$ be a uniformly random $k$-subset of $G=\mathbb Z/n\mathbb Z$, $1\le k<n$, and put
$$
    \kappa(S)=\frac{k}{n}\min\{|T|:S+T=G\},\qquad
    p=\frac{k}{n},\quad \ell=-\log(1-p),\quad H=\frac{k^2}{n}.
$$
All logarithms are natural.

**Theorem.** There is an absolute constant $A$ such that if $H\to\infty$, then with probability tending to one,
$$
      \kappa(S)\ \ge\ \frac{p}{\ell}
                   \big(\log H-3\log\log H-A\big).                       \tag{1}
$$
In particular, whenever $n/k\to\infty$ and $n=o(k^2)$, the unrestricted efficiency $1/\kappa(S)$ tends to zero in probability, even for $n$ as large as $k^2$ divided by an arbitrarily slowly diverging function. There is no primality assumption.

For context, [Bollobás, Janson and Riordan, *On covering by translates of a set*](https://arxiv.org/pdf/0910.3815#page=21), Question 7.4, ask about the efficiency regimes of random cyclic sets. Their Remarks 4.2–4.3 include the near-linear worst-efficiency range and Newman's read-degree argument. The latter already gives (1) in the polynomially separated range $H\ge k^a$ for any fixed $a>0$ with an $a$-dependent additive constant. The ordinary union over all centers costs a factor of order $\log k$ in its entropy; this is the obstruction near $k^2$. The proof below replaces that factor by $O(\log H)$ for the highly structured part, and deals with the remaining centers by estimating how quickly they can eliminate uncovered points. The theorem does **not** determine the full threshold, nor prove multiplicity asymptotic to $\log k$ throughout this larger range.

## 2. Parameters and the prior read-degree bound

Write $m=n/k=k/H$, $L=\log H$, $C=L-3\log L-A$ and $t=\lfloor C/\ell\rfloor$. It suffices to rule out all covers of size exactly $t$, by padding smaller sets. Eventually $C>0$ and $t\le m L<n$. If $t=0$ the result is automatic. We will use the identity
$$
                        e^{-C}=e^A L^3/H .                              \tag{2}
$$

For any fixed set $U$ of size $u\ge1$, take first a Bernoulli sample of the group of intensity $p$. Each indicator that $x$ is uncovered by the sample plus $U$ has mean $q=(1-p)^u$ and each input variable occurs in $u$ indicators. If $Z$ is their sum, then
$$
               \Pr(Z<nq/2)\le \exp(-c_0 nq/u)                           \tag{3}
$$
for an absolute $c_0>0$. Indeed, for nonnegative functions of independent variables with each variable used at most $u$ times, the expectation of the product is at most the product of the $L^u$ norms, by integrating one variable at a time and applying Hölder (with constant factors if fewer than $u$ functions use it). Apply this to the exponentials of minus each indicator divided by $u$: $\mathbb E e^{-Z/u}\le(1-q+q e^{-1})^{n/u}$. Markov gives (3). Conditioning the Bernoulli sample to have size $k$ costs a factor at most $n+1$ since $k$ is a mode of the binomial law. This estimate is the lower-tail form of the prior read-degree method.

Throughout $u\le t$,
$$
                \frac{nq}{u}\ge\frac{n e^{-C}}{mL}= e^A m L^2.           \tag{4}
$$
Fix $\nu=1/10000$. If $H\ge k^\nu$, all $\binom nt$ sets may be handled at once: $n\le k^2$, $t\le mL$, and $\log n\le 2L/\nu$. A sufficiently large absolute $A$ makes (3)–(4) dominate the union bound including the conditioning factor. We henceforth assume
$$
               H<k^\nu,\qquad \Delta=L^2/H,\qquad \eta=1/L.             \tag{5}
$$
We have $t\asymp m L$ here, since $p=o(1)$ and $C\sim L$.

## 3. Small descriptions for the structured pieces

For a set $V\subseteq G$ define its additive energy
$$
 E(V)=|\{(a,b,c,d)\in V^4:a-b+c=d\}|.
$$
Use scales $\rho_0=H^{-256}$ and $\rho_{j+1}=\rho_j^2$, stopping at the first $J$ with $\rho_J\le k^{-1/10}$. Thus $\rho_0>k^{-1/10}$, $\rho_J>k^{-1/5}$ and there are $O(\log\log k)$ scales. Write $e_j=\log(1/\rho_j)$.

Starting with any $t$-set $T$, we remove structured pieces in stages. At stage $j$ keep removing until the remaining set $V$ satisfies $E(V)\le\rho_j t^3$; stage 0 is performed first. The removals may be chosen so that the following descriptions hold, with absolute constants.

* All points removed through stage $j$ lie in a dictionary union of size $O(t/\rho_j^2)$, specified by $O(\sqrt t\,\rho_j^{-3/2})$ group elements.
* Consequently the family of possible ordered pairs of disjoint subsets $U,R$ of the removed points, $|U|+|R|\le t$, has cardinality at most $\exp(O(t e_j))$. In particular the family of possible stage-0 cores has this bound for $j=0$.

Here is the construction. At a removal with $E(V)>\rho t^3$, at least $\rho t/2$ elements $x\in V$ have at least $\rho t^2/2$ representations $a-b+c=x$ from $V$: the sum of the representation counts over $V$ is $E(V)$ and each count is at most $t^2$. Sample $s=\lceil32\sqrt{t/\rho}\rceil$ independent differences $Y_i$ of two uniform elements of $V$, and independently $s$ uniform elements $Z_j$ of $V$. The dictionary is the set of all $Y_i+Z_j$. For each such popular $x$ let $P_x=\Pr(Y_i+Z_j=x)\ge \rho t^2/(2|V|^3)$. The number of sampled pairs hitting $x$ has mean $s^2P_x$ and variance at most
$$
                  s^2 P_x+2s^3 P_x/|V|.
$$
Indeed disjoint pairs of indices give independence, and with one index shared the conditional probability of a hit is at most $1/|V|$. The ratio of this variance to the squared mean is at most $2t/(s^2\rho)+4/(s\rho)<1/2$ for large $k$, since $\rho t\to\infty$ uniformly. Therefore a dictionary exists hitting at least $\rho t/4$ points of $V$. Remove its intersection with $V$.

Through stage $j$ there are at most $4/\rho_j$ removals, each dictionary having size $O(t/\rho_j)$ and specified by two lists of length $O(\sqrt{t/\rho_j})$. This proves the first bound. Specifying the lists, including their lengths, costs $O(\sqrt t\,\rho_j^{-3/2}\log n)=o(t)$ in log-cardinality since $\rho_j>k^{-1/5}$ and $t\asymp kL/H$. Choosing and marking at most $t$ points from a union of size $O(t/\rho_j^2)$ then costs $O(t e_j)$, by the elementary binomial bound. The claims follow. In counting these families we can simply use all such lists and markings, independently of the random $S$.

Let $U_0$ denote the stage-0 core. By (3)–(4) and its description bound, with high probability **every** such core leaves uncovered fraction at least $(1-p)^{|U_0|}/2\ge e^{-C}/2$, since $t e_0\le256mL^2$ and $A$ can be chosen sufficiently large. This is also true for an empty core.

We order the remaining centers by removal stage, taking the final residue after stage $J$ last. The group removed at stage $j+1$ is assigned scale $j$; the final residue is assigned scale $J$. Every subset $R$ of a group assigned scale $j$ has
$$
                             E(R)\le\rho_j t^3 .                        \tag{6}
$$
Every possible pair of a prefix $U$ (including the core) and a disjoint next piece $R$ at that scale comes from a deterministic family $\mathcal F_j$ of at most $\exp(O(t e_j))$ pairs: for $j<J$ use the description through stage $j+1$, since $e_{j+1}=2e_j$. For $j=J$ use all disjoint pairs with at most $t$ total elements, since $e_J\ge(\log k)/10$. Skipping some points in earlier groups is allowed. Restrict these families to pairs satisfying (6).

## 4. A uniform correlation test

For a center set $U$ let $W(U)=G\setminus(S+U)$ and $w(U)=|W(U)|/n$. We claim that with high probability, simultaneously for all $j$ and $(U,R)\in\mathcal F_j$ with $|R|\ge \rho_j^{1/32}m$,
$$
 \left|\frac1{k|R|}\sum_{s\in S,\ r\in R}1_{W(U)}(s+r)-w(U)\right|
                      \le 20\Delta .                                  \tag{7}
$$
In particular this is a test against the **actual** holes of the prefix. They depend on the same random set as the new shifts. Our device for this dependence is to test a parity function in an independent color class and average the coloring out.

### 4.1. Small spectral descriptions

Fix a scale $\rho=\rho_j$, a piece $R$ as above, and any real function $F:G\to[-1,1]$. Put
$$
        g(y)=\frac1{|R|}\sum_{r\in R}F(y+r),\qquad
        b(\chi)=\frac1{|R|}\sum_{r\in R}\chi(r)
$$
for the characters of $G$. With normalized counting measure for functions on $G$, character orthogonality gives
$$
      \sum_\chi |b(\chi)|^4=\frac{n E(R)}{|R|^4}
                       \le k L^3\rho^{1-4/32}.                         \tag{8}
$$
Estimate $b$ uniformly to error $\rho^{1/8}/4$ by the empirical mean from $O(\rho^{-1/4}\log n)$ elements of $R$. Such a list exists by independent sampling with replacement, the bounded-variable exponential tail bound for real and imaginary parts and a union bound over $n$ characters. Let $K$ be the symmetric set where the empirical modulus is at least $\rho^{1/8}$. Then
$$
  |K|=O(kL^3\rho^{3/8}),\qquad |b(\chi)|\le2\rho^{1/8}\quad(\chi\notin K).
                                                                         \tag{9}
$$
The number of possible $K$ at this scale is at most $\exp(O(\rho^{-1/4}\log^2 n))$. This follows by allowing the entire list to range over $G$.

Orthogonally project $g$ onto the characters in $K$ and clip the real result to $[-1,1]$, obtaining $g_0$. The projection is real by symmetry, and its coefficient vector has Euclidean norm at most one. Since the Fourier coefficients of $g$ are those of $F$ multiplied by $b(\chi)$ with the corresponding sign convention, Parseval and (9) imply
$$
              \|g-g_0\|_2\le2\rho^{1/8},
       \qquad \Pr_y(|g(y)-g_0(y)|>\Delta)\le\rho^{1/5}                  \tag{10}
$$
for uniform $y$, using $\rho\le H^{-256}$ and $\Delta\ge H^{-1}$. Clipping cannot increase the error.

### 4.2. Empirical estimates in one color

Color the $k$ distinct points of $S$ independently red or blue with equal probabilities; write $D$ for the red set and $B$ for the blue set. For each pair use
$$
                F_U(y)=(-1)^{\,|\{(b,u)\in B\times U:b+u=y\}|}.
$$
In this subsection let $F=F_U$ and define $g,g_0$ as above. We prove that, except on an event of probability $o(\Delta^2)$, $a=|D|$ satisfies $|2a/k-1|\le\Delta$ and all the tested pairs satisfy
$$
             \left|\frac1a\sum_{x\in D} g(x)-\mathbb E_y F_U(y)\right|
                              \le 5\Delta.                              \tag{11}
$$
The size event follows by the binomial tail bound. Conditional on $a$ in this range and on $B$, the red set is uniform of size $a$ in $G\setminus B$. We can first prove estimates with $a$ independent uniform samples from $G$, then condition on distinctness and avoidance of $B$, which costs a factor at most $\exp(O(k^2/n))=\exp(O(H))$, from the product of the successive conditional probabilities. All functions $F_U$ are now fixed for fixed $U$.

For each possible $K$, simultaneously test the clipped real parts of character sums supported there with coefficient vector of Euclidean norm at most one. For independent uniform samples $X_1,\ldots,X_a$, the expected supremum of the absolute discrepancy between the sample mean and the spatial mean over these functions is $O(\sqrt{|K|/a})$. For completeness, symmetrize by subtracting a second independent sample, using Jensen, and then exchange the paired observations by independent random signs. The triangle inequality bounds the result by twice the expected supremum of the absolute signed sample mean. The class is symmetric under negation, so the absolute value can be omitted inside the supremum. Clipping is a contraction for this expectation: condition on all signs but one and write the two suprema for its two signs as a single supremum over two coefficient vectors. The difference of their clipped values is bounded by the absolute difference of the original values, and swapping the two vectors permits the absolute sign to be removed. Repeat for all signs. For the resulting linear sums use Cauchy–Schwarz and the expected squared norm $a|K|$ of the vector of signed character sums. This proves the stated estimate.

By (9) the expectation is $o(\Delta)$ uniformly. Changing one sample changes the supremum by at most $2/a$, so bounded differences give probability $\le \exp(-c a\Delta^2)$ for discrepancy greater than $\Delta$. The union over possible spectra and scales remains $o(\Delta^2)$ even after conditioning: $a\Delta^2\gg k H^{-2}$, whereas the log-count per scale is $O(k^{1/20}\log^2 n)$, and $H<k^\nu$.

For the remaining error in (10), fix a pair and its chosen spectral list. The probability that more than a fraction $\Delta$ of the independent samples have pointwise error greater than $\Delta$ is at most
$$
               \exp(-c a\Delta e_j).
$$
Indeed the pointwise probability is at most $\rho^{1/5}$, and the binomial union bound uses $(e\,\rho^{1/5}/\Delta)^{a\Delta}$, with the integer threshold rounded up. Since $a\Delta/t\gg L$, the union over $\exp(O(t e_j))$ pairs per scale remains $o(\Delta^2)$ after conditioning. On the good event the empirical mean absolute error is at most $3\Delta$ by boundedness and the spatial mean absolute error at most $\Delta$ by (10). Together with the clipped estimate and $\mathbb E_y g(y)=\mathbb E_y F_U(y)$ this proves (11).

### 4.3. Removing the colors

By Markov's inequality, for all but an $o(1)$ probability of choices of $S$, the conditional failure probability of the preceding simultaneous test over its random colorings is at most $\Delta$. On a successful coloring we may replace $1/a$ in (11) by $2/k$ at extra cost at most $\Delta$. The absolute discrepancy with this replacement is always at most three. Hence averaging over colorings gives an error at most $9\Delta$ for each tested pair.

For fixed $y$, the color-average of $F_U(y)$ is $1_{W(U)}(y)$: the candidate witnesses $s\in S$ with $y-s\in U$ are distinct, and the parity of the number colored blue averages to zero if any exist. For $s\in S$, $r\in R$, the point $s$ is **not** a candidate witness for $y=s+r$, since $R\cap U=\varnothing$. Thus
$$
       \mathbb E_{\rm color}\big[2\,1_{s\in D}F_U(s+r)\big]
                                      =1_{W(U)}(s+r).
$$
Averaging (11) with the replaced normalization now proves (7).

## 5. Surviving every additional piece

Work on the simultaneous good events of Sections 3 and 4. In each group of centers assigned scale $j$, form pieces of size $\lfloor\eta m\rfloor$ and a possible final smaller piece. Keep pieces of size at least $\rho_j^{1/32}m$ and set the others aside. For large $k$ all full pieces are kept because $\eta=1/L$ and $\rho_0^{1/32}=H^{-8}$. Thus the total cost in units of $m$ set aside is at most
$$
               \sum_{j=0}^J\rho_j^{1/32}=O(H^{-8}).                     \tag{12}
$$
Start with the core $U_0$, and successively adjoin the kept pieces in order. For each such step write $\beta=|R|/m\le1/L$, and let $U$ be the current prefix. Every point lost from $W(U)$ is accounted for by at least one ordered pair $(s,r)$ in (7), so
$$
     w(U\cup R)\ge w(U)-\beta(w(U)+20\Delta),
\qquad
     w(U\cup R)+20\Delta\ge (1-\beta)(w(U)+20\Delta).
$$
The sum of all $\beta$ is at most $pt\le C$, and the sum of their squares is at most $C/L\le1$. Thus the product of $1-\beta$ is at least $\exp(-C-2)$. Using the core bound in its sharper form $w(U_0)\ge(1-p)^{|U_0|}/2$ from (3) (or $w=1$ for an empty core), one must **include the core cost only once**. Indeed
$$
       \ell |U_0|+\sum\beta\le\ell t\le C.
$$
Consequently, after all kept pieces, $w\ge e^{-C-2}/2-20\Delta$. The omitted centers in (12) can reduce this by at most $O(H^{-8})$ by counting pairs. The result is positive by (2) and $\Delta=L^2/H$. This simultaneously excludes every $t$-element cover and proves (1).

## Scope check

All sets of centers were allowed, with no primality or subgroup assumptions. The progression-only gap law is not used. The older read-degree estimate is explicitly [Bollobás–Janson–Riordan, Remark 4.3, p. 10](https://arxiv.org/pdf/0910.3815#page=10), crediting Newman's Lemma 1. The difference is the combination of encoding by energy level, clipped frequency estimates, and the parity comparison that remains valid when the tested holes depend on the sample itself. The claim is a lower bound; the optimal asymptotic in the near-quadratic regime remains undetermined.


## Finite replay

Run `node check-unrestricted-parity.js` to check the exact coloring identity and pointed version on all moduli 2 through 9. The negative control drops disjointness and fails as expected. The finite replay does not test the entropy estimates or prove the asymptotic.
