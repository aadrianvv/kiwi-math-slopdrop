# The nonprimitive spectrum through 5/2

Research draft. Conditional on [Uniform](UNIFORM.md), [Trees](TREES.md), [Spectrum](SPECTRUM.md) and their stated proposed dependencies. We work with orbit counts on **unordered subsets**. The primitive theorem is different; no primitive classification beyond Uniform is assumed.

## 1. The spectrum

For a permutation group $J$ let $A_J(z)=\sum_{n\ge1}f_J(n)z^n$, where $f_J(n)$ counts the orbits on unordered $n$-sets (zero above the degree for a finite group action). Write $\lambda(A)$ for the reciprocal of the positive solution to $A(z)=1$ when used below. Put
$$
 t=\frac25,\qquad q=\frac1\beta,\qquad
 \beta=2.483\ldots
$$
with $\beta$ the unlabelled binary tree base of Gap §1. Use the terms **near** and **tree groups** as in Trees and Uniform respectively.

Define $v(z)=z+z^2$, $w(z)=v(z^2)$ and
$$
 \begin{aligned}
 N(z)&=\sum_{k\ge1}\frac{\varphi(k)}k
           \log\frac{1}{1-v(z^k)},\\
 R(z)&=\frac12 N(z)+\frac{2v(z)+v(z)^2+w(z)}{4(1-w(z))}.
 \end{aligned}
$$
Here $\varphi$ is Euler's totient function.

**Theorem.** Every oligomorphic action on a countably infinite set with
$$
 \liminf f(n)^{1/n}\le 5/2
$$
has a root limit $\rho<5/2$, with $f(n)\ge \rho^n/p(n)$ for some polynomial $p$ at all positive $n$. The exact list of possible values from $\beta$ through $5/2$, inclusive, is
$$
 \boxed{\quad\beta,\quad \lambda(R),\quad\lambda(N),\quad
   \lambda(A_J)\quad}
$$
where in the fourth entry $J$ runs through permutation groups on finite nonempty sets of size **at most 255**, subject to
$$
 A_J(t)<1,\qquad A_J(q)\ge1.
$$
The last entry is a finite specification, not an assertion that the groups need all be distinct or that this is an efficient cut-off. Here
$$
 2.494108<\lambda(R)<2.494109,\qquad
 2.495012<\lambda(N)<2.495013 .
$$
The entire list below $\beta$ is as in Spectrum. Thus $\beta$ is isolated even among nonprimitive rates, with only the two accumulation points of Spectrum through $5/2$. There is a gap also immediately **above** $5/2$, in the sense explained in §6.

The two displayed necklace rates come from independent flips in matched pairs, with the pairs themselves on a circle, and this whole fibre repeated independently along a dense linear order. Finite alphabets in this interval really do occur: for example put the Mathieu action $M_{12}$ independently on each of two twelve-point classes and allow their exchange. With $P(z)=1+z+\cdots+z^{12}+z^6$ from Spectrum §6, its nonempty alphabet is
$$
 (P(z)^2+P(z^2))/2-1.
$$
This is below one at $t$ and above one at $161/400<q$. In particular we do **not** infer a sharp next value from the two circular examples alone.

## 2. Reduction to ordered alphabets

Close the original group $H$ without changing its tuple orbits. Use the lifting construction of Spectrum §2 with near replacing small. Its mechanism is unchanged: at each stage take the partition given by Trees §2 on the current block set $X$, with positions $x\in X$ denoting subsets $D_x$ of the original domain. The supported child action $K_x=H[D_x]$ has finite index in the induced action of its setwise stabilizer. The set of identifications from a reference child modulo that supported action is a finite frame fibre. Apply Trees §4 to the finite cover by frames. The supported lift projects onto each new index group $L_B$ for a new block $B\subset X$ and has finite index in the corresponding setwise restriction. Correcting independently inside the $D_x$ gives the same statement for
$$
 J_B=\{h\in H[E_B]:h\text{ induces a member of }L_B\},
 \qquad E_B=\bigcup_{x\in B}D_x.
$$
Thus the invariant passes to the next stage. This stops at a finite quotient by descent of the ordered-pair orbit count. Each supported action in question is near by finite index and naming a point as in Spectrum §2.

### Tree indices

If $L_B$ is a tree group, all child sizes are the same by transitivity. In fact the children must be **singletons**. Otherwise take subsets occupying one or two points at each of finitely many positions. Their $J_B$-orbits distinguish all corresponding non-plane trees with leaf weights one and two. In the rooted case their shape series, counted by total weight, satisfies
$$
 T(z)=z+z^2+\tfrac12(T(z)^2+T(z^2)).
$$
In the unrooted case the rooted counts are at most $2n$ times the unrooted counts at weight $n$, by the choice of a root edge, including the one-position case. These comparisons use only that positions and occupancies are recovered, not that every local identification lifts.

If $c_n=[z^n]T$, then $c_{m+n}\ge c_m c_n/2$, so the $n$th roots have a limit. Nearness forces convergence of $T(z)$ for $0<z<t$ by the stated comparisons. But $(1-T(z))^2\le1-2z-2z^2$ is impossible near $t$. This proves the assertion. With singleton children the lifted action $J_B$ is just $L_B$. Thus the rate at this step is $\beta$ with polynomial-denominator lower bound by Endpoint §1 and Gap §1, and the finite-index passage has no effect on that conclusion.

### Other indices

For finite, symmetric and ordered nodes the frame arguments in Spectrum §§3–4 still apply. They use only the corresponding index groups and finite frame fibres, not a restriction on the earlier child types. In particular after a finite-index passage and at most one named position, ordered nodes (including the local order) have series
$$
 \frac{P_0(z)}{1-A(z)},\qquad A(z)=\sum_i A_{K_{x_i}}(z).
 \tag{1}
$$
Here there is one representative per dense colour; the numerator is one or one plus a child series already occurring in $A$. The change costs at most a constant times $n+1$ in the orbit comparison with an index shift of one, by Spectrum (4). As before every ordered alphabet satisfies
$$
 A(t)\le1:
$$
a larger finite truncation would give a uniform larger rate by the composition test. Symmetric nodes preserve a child's rate for an infinite child, or give one for a finite child. Finite nodes giving an infinite domain use the maximum infinite-child rate. These assertions and the polynomial lower bounds follow by the product, multiset and marking arguments in Spectrum §4. We shall check the rates and polynomial bounds for (1), **including** cases where an alphabet is singular at its radius.

## 3. Infinite children on an order

With two dense colours all children must be finite and the only possible series are $2z$ and $2z+z^2$ by Spectrum §5 (still $2t+t^2+t^3>1$). Consider one colour and an infinite child, writing $J$ for its supported group. It is closed, oligomorphic and near. By Uniform §3 the same numerical arguments for $A_J(t)\le1$ give transitivity. If $f_J(2)=1$, Uniform classifies $J$ as highly homogeneous, a local-order group, or a tree group. We will return to the tree series in §5.

Otherwise $f_J(2)=f_J(3)=2$, and we have a matching or two infinite classes by the pair-colour argument of Uniform §3. In either case
$$
 A_J(z)\ \ge\ M(z):=\frac{1}{(1-z)(1-z^2)}-1
$$
coefficientwise, by the occupancy counts there, and since $M(t)=62/63$ all counts are minimal through size four. We now classify the additional possibilities allowing **both** finitary elements and tree projections.

We record two small counts. Write $B(z)=\sum_{n\ge1}b_nz^n$ for the rooted shape series of Gap §1 and $D(z)$ for the unrooted shape series, including the singleton. Then
$$
 D(z)=z+zB(z)
     +\frac{B(z)^3+3B(z)B(z^2)+2B(z^3)}6
     +\frac{B(z^2)-B(z)^2}2.
$$
Indeed unrooted trees with one distinguished vertex have respectively an isolated vertex, a marked leaf and one branch, or an unordered triple of rooted branches. Add the edge-rooted trees (unordered pairs of branches) and subtract the directed-edge-rooted trees (ordered pairs). This leaves exactly the unmarked trees: subdivide the edges, choose the invariant centre (a vertex or subdivision point), and pair every noncentral vertex or subdivision point with its unique step towards the centre. These steps correspond equivariantly to incidences of an original vertex with an edge, equivalently to directed edges. Thus through degree ten the coefficients are
$$
 \begin{array}{c|rrrrrrrrrr}
 n&1&2&3&4&5&6&7&8&9&10\\ \hline
 b_n&1&1&1&2&3&6&11&23&46&98\\
 [z^n]D&1&1&1&1&1&2&2&4&6&11 .
 \end{array}
$$
Let $D_{10}$ be the displayed truncation. Direct substitution gives
$$
 \frac{(1+D_{10}(t))^2+1+D_{10}(t^2)}2-1>1.0008,
 \qquad
 \sum_{i=1}^9(b_i-1)t^{i+2}>0.0174>1/63 .
 \tag{2}
$$

### Matching

The group $K$ on the two-point blocks is closed by finite fibres. It is near and homogeneous on subsets through four by considering transversals. Thus it is highly homogeneous or the unrooted group by Uniform. The latter is impossible. With one doubled block and $i$ singly occupied blocks there are at least $b_i$ choices up to the action, by rooting at the doubled block. Indeed its stabilizer on the remaining blocks is the rooted group by the quartet description, and every such labelled choice of occupancy occurs. The second inequality of (2) makes $A_J(t)>1$.

The flip kernel must be full. If proper, a finite parity check and high homogeneity force only constant flips. The last argument of Uniform §5 then applies: relative flips on three fixed blocks vanish by the open-normal-subgroup property, and a group of order dividing twelve cannot be transitive on the eight transversals. In particular this step needs no absence of finitary elements once properness is assumed.

Consequently all that matters is the occupancy pattern under $K$. The linear order groups are impossible: on three occupied positions with one doubled there is a distinction between a middle and an outside doubled position, contrary to minimality on four-sets. For the full symmetric group the series is $M$. For the circular order group, or that group allowing reversal, the series is respectively $N$ or $R$, since finite occupied positions read cyclic words with letters of weights one and two. For clarity, apply the orbit-counting lemma to the word of length $m$. Rotations whose cycles have length $k\mid m$ contribute $\varphi(k)v(z^k)^{m/k}/m$ in total. Summing yields $N$. For the dihedral action the rotational contribution is halved. The reflections for odd $m=2j+1$ additionally contribute $v w^j/2$; for even $m=2j\ge2$ the contribution is $(v^2 w^{j-1}+w^j)/4$. These rules also hold when $m\le2$, using the abstract action, which need not be faithful. They give the displayed $R$.

### Two classes

Write $J^+$ for the subgroup preserving both classes $P_0,P_1$ individually; it has index two. The closed-up action $P$ on $P_0$ is near and homogeneous on subsets through four. If it is the unrooted group, so is the other projection. The full independent action of both copies allowing exchange has series
$$
 \big((1+D(z))^2+1+D(z^2)\big)/2-1,
$$
by unordered pairs including an empty choice. This is a lower bound on the series of $J$: choose the identification of the classes by an actual class exchange, and the remaining possible changes are in the corresponding projected groups. This contradicts (2). Thus $P$ is highly homogeneous.

For an opposite point $b$ or opposite pair $\{b,c\}$ in $P_1$, let $K_b$ or $K_{\{b,c\}}$ be the closed-up projection on $P_0$ of its setwise stabilizer in $J^+$. They are near by finite naming. They are homogeneous on triples by minimal counts on $(3,1)$ and $(3,2)$; for the latter use exactly Uniform §4, since a split would persist on $(r,2)$ for every $r\ge3$ and $t^5/(1-t)>1/63$. Hence by Uniform each such group is highly homogeneous or a tree group. The closure of the **pointwise** pair-stabilizer projection, contained in $K_b\cap K_c$, is again of one of these types. Indeed it is a closed normal subgroup of index at most two in $K_{\{b,c\}}$. For a highly homogeneous group use the Ramsey argument of Gap §6. For either tree group there is no proper open normal subgroup: this follows for their one-point stabilizers by Trees §5 and Uniform §5, and for the whole groups by two-transitivity as in Trees §5.

We claim all the $K_b$ coincide. They are conjugate by $J^+$-transitivity on the second class. If their common pair-stabilizer subgroup just obtained is highly homogeneous, so are $K_b,K_c$, and Gap §6 gives equality by the uniqueness of each order group over a common rational order group. Otherwise $K_b,K_c$ contain the **same** full rooted group (take a compatible rooted group inside the unrooted one if needed). By [Bodirsky–Jonsson–Pham, Theorem 28](https://arxiv.org/pdf/1408.2554#page=15), the only closed overgroups of that rooted group are itself, its unrooted group and the symmetric group. Their permutation-isomorphism types are distinct. This proves the claim.

This common group cannot be a tree group. It is normalized by $P$, by transport under $J^+$ and closure. But its normalizer quotient is finite by its tuple-orbit tests through four, while its profile is unbounded; a finite extension cannot be highly homogeneous. Thus the common group is highly homogeneous. Now the endless indiscernible triviality argument in Gap §6 applies: $J^+$ is monadically NIP by its profile bound $2t^{-n}$ and the growth criterion there, and a rational order indiscernible on $P_0$ over each $b\in P_1$ separately remains indiscernible over all of $P_1$. Consequently there is a highly homogeneous action supported on $P_0$. By class exchange there is one on $P_1$ too. This gives exactly the series $M$.

## 4. Finite alphabets

For a finite alphabet $A_J$ with $A_J(t)\le1$ equality is impossible: $A_J-1$ is monic integral and $2/5$ is not an integer. For degree at least $256$ the reduction of Spectrum §7 is unchanged apart from the numerical tests. Here are those checks.

* In degree $s\ge128$ a group transitive on pairs as unordered sets satisfying this test contains the alternating group. Use the same estimate $|J|\ge1.4^s/2>s^{1+\log_2 s}$ and the same [Maróti theorem](https://www.renyi.hu/~maroti/primitive.pdf#page=2) argument as in Spectrum.
* At degree $d\ge256$, the action is transitive since $2t+t^2+t^3>1$. In the non-pair-homogeneous case its subset-orbit numbers $a_2,a_3$ are two by monotonicity through five and
$$
 t+3(t^2+t^3)>1,\qquad t+2t^2+3(t^3+t^4+t^5)>1.
$$
Thus as in Spectrum the action preserves a matching or two equal classes. The remaining classification there uses just transitivity, $a_2=a_3=2$ and the alternating group estimate for projected groups. In particular it does **not** require minimal counts on sets through six. On two classes either the independent kernels contain alternating groups or a diagonal linkage contradicts the pair-homogeneous stabilizer estimate there. On a matching the alternating-group restriction forces all even flips, since constant-only flips give the forbidden transversal triple bit distinction there.
* Accordingly the only polynomials in large degrees are the pure sum $z+\cdots+z^d$ or, in degree $2m$, $Q_m$ or $Q_m+z^m$ with
$$
 Q_m(z)=\sum_{\substack{i,j\ge0\\1\le i+j\le m}}z^{i+2j}.
$$
All have value below one at $q$ by Spectrum §7. The same is true for $2z$ and $2z+z^2$ from a two-colour order index; no new rate arises there.

## 5. Counting at a singular radius and realization

At ordered nodes (1), all the old infinite alphabets of Spectrum are analytic and below one at $q$, giving rates below $\beta$ as before. Finite alphabets give simple positive roots and their corresponding rates by the same pole calculation in Spectrum §4. The new necklace series are analytic for $|z|$ up to some radius larger than $q$ by the convergent sum over lengths dominated absolutely by $\sum_{m\ge1}v(|z|)^m$. They cross one strictly between $t$ and $q$. One rational verification of the decimal brackets in §1 is to use lengths $1\le m\le40$ with the formulas of §3, substituting the reciprocal endpoints. At the smaller rate endpoints this gives sums greater than $1+5\cdot10^{-7}$ for $R$ and $1+7\cdot10^{-7}$ for $N$. At the larger rate endpoints they are respectively below $1-2\cdot10^{-7}$ and $1-6\cdot10^{-8}$. The remaining tails are bounded by $v(0.403)^{41}/(1-v(0.403))<10^{-9}$. Again the simple pole gives the rate with a polynomial lower bound.

For the remaining alphabets, $B$ and $D$, no simple-pole argument is needed. Coefficientwise $D\le B$ by choosing a rooting, and $B(z)<1$ for $0<z<q$ by Gap §1. Thus (1) converges for all such $z$, and a single occupied position already gives a lower bound of base $\beta$ with polynomial denominator by the rooted and unrooted counts. The rate is $\beta$, including when $B(q)=1$.

This completes the induction through the tower. Conversely each indicated finite alphabet and each matching with circular order, with or without reversal, is realized by taking independent copies along a dense rational order, with full increasing base action. These actions are oligomorphic by the finite-pattern description, with generating series $1/(1-A)$ for the corresponding alphabet. The rate $\beta$ itself is realized by either primitive tree example. This proves the spectrum claim.

## 6. Isolation

Above $\beta$ there are only finitely many entries in the displayed interval. Below $\beta$ the only accumulation points are those of Spectrum, both strictly smaller. This proves isolation of $\beta$.

For clarity, there is also some $\epsilon>0$ such that no lower root rate lies in $[5/2,5/2+\epsilon]$. The reason is **uniform** slack in the proof:
1. In Uniform the strict inequalities in the discriminant test on triples, the Catalan comparison, the finite-chart contradictions at base three, and the numerical composition and low-arity cuts are all strict at $t$. In particular the last mixed-class test uses $t^5/(1-t)>1-M(t)$. Each persists with $t$ slightly decreased and the upper rate cutoff replaced by its reciprocal. Endpoint's local-to-global argument after the rooted model is obtained is independent of this change.
2. The decomposition in Trees then works on the same enlarged interval, using the unchanged primitive list, and the tree-index discriminant, (2) and the other numerical tests above are strict too. For large finite alphabets, the group order test remains uniform: for $u<t$ close enough to $t$ we still have $(1+u)^s/2>s^{1+\log_2 s}$ at $s=128$ and the logarithmic derivative comparison holds for all larger $s$. The outputs of the large-degree classification were already below $\beta$.
3. There are just finitely many finite-group tests of degree below $256$, none with value one at $t$. For sufficiently small decrease of $t$ none changes outcome. Thus the enlarged interval gives exactly the same spectrum by the same proof, whose conclusions all give rates strictly less than $5/2$. $\square$
