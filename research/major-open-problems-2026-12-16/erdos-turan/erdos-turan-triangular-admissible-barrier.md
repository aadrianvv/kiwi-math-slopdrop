# The triangular mixed-count obstruction also has bounded complete old sets
Research note, 17 December 2026. Stronger admissibility companion to the [arbitrary-old-set obstruction](erdos-turan-triangular-mixed-barrier.md). This disproves a uniform mixed-extension gate for the **triangular candidate family**, not the conjecture: the obstructing old set is already a finite basis, so it is itself an acceptable new set if that triangular restriction is removed.

## 1. Statement

Fix \(d\ge1\) and \(0<\theta<1/4\). For all sufficiently large primes \(p\), there is a finite set \(D\subseteq V=\mathbb F_p^{2d}\) satisfying
\[
 |D|\asymp_d p^d,\quad D+D=V,\quad \max_v r_{D,D}(v)\le C_d,
\]
such that **every** triangular parabola table \(U=G^{-1}T(F)\) (even with its nonempty list of at most three nonzero slopes varying between accepted prefixes) satisfies
\[
         \max_v r_{D,U}(v)\ge\left\lfloor\frac{\theta\log p}{\log\log p}\right\rfloor.
\]
Representations are ordered. The family is as in [Asaka Astronage, Hexagon:2612.00888v1](https://hexagonmath.org/pdf/2612.00888v1), Lemma 2.2 and Proposition 4.4, where the relevant dimension is \(d=16\). Consequently the cutoff there has the correct order of growth within this candidate family even against some old sets with uniformly bounded self loads and complete cyclic-field coverage.

## 2. A shifted-fibre model of bounded complete old sets

Write \(V=Q_0\times\mathbb F_p(t)\times\mathbb F_p(y)\) with \(Q_0=\mathbb F_p^{2d-2}\), \(Q=Q_0\times\mathbb F_p(t)\). For \(d\ge2\) identify \(Q_0\) with \((\mathbb F_{p^{d-1}})^2\) additively and let \(S_0\) be the union of the three Tang–Chen parabolas \((x,a x^2)\). The algebraic proof in [Astronage Lemma 2.1](https://hexagonmath.org/pdf/2612.00888v1) works over every odd finite field of at least 11 elements: choose a nonsquare \(w\notin\{-1,-3,-1/3\}\) and slopes \(1,w,2w/(1+w)\). Then \(S_0+S_0=Q_0\) and \(r_{S_0,S_0}\le18\). In addition
\[
 r_{S_0,-S_0}(a)\le18\quad(a\ne0).
\]
Indeed for two different slopes a prescribed difference has a genuine quadratic equation for the first horizontal coordinate; equal slopes give a nonconstant linear equation if their horizontal difference is nonzero, and no solutions if it is zero and the vertical difference is nonzero. Sum over the at most nine ordered slope choices. We have \(p^{d-1}\le|S_0|\le3p^{d-1}\). For \(d=1\) take the singleton in the zero space; the nonzero-difference statement is vacuous.

Let \(X,B\subseteq\mathbb F_p\) be fixed complete cyclic bases with bounded ordered count, e.g. Tang–Chen [A basis of \(Z_m\)](https://www.impan.pl/shop/publication/transaction/download/product/87680), Colloq. Math. 104 (2006), pp. 99–103, Theorem, which gives bound 768 for sufficiently large moduli. The count bounds and completeness give \(|X|,|B|\asymp\sqrt p\); choose them equal if desired. Put \(S=S_0\times X\subseteq Q\). Choose independent uniform shifts \(\xi_s\in\mathbb F_p\) for all \(s\in S\), and set
\[
                 D=\bigcup_{s\in S}\{s\}\times(B+\xi_s).
\]
**Every outcome** has size \(|S||B|\asymp p^d\), covers \(V\) by two sums, and has self count at most \(18\cdot768^2\). In fact a tag target in \(Q\) has at least one and at most \(18\cdot768\) ordered pairs of tags, and translated copies of \(B\) have exactly the shifted representation function of \(B+B\) for each pair of tags. This includes a tag paired with itself.

## 3. Candidate geometry and many useful target fibres

The triangular family has logarithmic size \(O_d(p^{d-1}\log p)\): at level \(i\) only the at most \((3p)^i\) accepted prefixes need parameters for shifts (and optionally slopes), and at most \(p^{4d^2}\) choices for \(G\) are available. Each set has \(p^d\le |U|\le(3p)^d\).

Each \(U\) meets any affine line in at most six points. In the table chart, use the first plane in which the line direction is nonzero; the previous prefix is constant, and the image in this plane is an injectively parametrized line. A line meets each nonzero-slope parabola in at most two points. Also every affine **hyperplane** meets \(U\) in at most \(6(3p)^{d-1}\) points: pull the hyperplane back to the chart and use the last plane on which its linear functional is nonzero. For every earlier accepted prefix it prescribes a line in that plane, leaving at most six choices; all later planes have at most \(3p\) children each. Both properties hold after \(G^{-1}\).

For a fixed candidate \(U\), let \(E=\pi_Q U\subseteq Q\). The line bound gives \(|U|/6\le|E|\le|U|\). Every section \(E\cap\{t=b\}\) has at most \(6(3p)^{d-1}\) points by the hyperplane bound on its preimages in \(U\). Let \(R(q)=r_{S,E}(q)\), so the sum over \(Q\) is \(|S||E|\asymp p^{2d-1/2}\). Its squared sum is \(O_d(p^{2d})\). To see this, let \(R_E(a,b)=r_{E,-E}(a,b)\), and let \(f(t)\) be the sizes of the sections of \(E\) over \(t\). The difference identity and the bounds on \(S_0\) give
\[
\begin{aligned}
 \sum_q R(q)^2
  &=\sum_{a,b}r_{S_0,-S_0}(a)r_{X,-X}(b)R_E(a,b)\\
  &\le |X|^2\left(|S_0||E|+18\max_b\sum_a R_E(a,b)\right).
\end{aligned}
\]
Here \(R_E(0,b)\le|E|\) and \(\sum_a R_E(a,b)=\sum_t f(t)f(t-b)\le\max_t f(t)\,|E|\). These inequalities give the claimed order, since \(|X|^2=O(p)\). As \(|Q|=p^{2d-1}\), Cauchy applied to the targets with \(R\) at least half its mean shows that a fixed positive fraction of all quotient targets have \(R(q)\ge c_d\sqrt p\). At each such target the qualifying tags \(s\) are distinct, since their partner \(q-s\) is uniquely determined.

## 4. Bounded differences defeats the table entropy

At a good quotient target \(q\), choose \(\lfloor c_d\sqrt p\rfloor\) qualifying tags and one \(U\)-point over each partner \(q-s\). For any full target \((q,y)\), each chosen \(U\)-point gives a mixed representation independently with probability \(|B|/p\asymp p^{-1/2}\), by its own uniform shift \(\xi_s\). Thus for \(k=O(\log p/\log\log p)\) the probability of at least \(k\) mixed representations is at least \(c_1 c_2^k/k!\), for fixed positive constants \(c_1,c_2\) (use the exactly-\(k\) term of the binomial law, and \(k=o(\sqrt p)\)). Repetitions across **different** targets need not be independent.

Let \(Z\) count the full targets with at least \(k\) mixed representations for the fixed \(U\). Then \(\mathbb EZ\ge c_3 p^{2d}c_2^k/k!\). Changing a single tag shift can affect only sums in the old or new tag fibre plus \(U\), so changes \(Z\) by at most \(2|B||U|=O_d(p^{d+1/2})\). Apply [McDiarmid’s bounded-differences inequality](https://doi.org/10.1017/CBO9781107359949.008) in the \(|S|=O_d(p^{d-1/2})\) independent shifts:
\[
  \Pr(Z=0)\ \le\
       \exp\!\left(-c_4 \frac{p^{d-1/2} c_2^{2k}}{(k!)^2}\right).
\]
For \(k=\lfloor\theta\log p/\log\log p\rfloor\) the exponent is at least \(p^{d-1/2-2\theta-o(1)}\) up to constants; since \(\theta<1/4\), it exceeds \(O_d(p^{d-1}\log p)\). A union bound over all candidate \(U\) yields one fixed \(D\) defeating the family. This does not claim a lower constant \(1\) under bounded self loads; the unrestricted-old-set companion gets any \(\theta<1\).

## 5. Integer old-set transfer and exact remaining scope

Use the fixed-coordinate base-\(p\) flattening \(E_{\rm dig}: V\to\mathbb Z/p^{2d}\mathbb Z\) in Astronage §5. Let \(M=p^{2d}\), and let \(\mathcal H\) be the possible carry patterns, of size at most \(2^{2d}\) including 0. Standard representatives \(P_*=[E_{\rm dig}(D)]\) lie in \([0,M)\) and have bounded **ordinary** self counts: for a given integer sum choose its carry correction in \(\mathcal H\), fixing a field target; the field sum cap is uniform. Similarly each of the at least \(k\) mixed field pairs at one target has ordinary flattened sum in one of at most \(2|\mathcal H|\) values, so for every candidate \(U\) some ordinary mixed count of \(P_*\) and \([E_{\rm dig}(U)]\) is at least \(k/(2|\mathcal H|)\).

One can also make the old set a finite ordinary stage with a whole interval covered and still bounded self: let \(C_D=E_{\rm dig}(D)-\mathcal H\bmod M\) and take
\[
  P_L=\{jM+[c]_M:1\le j\le L+1,\ c\in C_D\}
\]
for any fixed \(L\ge1\). Astronage Lemmas 5.1–5.2 give coverage of \([3M,(2L+3)M)\), self count at most \((L+2)|\mathcal H|^3\max r_{D,D}\), and size \(O_{d,L}(p^d)\). Both \(P_L\) and the stage \(T_L\) from \(U\) retain \(M+[E_{\rm dig}(D)]\) and \(M+[E_{\rm dig}(U)]\), respectively, so the mixed lower bound survives at translated sums. This transfer uses ordinary carries, not an identification of the cyclic group with the vector group as groups.

This is a genuine obstruction even after adding bounded self counts and finite-window coverage to the admissibility conditions of an arbitrary-old-set lemma. It does not show that the specific old union at the next larger prime of Astronage's recursive schedule ever equals these witnesses, or obstruct a restricted invariant of old stages chosen jointly. It does not preclude finite bases outside the triangular candidate family. Indeed \(D\) itself supplies one such \(U\) with uniformly bounded \(r_{D,U}\) since \(D+D=V\) and \(r_{D,D}\ll1\).
