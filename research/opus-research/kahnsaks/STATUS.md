# Kahn–Saks monotonicity of the order polynomial

AI-generated research draft. Not peer reviewed.

**Question.** For a finite poset P with n elements let Omega(P,t) be the number of maps
f: P -> {1,...,t} with p<q => f(p)<=f(q). Is Omega(P,t)/t^n nonincreasing over all integers t>=1?
Stanley, *Enumerative Combinatorics* 1, 2nd ed., Exercise 3.163(b)
(<https://math.mit.edu/~rstan/ec/ec1.pdf>); Chan–Pak–Panova, *Effective poset inequalities*,
Conjecture 4.12 (<https://arxiv.org/abs/2205.02798>).

**Verdict: PARTIAL. The conjecture for all posets is NOT solved here, and no counterexample was found.**

Proved below:

* **Theorem A.** The conjecture holds for P whenever some chordal graph G satisfies
  (cover graph of P) ⊆ G ⊆ (comparability graph of P). In particular it holds for every poset whose
  Hasse diagram is a forest (any orientation of the edges), and for every poset with chordal
  comparability graph.
* **Theorem B.** For *every* finite poset, Omega(P,3)/3^n <= Omega(P,2)/2^n.
  (Equivalently: a distributive lattice with n join-irreducibles has at most (3/2)^n |L| pairs x<=y.)
* **Computation C.** The conjecture holds for every poset with n<=8, all t (exact integers).

Combined with the closure under disjoint union and ordinal sum in the earlier repository note
`kahn-saks-order-polynomial-series-parallel.md`, Theorem A extends to all posets built by those two operations
from the posets it covers.

Not claimed: any step t -> t+1 with t>=3 for general posets; Conjecture R below; novelty beyond a web/arXiv search.

Literature: a search (Dec 2026) found no resolution. M. Aires, "Proof of the Kahn–Saks Conjecture"
(arXiv:2609.30895), concerns a different question: its abstract (checked; full paper not read) is about the
balance constant delta(P) -> 1/2 for linear extensions of posets of large width.

Notation: T=t+1; K_t(P) = set of order-preserving maps P->[t]; h(x) = -x log x-(1-x)log(1-x); H = entropy (nats).

---

## 1. Proof of Theorem A

Since G lies between the cover graph and the comparability graph, f is order preserving iff f(p)<=f(q) for every
edge p<q of G. Every edge of G joins comparable elements, so cliques of G are chains.

Take a perfect elimination order z_1,...,z_n of G: the neighbours of z_j in Q_j := {z_{j+1},...,z_n} form a clique.
For x: Q_j -> [s] monotone along the edges of G[Q_j], let E_j^s(x) be the number of ways to extend x to a map
P->[s] monotone along all edges of G. Then E_0=1, E_n^s = Omega(P,s).

**Placing z_j.** Let C be the set of neighbours of z_j in Q_j, a chain. Let l be the largest element of C
below z_j and u the smallest above z_j; put m=x(l), M=x(u), with the conventions m=1 if l is absent, M=s if u is
absent. l and u are adjacent, so m<=M. The value v of z_j is admissible iff m<=v<=M, and then (x,v) is monotone
along G[Q_{j-1}]. Hence E_j^s(x) = sum_{v=m}^{M} E_{j-1}^s(x,v), and all E_j^s(x) are positive.

**Compatible laws.** Fix t>=1 and x: Q_j->[T] monotone along G[Q_j]. A law J of a random d in {0,1}^{Q_j} is
*compatible with x* if

1. P(d_p=1) = (x_p-1)/t for each p;
2. for each edge p<q of G[Q_j]: d_p<=d_q almost surely, and d_p=d_q almost surely if x_p=x_q.

Then d_p=0 if x_p=1 and d_p=1 if x_p=T, so x-d takes values in [t]; by 2 it is monotone along G[Q_j].

**Claim (R_j), 1<=j<=n.** For every x and every compatible J,

    E_J[ E_j^t(x-d)^(-1/j) ]  <=  (T/t) * E_j^T(x)^(-1/j).

For j=n, Q_n is empty and (R_n) reads Omega(P,t)^(-1/n) <= (T/t) Omega(P,T)^(-1/n), i.e.
Omega(P,T)/T^n <= Omega(P,t)/t^n. So (R_n) is Theorem A.

*Extension of J.* Let z=z_j, with l,u,m,M as above for s=T (an absent l has d_l=0, an absent u has d_u=1; this
agrees with condition 1 for levels 1 and T). By 2, (d_l,d_u) is 00, 01 or 11, and by 1
P(11)=(m-1)/t, P(01)=(M-m)/t, P(00)=(T-M)/t. For v in [m,M] extend d to z using fresh randomness:

    d_z=0 on 00;   d_z=1 on 11;   P(d_z=1 | d)=(v-m)/(M-m) on 01.

If M=m the case 01 has probability 0. Call the joint law J^v. It is compatible with (x,v):
P(d_z=1)=(m-1)/t+(v-m)/t=(v-1)/t. If v=m then d_z=d_l; if v=M then d_z=d_u; always d_l<=d_z<=d_u. For another
neighbour p<z of z we have p<l, adjacent to l, so d_p<=d_l<=d_z; if moreover x_p=v then x_p=m=v, so
d_p=d_l=d_z. Symmetrically above z. The marginal of J^v on Q_j is J, independent of v.

*Counting.* Put b_d(y)=E_{j-1}^t(x-d,y) and B_d=sum_y b_d(y)=E_j^t(x-d), where y runs over
[m-d_l, M-d_u] (for absent l or u this is also the right range in [t]). For given d,

    sum_{v=m}^{M} E[ b_d(v-d_z) | d ]  =  B_d              on 00 and on 11,
                                        =  (1+1/(M-m)) B_d  on 01,

because on 01 each y in [m,M-1] receives weight (1-(y-m)/(M-m)) from v=y and (y+1-m)/(M-m) from v=y+1. Therefore

    E_J[ B_d^(-1) sum_v E[b_d(v-d_z)|d] ] = 1 + P(01)/(M-m) = 1+1/t = T/t.          (1)

(If M=m then P(01)=0 and the left side is 1 <= T/t.)

*j=1.* Here b_d=1 and l':=M-m+1=E_1^T(x). So E_J[1/B_d] = (1-(l'-1)/t)/l' + 1/t = T/(t l'), which is (R_1) with
equality (the 01 term is (l'-1)/t * 1/(l'-1) when l'>1; for l'=1 it is absent and E[1/B_d]=1<=T/t).

*j-1=k>=1 => j=k+1.* For positive random variables U,L, Hölder with exponents (k+1)/k and k+1 applied to
L = U^(-1/(k+1)) * (L U^(1/(k+1))) gives

    (E U^(-1/k))^(-k)  <=  E[L^(k+1) U] / (E L)^(k+1).                               (2)

By (R_k) at (x,v) with J^v, then (2) with U=b_d(v-d_z), L=B_d^(-1/(k+1)) (a function of d on Q_j only, so E L does
not depend on v),

    E_k^T(x,v) <= (T/t)^k (E_{J^v} b_d(v-d_z)^(-1/k))^(-k) <= (T/t)^k E_{J^v}[B_d^(-1) b_d(v-d_z)]/(E_J B_d^(-1/(k+1)))^(k+1).

Sum over v in [m,M] and use (1): E_{k+1}^T(x) <= (T/t)^(k+1) (E_J B_d^(-1/(k+1)))^(-(k+1)), which is (R_{k+1}). ∎

**Where chordality is used.** Only in placing z: the neighbours of z must be pairwise comparable, so that 1 and 2
force the pattern (d_l,d_u) and no constraint links z to an element incomparable with it.

---

## 2. Proof of Theorem B

**Lemma B.** For probability laws mu_i=(a_i,b_i,c_i), i=1,2, on {1,2,3} there is a coupling (X_1,X_2) with

    H(1{min(X_1,X_2)>=2}) + H(1{max(X_1,X_2)=3})  >=  H(mu_1)+H(mu_2) - 2 log(3/2).

*Lemma B implies Theorem B.* Let p_1,...,p_n be any enumeration of P and f uniform on K_3(P). Construct (f_1,f_2)
sequentially: given both histories on p_1..p_{j-1}, let mu_i be the conditional law of f(p_j) given that f agrees
with f_i on p_1..p_{j-1}, and draw (f_1(p_j),f_2(p_j)) from the coupling of Lemma B. Each f_i is uniform on K_3(P).
Define g_1(p)=2 iff min(f_1(p),f_2(p))>=2 and g_2(p)=2 iff max(f_1(p),f_2(p))=3 (value 1 otherwise). Both are
nondecreasing functions of (f_1(p),f_2(p)), the same function for every p, so g_1,g_2 lie in K_2(P). Conditioning
g_i(p_j) on the full history (which determines the earlier values of g_i) and applying the lemma at each step,

    2 log Omega(P,2) >= H(g_1)+H(g_2) >= H(f_1)+H(f_2) - 2n log(3/2) = 2 log Omega(P,3) - 2n log(3/2). ∎

*Proof of Lemma B.* Let A=P(some X_i=1), B=P(some X_i=3). The left side is h(A)+h(B). Put alpha=P(1,1)=a_1+a_2-A,
gamma=P(3,3)=c_1+c_2-B. Take x_13=min(a_1-alpha, c_2-gamma), x_31=min(a_2-alpha, c_1-gamma), and fill the rest of
the 3x3 table from the marginals. If max(0,a_1+a_2-1)<=alpha<=min a_i and likewise for gamma, all entries are
nonnegative except possibly x_22 = 1-A-B+x_13+x_31. So we need

    x_13+x_31 >= A+B-1.                                                             (F)

Call the pair (a_1,a_2) type H if max a_i>1/2, L if a_1+a_2<1/2, M otherwise; same for c. Default choice:
A = max a_i (H), 1/2 (M), a_1+a_2 (L); same for B. The bounds on alpha,gamma hold (type M: alpha=a_1+a_2-1/2<=min a_i
as max a_i<=1/2). If neither pair is H, A+B<=1 and (F) is trivial. Up to the reversal 1<->3 and swapping the indices
let the a-pair be H with a_1>=a_2, so A=a_1, alpha=a_2, and c_1<1/2.

Exception: if also a_2>1/2, set B=min(c_1+c_2, 1-a_2). This B is <1/2 and >=max c_i, because c_i<=1-a_i<=1-a_2.

(F) for A=a_1. (In every case B-c_1>=a_1+B-1, i.e. c_2-gamma>=A+B-1, because a_1+c_1<=1.) It remains to have
a_1-a_2>=a_1+B-1, i.e. B<=1-a_2; then x_13 alone suffices. This holds if a_2<=1/2 and B<=1/2; it holds in the
exceptional case by choice of B; and if the c-pair is H then B=c_2 (as c_1<1/2) and c_2<=1-a_2.

Entropy inequality; write g=log(9/4)=2 log(3/2).

*(M,M)*: h(A)+h(B)+g = 2 log 3 >= H(mu_1)+H(mu_2).

*A=a_1>1/2, B=1/2*: H(mu_1)<=h(a_1)+(1-a_1)log 2<=h(a_1)+(1/2)log 2 and H(mu_2)<=log 3; and
log 2+g-(1/2)log 2-log 3 = log(3 sqrt 2/4)>0.

*A=a_1>1/2, B=c_2>1/2*: H(mu_1)<=h(a_1)+(1/2)log 2, H(mu_2)<=h(c_2)+(1/2)log 2, and g>log 2.

*a_1>=a_2>1/2, B=1-a_2*: H(mu_i)<=h(a_i)+(1/2)log 2, h(B)=h(a_2), and g>log 2.

For the remaining cases set, for 0<=s<=1/2, G(s)=h(s)-2h(s/2)+s log 2+log(9/8). Then G'(s)=log(2(1-s)/(2-s))<=0, so
G(s)>=G(1/2)=(1/2)log(3^7/2^11)>0, since 2187>2048.

*A=1/2, B=c_1+c_2=:s<1/2 (type M,L)*: H(mu_i)<=h(c_i)+(1-c_i)log 2, and h(c_1)+h(c_2)<=2h(s/2). So the slack is at
least log 2+h(s)+g-2h(s/2)-(2-s)log 2 = G(s)>0.

*A=a_1>1/2, B=x+y<=1/2 with x=c_1,y=c_2 (type H,L, and the exceptional case with B=c_1+c_2)*:
H(mu_1)=h(a_1)+(1-a_1)h(x/(1-a_1))<=h(a_1)+(1/2)h(2x), because w->w h(x/w) is nondecreasing and 1-a_1<=1/2;
H(mu_2)<=h(y)+(1-y)log 2. So the slack is at least
Phi(x,y)=h(x+y)-h(y)-(1/2)h(2x)+y log 2+log(9/8). As a function of x its derivative is h'(x+y)-h'(2x), which is <=0
for x<=y and >=0 for x>=y (h' is decreasing).
 - If y<=1/4 the minimum over x in [0,1/2-y] is at x=y: Phi(y,y)=(1/2)G(2y)+(1/2)log(9/8)>0.
 - If y>1/4 then x<=1/2-y<y, so the minimum is at x=1/2-y, where Phi equals
   Z(y)=log 2+log(9/8)+y log 2-h(y)-(1/2)h(2y), using h(1-2y)=h(2y). Z is convex on [1/4,1/2], Z(2/7)>0.069 and
   Z'(2/7)=log 2-log(5/2)-log(3/4)=log(16/15)<0.065; the tangent at 2/7 gives Z(y)>=0.069-0.065(2/7-1/4)>0.

*A=a_1+a_2=2a<1/2, B=c_1+c_2=2c<1/2 (type L,L)*: by concavity H(mu_1)+H(mu_2)<=2H(a,1-a-c,c). With r=a+c<1/2,
H(a,1-a-c,c)<=h(r)+r log 2. By concavity h(2a)+h(2c)>=h(2r) if r<=1/4, and >=log 2+h(2r-1/2) if 1/4<=r<=1/2
(extreme points of a+c=r, 0<=a,c<=1/4).
 - r<=1/4: slack >= h(2r)-2h(r)-2r log 2+g = G(2r)+(1-4r)log 2 >0.
 - r>=1/4: slack >= U(r)=log 2+h(2r-1/2)-2h(r)-2r log 2+g. With w=2r-1/2, U''(r)=-4/(w(1-w))+2/(r(1-r))
   <= -16+32/3<0, so U is concave; U(1/4)=G(1/2)>0 and U(1/2)=log(9/8)>0.

All cases, up to the two symmetries, are covered. ∎

---

## 3. Computation C (n<=8)

Let e_k be the number of order-preserving surjections P->[k], s_k the number of surjections of an n-set onto [k], and
p_k=e_k/s_k. A uniform random word in [t]^n with exactly k distinct values induces a uniform surjection onto [k], so
Omega(P,t)/t^n = E[p_{N_t}], N_t = number of distinct values. P(N_t=k)=s_k C(t,k)/t^n, and
P(N_{t+1}=k)/P(N_t=k) is a constant times (t+1)/(t+1-k), increasing in k, so N_t is stochastically increasing in t.
Hence **p_k nonincreasing in k implies the conjecture for P for all t**. `enumerate_blocks.cpp` verifies
p_1>=...>=p_n in exact integers for all naturally labelled posets with n<=8 (2 800 472 at n=8). It also verifies
that h*_d(P)/Eulerian(n,d) is nonincreasing in d. Neither statement is proved in general.

---

## 4. Conjecture R, the natural general form of the induction

For Q ⊂ P induced, k=|P\Q|>=1, x in K_T(Q), let E^s(x) be the number of extensions of x to K_s(P). Let
theta_i(v)=v-1{v>i}, i=1..t (merge the labels i and i+1). **Conjecture R:**

    sum_{i=1}^{t} E^t(theta_i x)^(-1/k)  <=  (t+1) E^{t+1}(x)^(-1/k).

Q=∅ is exactly the Kahn–Saks conjecture. k=1 is an identity for a nondegenerate interval. The relation is stable under
products (Hölder, exponents k_1+k_2). It passed a floating-point test for all posets with n<=5 and all Q,x, for
t<=8,7,5,3 at n=2,3,4,5 (`relation_R.cpp`), and adversarial optimisation in the family "one free element interacting
with a fixed element at every level through blocks of arbitrary real size".

**The missing step.** R would follow for all P by integrating out one element z at a time as in Section 1 if compatible
couplings existed. For z incomparable to p in Q but with a common upper bound w in P\Q, the case k=1 forces d_z=d_p
when both sit at the same level m (otherwise max(x_p,x_z) drops with probability <(m-1)/t). Together with
P(d_z=1)=(v-1)/t this is incompatible with (1): given d_p=1 the probability of d_z=1 would have to rise from 0 at
v=1 to 1 at v=m, with slope 1/(m-1)>1/t. The left side of (1) then exceeds T/t by a term proportional to
q_1(m-1)+q_0(m)-q_1(m)-q_0(m-1)>=0 (q_d = law b_d/B_d), a positive-correlation term. In examples the excess is
absorbed by the slack in Hölder's inequality (2), but the exponent -1/k is too weak to record that slack when only a few of
the k eliminated elements see both p and z. A stronger inductive hypothesis (per-element rather than one global exponent)
seems to be needed. The smallest poset showing the problem is {p,z}<{w_1,w_2}, comparability graph a 4-cycle; that poset
itself is series-parallel, hence covered by closure.

---

## 5. Dead ends (do not repeat)

1. **One element at a time.** For n<=7, Omega(P,t)/(t Omega(P-x,t)) is nonincreasing in t for *every* x. This is
   false in general: let y have 20 elements below and 30 above (two antichains). Then E_t[f(y)-1]/t is 0.2818 at t=3 and 0.2529
   at t=4, so attaching x above y gives a ratio that increases from t=3 to t=4. Small enumerations are misleading here.
2. **Pointwise forms** t P_{t+1}(max_S f<=k) <= (t+1-k)P_t(max_S f<=k)+(k-1)P_t(max_S f<=k-1): false for the 2-chain
   (t=3,k=3).
3. **A single monotone map** [t+1]^m -> [t]^m with nearly equal fibres would prove everything. Heuristically (not
   proved) it cannot exist: coordinates of the image are increasing functions of independent variables, so approximate
   independence forces essentially disjoint dependence, and one letter of [3] does not map uniformly to [2].
4. **Extending Lemma B.** The analogue with t copies, y_j=theta_{t+1-j}(j-th order statistic), is an equality at the
   uniform law, and survived numerical search for t=2,3 (t=2 is Lemma B). It *fails* for t=4 with all laws uniform on {2,3,4,5}: the
   optimal total entropy is below the requirement by about 0.0062 (`onedim_t4_failure.py`: primal 4.64624, dual upper
   bound 4.64644, required 4.65260; floating point). Asymptotically
   intervals of length l<<t cost (2 log 2)/t against an allowance of about 1/t. The case t=3 of that lemma
   would give the step 3->4 for all posets; it is numerically supported only.
5. **One shared theta_i with entropy or geometric means** loses the same factor 2 log 2 in place of 1. The harmonic exponent
   -1/k in Section 1 is what removes this loss.
6. **Induction on t by re-merging a block of s+1 labels** (s<t) gives
   Omega(P,t)/Omega(P,t+1) >= E[(s/(s+1))^{N_I}], N_I = number of elements in the block, exact for antichains; but
   averaging over blocks loses about 1/(2t^3) per element when the block sizes do not fluctuate.
7. **Counterexample search.** Cores of <=3 elements with antichain blocks of arbitrary real multiplicities
   (t<=6 for cores of 1 or 2 elements, t<=4 for 3): the gap log(Omega(t)/t^n)-log(Omega(t+1)/(t+1)^n) never went below 0
   (up to rounding). In the limit of large multiplicities the inequality is a theorem: merge a uniformly random pair
   i,i+1 and use (l-1)log(l/(l-1)) <= t log((t+1)/t) for l<=t+1.

---

## 6. Files

* `verify.py` — `python verify.py` (numpy, networkx; under 1 min). Expected: A1 about -1e-16; A2 violations 0; B1 min slack
  positive (8.6e-4), min entry and marginal error about 1e-16; B2 violations 0; C True. A1 tests (R_j) for the compatible law
  "shared uniform cut" only; B1 tests the explicit coupling of Section 2.
* `enumerate_blocks.cpp` — `g++ -O2 -o eb enumerate_blocks.cpp && ./eb 8`. Expected `n=8 2800472 fail pk 0 gd 0`.
  Run for n=2..8.
* `relation_R.cpp` — `g++ -O2 -o relR relation_R.cpp && ./relR n T`, e.g. `4 5`. Expected `bad 0`.
* `onedim_t4_failure.py` — the t=4 failure in item 5.4 (scipy). Expected slack bound about -0.00617.
* `onedim_lemma_search.py` — random search of item 5.4, a relaxed form of the optimisation (several minutes). In one of
  18 comparisons its value differed from the full coupling solver (t=3), so its positive results are only heuristic.
