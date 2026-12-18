# Exact optimal threshold in van der Laan's two-state work/repair example

Proposed proof, not externally refereed. This is a companion to [the periodic-optimality proof](van-der-laan-work-repair-periodic-optimality.md), which gives a direct frequency optimization and proves van der Laan's [2011 conjecture](https://doi.org/10.1017/S0269964811000039) for the nine-period action word. We now verify the different structural premise that his [2010 Tinbergen Discussion Paper 10-036/4, Example 39 and §7.1](https://papers.tinbergen.nl/10036.pdf#page=42) left open for this example: the fully observed probability-state control problem has a stationary deterministic threshold optimizer (his Condition 36). The threshold on the probability \(x\) of good state is exactly
\[
x_*=\frac{372461}{703125}=0.5297223111\ldots .
\]
Work uniquely maximizes the average-cost Bellman action value for \(x>x_*\), repair uniquely maximizes it for \(x<x_*\), and both maximize at equality. The corresponding bad-state threshold is \(1-x_*\). An exact rational Bellman certificate establishes this stronger action-by-action statement, rather than just checking that a chosen threshold reproduces the desired orbit.

## 1. Finite Bellman certificate

Code action \(1\) for work and action \(0\) for repair. Then \(f_u(x)=s_u x+t_u\) with \(s_0=7/10,t_0=3/10,s_1=4/5,t_1=0\), and expected reward \(u x\). Let \(w=(1,1,0,1,0,1,0,1,0)\), \(g=1854185/5398383\) its exact period reward, and \(\ell_j(x)=A_j x+B_j\) its nine cycle-phase affine bias functions, with cyclic indices. Their defining equations are
\[
\ell_j=\mathcal T_{w_j}\ell_{j+1},\qquad
(\mathcal T_u\ell)(x)=u x+\ell(f_u(x))-g,\qquad B_0=0.
\tag{1}
\]
To compute them start with \(A_j=\sum_{k=0}^8 w_{j+k}\prod_{r<k}s_{w_{j+r}}/(1-\prod_{r=0}^8s_{w_r})\), and use (1) for the intercepts. The closing equation holds because \(g\) is the average reward on the periodic probability trajectory; equivalently sum (1) evaluated at the corresponding period probabilities after determining the first eight intercept relations.

A string \(z=u_1\cdots u_k j\) of binary action digits followed by a phase digit \(j\in\{0,\ldots,8\}\) represents the affine function \(\ell_z=\mathcal T_{u_1}\cdots\mathcal T_{u_k}\ell_j\). Its last two digits can be replaced by the single phase \(j-1\bmod9\) whenever \(u_k=w_{j-1}\), by (1). Repeating gives its canonical string; all membership checks below are on these literal strings. Set
\[
Z=\texttt{006 008 001 02 04 06 08 01 2 4 6 8 1 3 5 7 0 13 15 17 10 113 115},
\qquad H=\max_{z\in Z}\ell_z.
\]
The following exact facts suffice:

* The listed slopes increase strictly, and the consecutive line intersections are strictly increasing between 0 and 1. Thus these are exactly the ordered active intervals of \(H\).
* Of the 46 canonical strings formed by prepending \(u\in\{0,1\}\) to \(z\in Z\), those that belong to \(Z\) are precisely one copy of every member of \(Z\). Each remaining line is below \(H\) by at least \(10555/10796766>0\) throughout \([0,1]\).
* In the listed order, the first 12 retained lines come from prepending action \(0\), and the remaining 11 from prepending action \(1\); their separating knot is \(x_*\).

For independently reproducible verification, the following is the entire rational computation. On an interval between consecutive knots the difference \(H-\ell_z\) is affine, so its minimum is attained at a checked endpoint. The ordered-crossing test for the envelope is elementary: at \(x\) between the intersections before and after line \(i\), the consecutive comparisons telescope to show line \(i\) dominates all earlier and later ones.

~~~python
from fractions import Fraction as F
a, b = F(4,5), F(7,10)
s, t = (b,a), (1-b,F(0))
w = (1,1,0,1,0,1,0,1,0)

# Period probability x and gain g.
p, q = F(1), F(0)
for u in w:
    p, q = s[u]*p, s[u]*q+t[u]
x, reward = q/(1-p), F(0)
for u in w:
    reward += u*x
    x = s[u]*x+t[u]
g = reward/9
assert g == F(1854185,5398383)
A = []
for j in range(9):
    p, v = F(1), F(0)
    for k in range(9):
        u = w[(j+k)%9]
        v += p*u
        p *= s[u]
    A.append(v/(1-p))
B = [F(0)]
for j in range(8):
    B.append(B[-1]+g-t[w[j]]*A[j+1])
assert B[-1]+g-t[w[8]]*A[0] == 0

def canon(z):
    while len(z)>1 and int(z[-2]) == w[(int(z[-1])-1)%9]:
        z = z[:-2]+str((int(z[-1])-1)%9)
    return z

def line(z):
    j = int(z[-1])
    u, v = A[j], B[j]
    for c in z[-2::-1]:
        h = int(c)
        u, v = h+s[h]*u, v+t[h]*u-g
    return u, v

Z = '006 008 001 02 04 06 08 01 2 4 6 8 1 3 5 7 0 13 15 17 10 113 115'.split()
L = [line(z) for z in Z]
assert all(L[i][0]<L[i+1][0] for i in range(22))
X = [F(0)]+[(c-d)/(v-u) for (u,c),(v,d) in zip(L,L[1:])]+[F(1)]
assert all(x<y for x,y in zip(X,X[1:]))
P = [(h,canon(str(h)+z)) for z in Z for h in (0,1)]
assert sorted(z for h,z in P if z in Z)==sorted(Z)
f = lambda x: max(u*x+v for u,v in L)
gap = min(f(x)-u*x-v for h,z in P if z not in Z
          for u,v in [line(z)] for x in X)
assert gap == F(10555,10796766)
first = {z:h for h,z in P if z in Z}
assert [first[z] for z in Z] == [0]*12+[1]*11
assert X[12] == F(372461,703125)
~~~

Action \(u\) applied to \(H\) induces exactly its 23 prepended lines, since an affine composition commutes with the maximum. The checks prove \(H=\max_{u=0,1}\mathcal T_u H\) and give the exact maximizing action regions, including equality at the one separating knot (all other knots have both neighboring lines coming from the same action). The Bellman inequality bounds every \(N\)-epoch reward by \(Ng+H(x_0)-H(x_N)\). A threshold selector always attains equality; \(H\) is bounded, so its average gain is \(g\) from every initial probability.

## 2. Eventual action period, and parameter stability

An active line with its prefix actions followed by its phase of \(w\) provides a maximizing path: if \(H(x)=\ell_z(x)=\mathcal T_u\ell_{z'}(x)\), then \(H(x)\le\mathcal T_uH(x)\le H(x)\), so the tail line is active at \(f_u(x)\). Here removing the initial action of a non-phase string in the list leaves a string in the list, and the successor of any phase string is the next phase, also in the list. Its prefix has length at most two. No path can visit \(x_*\) twice. Indeed the composite of any nonempty \(k\)-step word has form \((A x+B)/10^k\), where \(B\) is integral and \(A\) is a product of \(7\)'s and \(8\)'s. Its fixed probability in reduced form therefore has denominator not divisible by 5; the denominator of \(x_*\) is divisible by 5. This rules out a return. Before the exceptional tie is encountered, any greedy selector coincides with a path from an active line. At the tie either chosen action has an active line representing it, and thereafter all greedy actions are unique. Thus from any initial state, every selector of maximizing actions is eventually periodic with the conjectured word, up to phase.

The threshold mechanism itself is stable for both affine transition parameters and affine one-step rewards. For sufficiently small admissible perturbations, the cycle-phase biases are continuous functions of the parameters (their slope denominator is \(1-\prod s_{w_j}>0\); \(g\) follows from the periodic trajectory). The literal symbolic identities (1), canonical reductions, and retained-string membership persist. Distinct slopes, ordered internal intersections, and the positive uniform gap for the discarded lines are strict and persist by continuity on the compact state interval. Consequently these perturbed models retain an optimal threshold given by the same two line labels' intersection, and \(w\) remains an optimal period. The explicit no-return observation is asserted only for the original rational parameter values.
