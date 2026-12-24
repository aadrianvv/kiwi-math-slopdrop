# Ehrhart positivity for two-terminal networks with Wheatstone blocks

Research proof, 17 December 2026. The state gluing and exact cone certificate have been independently checked.

The Wheatstone block is the two-terminal graph obtained by deleting an edge of \(K_4\), taking the endpoints of the deleted edge as the terminals. Form any two-terminal network recursively from simple edges and Wheatstone blocks by the usual parallel and series compositions, always using disjoint copies before the stated terminal identifications. Parallel composition identifies the two terminal pairs; series composition identifies one terminal of each network, leaving the other two as the new poles. Parallel edges, if any, remain distinct.

**Theorem.** The graphic matroid of every such network, with or without one additional edge directly between its terminals, has a nonnegative-coefficient Ehrhart polynomial. Networks in the result can have unbounded rank and arbitrarily many \(K_4\) subgraphs. This extends the two-terminal series-parallel case but does not prove positivity for all graphic or regular matroids.

## 1. Conditional lattice counts and compositions

For a two-terminal network \(N\), add a distinguished new edge \(e\) between its poles, letting \(M_N=M(N+e)\) be the resulting cycle matroid. For nonnegative integers \(a,b\), put \(t=a+b\) and define
\[
 K_N(a,b)=\#\{x\in t\mathcal P(M_N)\cap\mathbb Z^{E(N)+e}:x_e=b\}.
\]
A basis avoiding \(e\) is a spanning tree of \(N\), its connected state; a basis using \(e\) restricts to a spanning two-component forest of \(N\) separating its poles, its separate state. The \(a,b\) counts specify the multiplicities of these states in a multiset of \(t\) bases.

We use the integer-decomposition property of a matroid base polytope. To see it here, make \(x_f\) parallel copies of every element \(f\), for an integer point \(x\in t\mathcal P(M)\). Any set of copies \(C\) has size at most \(x(\operatorname{supp} C)\le t\,r_M(\operatorname{supp} C)\). By [Edmonds's matroid partition theorem](https://upload.wikimedia.org/wikipedia/commons/2/2d/Minimum_partition_of_a_matroid_into_independent_subsets_%28IA_jresv69Bn1-2p67%29.pdf), the copies partition into \(t\) independent sets, all bases by the total size \(t\,r(M)\); their indicators sum to \(x\). The \(t=0\) case needs no decomposition.

For a parallel combination \(N=N_1\parallel N_2\), a connected state comes from exactly one connected child and one separate child, and a separate state from two separate children. Indeed, restrictions cannot have a component disjoint from both terminals; two connected children create a cycle using their terminal paths. Conversely these compatible state pairs give exactly the required parent state, by connectedness of the terminal components and the edge count. For a series combination, connected requires both children connected, and separate requires one child separate and one connected. Two separate children instead leave a third component at the common junction. Again the stated pairs give the required parent states with no cycles.

In every \(t\)-decomposition, the number \(a_i\) of connected states of child \(i\) is forced by its edge loads: their sum is \(t(|V(N_i)|-2)+a_i\). Thus the projections from parent edge vectors to child edge vectors, each with a virtual extra-edge coordinate \(b_i=t-a_i\), and the corresponding split of multiplicities, do not depend on the decomposition. Conversely, for any allowed split, decompose both child vectors into \(t\) bases, and reorder their state slots to have disjoint connected slots for parallel, or disjoint separate slots for series. Every aligned pair gives the parent state above and the required distinguished-edge coordinate. This proves an exact bijection on lattice edge vectors, not on their generally nonunique basis decompositions. Consequently
\[
\begin{aligned}
 K_{N_1\parallel N_2}(a,b)&=\sum_{i=0}^a K_{N_1}(i,t-i)\,K_{N_2}(a-i,b+i),\\
 K_{N_1\cdot N_2}(a,b)&=\sum_{i=0}^b K_{N_1}(t-i,i)\,K_{N_2}(a+i,b-i).
\end{aligned}
\tag{1}
\]
These are exactly the P and S convolution operations of [Li–Shao, arXiv:2610.03122v1, Lemma 5.5](https://arxiv.org/html/2610.03122v1#S5.SS3).

## 2. The exact Wheatstone kernel

Write \(s\) for the load of edge \(12\) in \(t\mathcal P(M(K_4))\). Set \(b=s,\ a=t-s\). With \(p=ab\), the kernel is
\[
 K_{\mathrm W}(a,b)=1+\frac{11}4t+\frac{67}{24}t^2+\frac54t^3+\frac5{24}t^4+
                     p\left(\frac{13}{12}+\frac74t+\frac56t^2\right)+\frac1{12}p^2 .
 \tag{2}
\]
Here is a short exact verification. Project along edge \(12\); the slice is
\[
             s\,\mathcal P(M(K_4)/12)+(t-s)\,\mathcal P(M(K_4)\setminus12).
\]
Indeed on each basis indicator the edge coordinate is zero or one; separate any convex combination into these two parts, then scale. The projected lattice is standard on the five remaining edge coordinates. The two summand polytopes after lattice translation are each contained in the four-dimensional linear subspace of coordinate sum zero. The [Bernstein–McMullen multivariate Ehrhart theorem, as stated in Theorem 2.3 here](https://www.math.uni-frankfurt.de/~theobald/publications/mixedehrhart3.pdf#page=3), gives a polynomial in \(a,b\) of total degree at most four, including at the coordinate axes.

Fix the values \(x_{13}=u,\ x_{23}=v,\ x_{14}=w,\ x_{24}=z\), and set \(y=x_{34}=3t-s-u-v-w-z\). Apart from the total sum, the matroid inequalities are precisely the individual edge bounds \(0\le x_f\le t\) and the upper bound \(2t\) on each triangle. To verify sufficiency, any rank-one subset is a singleton edge, and every rank-two subset is contained in a triangle or is a two-edge matching; rank-three inequalities already follow from nonnegativity and the total sum. Thus the exact count at \((t,s)\) is given by this integer loop:
\[
 u,v,w,z\in\{0,\ldots,t\},\quad
 0\le y\le t,\quad s+u+v,\ s+w+z,\ u+w+y,\ v+z+y\le2t .
 \tag{3}
\]
For \(t=0,1,2,3,4\), and \(s\) increasing from 0 to \(t\), the rows are
\[
 (1),\quad (8,8),\quad (31,39,31),\quad (85,113,113,85),\quad
 (190,255,277,255,190).
\]
These are exactly the values of (2) at the same pairs. They determine every total-degree-four polynomial on the triangular grid \(a,b\ge0,\ a+b\le4\): finite differences give the independent coefficient basis \(\binom ai\binom bj\) for \(i+j\le4\). For a self-contained rational replay:

```python
from fractions import Fraction as Q
from itertools import product

rows = [(1,), (8,8), (31,39,31), (85,113,113,85), (190,255,277,255,190)]
for t,row in enumerate(rows):
    for s,target in enumerate(row):
        count=0
        for u,v,w,z in product(range(t+1), repeat=4):
            y=3*t-s-u-v-w-z
            count += (0 <= y <= t and max(s+u+v,s+w+z,u+w+y,v+z+y) <= 2*t)
        p=s*(t-s)
        closed=(1+Q(11,4)*t+Q(67,24)*t*t+Q(5,4)*t**3+Q(5,24)*t**4+
                p*(Q(13,12)+Q(7,4)*t+Q(5,6)*t*t)+Q(1,12)*p*p)
        assert count == target == closed
```

## 3. Positive cone certificate and closure

The Li–Shao cone \(\mathcal C_{a,b}\) is the nonnegative rational span of
\[
 \Theta(c,d,k)=(a+b)^k\binom{a+c}{c}\binom{b+d}{d}
 \qquad(c,d,k\in\mathbb Z_{\ge0}).
\]
Let \(\Theta^+(c,d,k)\) be \(\Theta(c,c,k)\) when \(c=d\), and the sum \(\Theta(c,d,k)+\Theta(d,c,k)\) when \(c\ne d\). The following is an exact seven-term certificate for the Wheatstone kernel:
\[
 \begin{split}
 K_{\mathrm W}={}&\tfrac1{12}\Theta^+(0,0,1)+\tfrac7{24}\Theta^+(0,0,2)
             +\tfrac5{24}\Theta^+(0,1,3)+\tfrac12\Theta^+(1,1,2)\\
       &+\tfrac13\Theta^+(1,2,0)+\tfrac23\Theta^+(1,2,1)+\tfrac13\Theta^+(2,2,0).
 \end{split}
\tag{4}
\]
Expand using \(t=a+b,\ p=ab\) to check (2). All coefficients are nonnegative. Li–Shao Lemma 5.5 proves closure of \(\mathcal C_{a,b}\) under the two operations in (1). A simple-edge network has \(K_N=1\). Induction on the network construction gives \(K_N\in\mathcal C_{a,b}\) for the entire class.

Without the new edge, \(i(M(N),t)=K_N(t,0)\), since the slice of the completed matroid at root load zero is exactly the deletion base polytope. Every generator of the cone specializes to a polynomial in \(t\) with nonnegative coefficients at \((t,0)\). With the closing edge, the Ehrhart polynomial is \(\sum_{i=0}^t K_N(i,t-i)\), which is the specialization at \((t,0)\) of the P convolution of \(K_N\) and \(1\), and is nonnegative by the same closure. This proves the theorem.

## 4. Exact prior and scope

Li and Shao prove Ehrhart positivity for all series-parallel matroids and all series-parallel extensions of multi-path matroids, using precisely the cone and convolution closure cited above. This proof imports that machinery; its new ingredient is the kernel (4) for a network whose completion is \(M(K_4)\), and a state-bijective extension to networks built from that additional block.

For a direct separation from the prior core family, \(M(K_4)\) is not transversal, so it is not multi-path. In a rank-three transversal presentation one may take three presentation subsets. Every circuit triangle has all two-element subsets independent, so its obstruction to a transversal requires one presentation member disjoint from that entire triangle. The same member cannot miss two distinct triangles, because their union has five edges; that member would then be empty (rank too low) or a singleton (a coloop), neither possible. There are four circuit triangles, requiring four such members. Here use the standard rank-size presentation theorem for transversal matroids, e.g. [Bonin, *An Introduction to Transversal Matroids*](https://bpb-us-e1.wpmucdn.com/blogs.gwu.edu/dist/3/152/files/2016/04/TransversalNotes-2ltphpb.pdf). In addition, \(M(K_4)\) is simple and cosimple, so it cannot be a *nontrivial* series/parallel extension of any matroid (the last extension makes a pair). Thus even this completed core lies outside the class of Li–Shao. A broad nontrivial family in the new scope consists of \(r\) distinct Wheatstone blocks in parallel with a closing edge: the result contains \(r\) copies of \(K_4\) sharing that edge, has rank \(2r+1\), and need not be series-parallel. The [Haws–Köppe matroid data](https://www.math.ucdavis.edu/~mkoeppe/art/Matroids/) already record the single unweighted K4 Ehrhart polynomial. The new input is the conditional cone certificate and its closure under arbitrary stated network compositions. No assertion is made for arbitrary three-sums, arbitrary simultaneous modifications at all ports of a Wheatstone block, or general graphic matroids. Targeted searches for this fixed-edge conditional count and its use in this network class found no exact prior; that screen does not certify priority.
