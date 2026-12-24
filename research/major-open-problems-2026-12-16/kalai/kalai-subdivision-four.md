# Arbitrary minimum-degree-four roots, including cut vertices

Keep the [entropy note's](kalai-subdivision-entropy.md) hypotheses on \(G,T,U,H\), but assume only that the minimum degree of the **connected** simple graph \(H\) on \(T\) is at least **four**. Then
\[
 s(L_G)>3^{|V(G)|-1}.
\]
In particular this proves strict Kalai for every once-subdivided simple graph of minimum degree at least four, including arbitrary anchor edges and independent attachments as in the main entropy note.

## 1. Ordering costs

Retain the fixed-order argument and three-box occupancy bound of §§1–2 of the entropy note. For \(m=1,2,3,4,\ge5\), respectively, replace its convenient rational table by
\[
 r_m=7/3,\quad334/100,\quad413/100,\quad468/100,\quad503/100 .
\]
The following integer lower bounds for \(2000\log(r_m/3)\) hold:
\[
 c_1=-504,\quad c_2=214,\quad c_3=638,\quad c_4=888,\quad c_{m\ge5}=1032.
\]
Here is a rational verification both of the entropy lower bounds and of the logarithm estimates. For \(|z|\le1\) the exponential series after degree nine has absolute error at most \(3/10!\).
```python
from fractions import Fraction as Q
from math import factorial
R=[1,Q(7,3),Q(334,100),Q(413,100),Q(468,100),Q(503,100)]
C=[0,-504,214,638,888,1032]
for m in range(1,6):
    D=3**(m-1)
    prod=1
    for i,a in enumerate((1,2**m-2,D+1-2**m)):
        if a: prod *= (3+Q(4*i,3)-Q(2,3**(m-i)))**a
    assert prod >= R[m]**D
    z=Q(C[m],2000)
    assert sum(z**i/factorial(i) for i in range(10))+Q(3,factorial(10)) < R[m]/3
```

It suffices to find an order with one first vertex, all others having at least one earlier neighbor, and strictly positive total \(c_m\) over the nonfirst vertices. For a disconnected \(H\) this alone would lose one factor three per component. The entropy note's result for minimum degree at least five needs no such assumption.

## 2. Rooted blocks

Root the block-cut incidence tree of \(H\) at any vertex (include all vertices as nodes incident to their blocks, with bridges counted as blocks). For a block \(B\), its parent vertex is \(a\); every other vertex of \(B\) is new and may itself have child blocks. Insert a block's new vertices together, after its parent, then process its descendants. The number \(m\) of earlier neighbors of each new vertex is therefore exactly its number of earlier neighbors in that block, including \(a\) when adjacent.

We prove by induction up the tree that a block and all its descendants can contribute at least
\[
 w_1=316,\qquad w_2=632,\qquad w_t=820\ (t\ge3)
\]
to the total cost, excluding the already processed parent, where \(t=\deg_B(a)\). These numbers are \(\min(316t,820)\), so the children of a new vertex of degree \(q\) in the current block contribute at least \(w_{4-q}\) if \(q<4\), and at least zero otherwise. For a bridge this already proves the claim: \(c_1+820=316\).

For a 2-connected block, use an order starting at \(a\), ending at one of its neighbors, with every interior vertex having both an earlier and a later neighbor in the block. Such an order is obtained from a cycle through the specified edge and insertion of ears, as in the entropy note. Compare with the order reversing all vertices **except** \(a\), which stays first. For a neighbor of \(a\), the two earlier counts are \(m,q+1-m\); for a nonneighbor they are \(m,q-m\), both positive. Take the average of the two costs at each vertex, including its guaranteed child contribution. One of the orders achieves at least the sum of these averages. The lower bounds are
\[
\begin{array}{c|rrrr}
 q&2&3&4&\ge5\\\hline
 \text{neighbor of }a&487&383&192&264\\
 \text{nonneighbor of }a&128&171&67&192
\end{array}
\]
by direct substitution (for \(q\ge5\) use monotonicity of the cost table). For a neighbor with \(q\ge4\) and at least two earlier neighbors and one later neighbor in the first order, the average improves to at least \(426\). For a nonneighbor with \(q=4,m=2\), the average is \(214\).

## 3. Short blocks

Let \(l\) count the nonneighbors of \(a\) among new vertices of this block. The basic bound is \(192t+67l\).

* For \(t\ge5\), or \(t=4,l\ge1\), this exceeds 820. If \(t=4,l=0\), either one vertex has degree at most three, or the block is \(K_5\), where a middle neighbor has the improved bound.
* For \(t=2,l\ge4\), the basic bound exceeds 632. For \(l\le1\) both neighbors have degree at most three, and for \(l=2\) both nonneighbors have degree at most three, so the respective bounds are \(2\cdot383\) and \(2\cdot192+2\cdot128\), each sufficient. For \(l=3\) the basic 585 suffices as soon as any of the five new vertices has degree other than four, since that adds at least 61. Otherwise the block has 11 edges. The two neighbors have earlier counts 1 and 4 (first after \(a\), and last); the three nonneighbors have counts in \(\{1,2,3\}\) summing to 6. At least one of these counts is 2, yielding the desired improvement.
* For \(t=3,l\ge4\), the basic bound exceeds 820; \(l=0\) gives only neighbors of degree at most three. For \(1\le l\le3\), one neighbor of degree at most three already suffices since \(383+2\cdot192+67>820\). Assume all three neighbors have degree at least four. There is a simple path in \(B-a\) with two neighbors of \(a\) as endpoints and the third internal. Indeed if two neighbors are adjacent, take a shortest path from the third to their pair in the connected graph \(B-a\) and append their edge. If no pair is adjacent, all three must see all of the three nonneighbors (necessarily \(l=3\)); use two of those nonneighbors to link them in succession. Together with \(a\) the path gives a cycle. Start the ear construction with \(a\) followed by the path in order. The middle neighbor has both a path predecessor and \(a\) earlier and one path successor later. Its improved 426 gives \(426+2\cdot192+67>820\).

This proves the induction. Every block incident to the root supplies positive cost in its subtree. Only the root has zero earlier neighbors, so the fixed-order entropy inequality gives the strict claim.