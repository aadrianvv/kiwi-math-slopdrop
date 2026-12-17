# Kalai bounds from subdivided edges and entropy of threshold ties

**Theorem.** Split a connected simple graph \(G\) into an anchor set \(T\) and an independent set \(U\). Among \(U\) there is one designated vertex for each edge of a simple graph \(H\) on \(T\), whose neighborhood in \(G\) consists of the two ends of that edge. The subgraph on \(T\) itself is unrestricted; all other members of \(U\) may have arbitrary nonempty neighborhoods in \(T\). If the minimum degree of \(H\) is at least **five**, then
\[
 s(L_G)>3^{|V(G)|}
\]
where \(s\) counts nonempty faces including the whole Lipschitz potential polytope, equivalently of the symmetric edge polytope. In particular this gives strict Kalai for every once-subdivided simple graph of minimum root degree at least five, with no bound on maximum degree, girth or order. The proof also gives strict Kalai for 2-connected 4-regular roots.

## 1. Encoding faces

Give the anchors real potentials in \((0,1)\). A vertex of \(U\) has three modes: free (put its potential at \(1/2\)), upper (one above the minimum neighbor height), or lower (one below the maximum). These are feasible and read off from the signed tight edges: respectively none, or precisely contacts with the minimizing or maximizing neighbors. For a designated vertex in a nonfree mode its signed contacts determine which of the two anchor heights is smaller, including the possibility of equality. Arbitrary anchor edges are always slack.

Fix an ordering of \(T\), inserting one anchor at a time. When inserting \(x\), let \(m\) be its number of earlier neighbors in \(H\); choose modes on the \(m\) newly completed designated vertices. For a given mode vector, let \(D\) be the number of distinct heights among earlier neighbors with nonfree mode. For \(x\) there are \(2D+1\) distinguishable choices: the \(D\) heights themselves and one representative from each open gap they leave in \((0,1)\). Choose gap representatives by a fixed rule avoiding all earlier anchor heights, even the untested ones. Different choices are distinguished by a comparison with a tested neighbor or a tie. Hence the final signed contacts determine the full sequence of choices, by reconstructing them successively from earlier heights. Choose the modes on the remaining vertices of \(U\) arbitrarily after all insertions. The signed tight set determines the unique relative-interior face of \(L_G\) at the constructed potential, so different sequences give different faces.

If the \(m\) earlier neighbors have multiplicities \(s_1,\ldots,s_j\) at their distinct heights, then the total number of extensions at this step, over all mode vectors and choices of height, equals \(3^m W\), where
\[
 W=1+2\sum_{i=1}^{j}(1-3^{-s_i}).
\]
Indeed a group of size \(s_i\) is untested on exactly the fraction \(3^{-s_i}\) of the mode vectors. At \(m=0\) the formula is \(W=1\).

## 2. A random process to count deterministic faces

At each step choose uniformly among **all** the \(3^mW\) extensions, not uniformly among mode vectors. For any specified earlier height, conditionally on the entire history so far, the probability of assigning this height to \(x\) is at most \(1/3\). For each mode vector testing the height there is just one such choice out of at least three, and other mode vectors do not realize it. This also applies when conditioning on the fixed order.

Choose the remaining modes independently uniformly. The entropy of the final code is at most \(\log s(L_G)\) since it injects into faces. By the chain rule, it is
\[
 |U|\log3+\sum_{x\in T}\mathbb E[\log W_x].
\]
This entropy is for a **fixed** order. Later averaging the resulting inequality over orders does not count the same face several times.

Consider any specified \(m\) earlier anchors, revealed in their actual order. Given the history, when \(j\) distinct heights have appeared among those sampled the next member avoids all these heights with probability at least \(1-j/3\) for \(j\le3\). Therefore the number of distinct heights stochastically dominates the number of occupied boxes after \(m\) independent uniform draws from three boxes. For example, couple the distinct counts by a uniform random number at each sampled insertion: if counts are equal, the probability of incrementing the actual count is at least that of incrementing the box count, and if ahead by at least one it cannot fall behind in one step. Intermediate insertions are allowed, since the probability bound holds for every history.

For \(m\ge1\) and at least \(j\) occupied heights, the least possible \(W\) occurs with \(j-1\) singleton groups and one group of size \(m-j+1\). Splitting a group increases the sum of \(1-3^{-s}\), and discrete concavity favors concentrating the mass for minimization. Thus
\[
 W\ge w_{m,j}=3+\frac{4(j-1)}3-\frac{2}{3^{m-j+1}}.
\]
Write \(D_m=3^{m-1}\), \(a_{m,1}=1,\ a_{m,2}=2^m-2,\ a_{m,3}=D_m+1-2^m\). The three-box occupancy probabilities are \(a_{m,j}/D_m\) for \(j=1,2,3\). Consequently
\[
 \exp(\mathbb E\log W_x)\ \ge\
 \left(\prod_{\substack{1\le j\le\min(3,m)}} w_{m,j}^{a_{m,j}}\right)^{1/D_m}.
\]
The following convenient rational lower bounds \(r_m\) result:
\[
\begin{array}{c|rrrrrr}
 m&0&1&2&3&4&\ge5\\\hline
 r_m&1&7/3&10/3&41/10&14/3&5 .
\end{array}
\]
For \(m>5\), keep any five earlier neighbors in the formula for \(W\): deleting inputs cannot increase the formula, and the same sequential bound applies to the five. The finite arithmetic at \(1\le m\le5\) can be checked with integers alone:
```python
from fractions import Fraction as Q
for m,r in enumerate([1,Q(7,3),Q(10,3),Q(41,10),Q(14,3),5]):
    if not m: continue
    D=3**(m-1)
    z=[1, 2**m-2, D+1-2**m]
    prod=1
    for i,a in enumerate(z):
        if a: prod *= (3+Q(4*i,3)-Q(2,3**(m-i)))**a
    assert prod >= r**D
```

## 3. Ordering

For any fixed order the preceding proof gives \(s(L_G)\ge3^{|U|}\prod_x r_{m(x)}\). In a uniform random order the number of earlier neighbors of an anchor of degree \(q\) in \(H\) is uniform on \(0,\ldots,q\). Since the \(r_m\) are nondecreasing, when \(q\ge5\),
\[
 \mathbb E_{\rm order}\log r_{m(x)}
 \ge\frac16\log\left(\frac73\cdot\frac{10}3\cdot\frac{41}{10}\cdot\frac{14}3\cdot5\right)
 =\tfrac16\log(20090/27)>\log3 .
\]
This proves the main assertion.

If \(H\) is 2-connected and 4-regular, choose an ordering such that every vertex except the first and last has both an earlier and a later neighbor. Such an order follows directly from an ear construction: order a cycle from one vertex to its neighbor by going the long way around, and, while vertices remain, take a path with distinct old endpoints and nonempty new interior, inserting its internal vertices in path order between the endpoints. Such a path exists since each remaining component meets at least two distinct old neighbors by 2-connectivity. Among the interior positions the counts of \(m=1\) and \(m=3\) agree, since the total of \(m\) is twice the order of \(H\) and the two ends give \(0,4\). Now \(r_1r_3>9,\ r_2>3,\ r_4>3\), so the product exceeds \(3^{|T|-1}\), giving strict Kalai in this case as well.

The restriction is on a collection of length-two paths with internal degree-two vertices, not a claim for arbitrary subdivisions or for general high-minimum-degree graphs.