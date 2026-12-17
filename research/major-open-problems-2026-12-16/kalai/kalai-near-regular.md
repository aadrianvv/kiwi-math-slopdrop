# Marker stars and shifting dense cores: a near-regular extension

For a connected simple graph on \(n\) vertices with minimum degree \(d\ge10^9\) and maximum degree \(D\le(1+10^{-6})d\), both the symmetric edge polytope and its polar satisfy Kalai's \(3^{n-1}\) inequality strictly. For \(n>2(D+1)\) the proof gives more than \(3^n\) nonempty faces. This is a companion to the [regular-degree proof](kalai-regular-all.md); it uses the same witness construction and the same normalization.

Write \(p=(2/3)^d,\ L=\lceil100\log D\rceil,\ m=\lfloor d/10^4\rfloor\). Then \(L\le10^{-5}d\) and \(m-3\ge L\). Small orders \(n\le2(D+1)\) again follow from the ternary union bound. Henceforth \(n>2(D+1)\).

## 1. Centers and cores

Use the preorder
\[
 u\preceq v\quad\Longleftrightarrow\quad N(u)\subseteq N[v].
\]
It is transitive: in a chain \(u\preceq v\preceq w\) of distinct vertices the only potentially problematic neighbor of \(u\) is \(v\) itself, but if \(uv\) is an edge, \(v\preceq w\) forces \(uw\), and then \(u\preceq v\) forces \(vw\). Its equivalence classes are the true/false twin classes; between two classes adjacency is complete or empty. Every vertex dominates a minimal class, and is within distance two of it since all degrees are positive.

Call a minimal class small if its size is at most \(0.94d\). Every vertex \(x\) has one of the following options:

* a star center \(v\) in a small minimal class within \(B(x,6)\); or
* a core \(W\) lying in a ball \(B(v,2)\) with \(v\in B(x,2)\), having minimum internal degree at least \(d\), with at most \(0.13d\) vertices incident with edges to the exterior. Call these latter vertices portals.

Indeed, in the absence of the first option take a minimal class \(A\) dominated by \(x\), and fix \(v\in A\). Every minimal class encountered by taking a neighbor \(b\) of \(A\) outside \(A\) and then a minimal class dominated by \(b\) is large, since it is within distance \(2+1+2\) of \(x\). If such a class \(C\ne A\) is dominated by \(b\), then \(C\) is adjacent to \(A\): for \(c\in C\), all but possibly \(b\) of its at least \(d\) neighbors must be neighbors of \(b\), which already has all of \(A\) as neighbors. The overlap is nonempty since \(d-1+|A|>D\).

If \(A\) is a clique, no other large class can be adjacent to it since \(2(0.94)d-1>D\). Thus every such \(b\) dominates \(A\). The set \(W=N[v]\) is a clique: each \(b\notin A\) in this set is adjacent to every other vertex in it. The portals lie outside \(A\), so there are at most \(D+1-|A|<0.13d\).

If \(A\) is independent, its outside neighbor \(b\) cannot dominate \(A\), since that would require adjacency to \(A\) and \(N(v)\setminus\{b\}\). Thus there is a large minimal class \(C\ne A\) adjacent to \(A\); it is unique since two such classes would exceed the degree bound. It is independent, by the same degree bound. All vertices in \(B=N(v)\) dominate \(C\); in particular they are adjacent to all of \(B'=N(c)\) except possibly themselves, for a fixed \(c\in C\). But \(B,B'\) are disjoint, since a common vertex would see all of \(A\cup C\). Thus \(W=B\cup B'\subset B(v,2)\) contains all edges of a complete bipartite graph with parts of size at least \(d\). Its portals lie outside \(A\cup C\), whence at most \(2D-1.88d<0.13d\) of them. Extra edges within the parts are harmless. In both cases \(|W|\le2(D+1)<n\), so at least one exterior edge exists.

Take a maximal distance-eleven packing \(S\) of available centers of either kind (choose just one option per center). Then \(|S|\ge n/(1+D^{16})\): every vertex is within six steps of an available center. The independent blocks are \(B(v,4)\), \(v\in S\), and remaining singletons.

## 2. Star words

At a star center use the regular proof, §§2–3, with \(d,D,L,m\) as above. For clarity the modified estimates are given here. Define the same exceptional set
\(B=\{u\in B(v,2)\setminus\{v\}:|N(u)\setminus N[v]|<L\}\). Then
\[
 b=|B|\le D^2/(d-L)\le(1+0.00002)d .
\]
When \(b>d-m\), all but at most \(0.94d\) members of \(B\) have a private neighbor outside \(N[v]\), by minimality of the center class. After excluding the two preset markers the random split in the regular proof gives \(|U|\ge(b-0.94d-2)/4>d/70\). Put \(e=\lceil d/420\rceil\). With probability at least \(1/6\) at least \(e\) members of \(U\) are enabled, since \(d/420<|U|/6\). The first \(e\) then give a binomial count of ordinary positives with mean at least \(d/1260\), exceeding \(d/3000\) except with probability at most \(5040/d\). This is sufficient since \(b-d+m\le0.00012d<d/3000\). As in the regular proof the remaining local tests cost at most \(2(1+D^3)(2/3)^L\), and \(b-e\le d-m\). Thus the extra marked words have cardinality at least \(\rho\,3^{|B(v,4)|}\) with \(\rho=(2/3)^{d-m}/324\), and the factor-twelve bound on exterior event probabilities is unchanged.

## 3. Core words

At a core block allow all ordinary ternary words and also a special mode in which all portals are assigned ordinary zero, all other vertices of the block being uniformly and independently ternary. Distinguish modes as part of the word. The special-to-ordinary count ratio for \(h\) portals is \(3^{-h}\ge3^{-0.13d}>\rho\).

In every word require all ordinary nonzeros to have an ordinary opposite neighbor, and, for vertices of a selected core (in either mode), require such a neighbor **inside the core**. At a selected star impose the ordinary-mode test at its preset marker as in the regular proof. These events are local. At a core vertex the internal test fails with probability at most \(p\) conditional on ordinary mode; in special mode the failure probability is at most \((2/3)^{d-h}\). Since the latter mode has probability at most \(3^{-h}\), the unconditional bound is \(2p\). The same calculation works for any exterior vertex reading the core block, using its full neighborhood. No test can see two nonsingleton blocks. The regular proof bounds failures reading the star blocks by \(12p\), so the total success probability is at least \(\exp(-48np)\), since the dependency degree is at most \(D^{10}\).

Encode the ordinary symbols and the marked-star symbols by the potentials of §4 of the regular proof. At every special core, simultaneously shift all its potentials upward to the first tight exterior edge. Initially its portal potentials are zero and their exterior neighbors are ordinary vertices of height \(0,\pm1/2\), so the first such contact exists at shift \(1/2,1\) or \(3/2\); no other constraint is violated. No two shifted cores touch, and no contact involves a star block. Internal signs are unchanged. A core is special exactly when a portal has a tight exterior edge but no tight interior edge. This holds for at least one portal after a shift, and cannot happen in ordinary mode: a nonzero has an internal opposite, and an ordinary zero cannot be externally tight. Hence the signed tight set recovers the special modes. Drop the new exterior contacts at special cores before decoding the ordinary signs. No required ordinary opposite contact is dropped, since each deleted edge had a zero portal before the shift. The star decoder applies unchanged. Thus we again have an injection into faces.

## 4. Count

Taking the product of the uniform block spaces and using the lower bound on success gives
\[
 \log(s(L_G)/3^n)
 \ge \frac{n\rho}{2(1+D^{16})}-48np
 \ge np\left[\frac{(3/2)^m}{1296D^{16}}-48\right]>0.
\]
The last comparison follows, for instance, from \(0.4(d/10^4-1)>16\log(2d)+12\). This completes the extension.