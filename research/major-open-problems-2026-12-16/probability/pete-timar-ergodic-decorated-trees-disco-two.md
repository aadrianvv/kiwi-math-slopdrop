# Triangle-fiber disconnection with unimodular mean degree arbitrarily close to two

**Theorem.** There are deterministic, locally finite trees with ergodic unimodular root laws and mean degree arbitrarily close to \(2\) from above such that the free uniform spanning forest (FUSF) of their unweighted Cartesian product with \(C_3=K_3\) is disconnected with positive probability. In particular \(\widetilde{\operatorname{disco}}(C_3)=2\), even if the infimum is taken only over ergodic unimodular rooted trees.

This answers the first clause of [Pete–Timár, Problem 6.13 and the definition preceding Problems 6.11–6.13, author PDF page 24](https://arxiv.org/pdf/2006.06387#page=24), from their 2020 preprint and 2022 Annals of Probability paper. The question asks for a finite \(H\) with \(\widetilde{\operatorname{disco}}(H)=2\), where the infimum is over the mean degree of infinite unimodular random rooted trees for which the FUSF of the product with \(H\) is disconnected with positive probability. If arbitrary nonergodic mixtures are allowed, mixing a previously known disconnection example with a doubly infinite line already forces infimum \(2\) for that \(H\). The content here is an ergodic construction with a fixed three-vertex \(H\). We do not claim the second, universal clause of Problem 6.13.

## 1. The decorated base tree and its root law

Fix \(k=33\), and for each integer \(L\ge1\) attach a pendant path of length \(L\) to every vertex of \(T_k\). Write \(v_j\) for the vertex at level \(j\) in the decoration at \(v\), where \(v_0=v\) and \(0\le j\le L\). Root the resulting deterministic tree at \(o_J\), with \(J\) uniform on \(\{0,\dots,L\}\) and \(o\) any given core vertex. For a nonnegative function \(f\) of the tree and two distinguished vertices, invariant under isomorphisms, apply the mass-transport principle on \(T_k\) to the function
\[
                        (u,v)\longmapsto
     \sum_{i,j=0}^{L} f(T_k^{(L)},u_i,v_j).
\]
The decorations are canonical under every automorphism of \(T_k\), so this is a valid base mass transport; dividing by \(L+1\) yields precisely the rooted mass-transport principle on the decorated tree. The law is ergodic because its unrooted tree is deterministic and any rerooting-invariant event is constant across the possible roots. Its mean degree is
\[
  \frac{(k+1)+2(L-1)+1}{L+1}=2+\frac{k-2}{L+1}.
\tag{1}
\]

## 2. Finite hairs as terminal colors, not additional surviving tasks

Use the exact three-terminal grove rule of [the triangle-fiber proof, §§1–2](pete-timar-triangle-fusf-exact-connectivity-threshold.md). It represents the normalized weights of each child branch's boundary partitions by a colored triangle with edge weight \(c\): the singleton weight is \(1\), the three pair weights are \(c\), and the connected weight is \(3c^2\). The rule depends only on the sum of incoming edge weights of the colored triangles, and was proved in finite volume by explicit gluing of all five partitions. In the decorated tree exhaust the core by finite balls and include the full pendant path at each retained core vertex. The attached hair is exactly one more child branch with \(L\) bags and one child at each nonterminal bag. Its message \(h_L\) is given by
\[
     h_0=0,\qquad h_j=\frac{1+h_{j-1}}{1+3(1+h_{j-1})},
\]
so \(0<h_L<1/3\), uniformly in \(L\).

At each core bag the two types of permanently finite connections are the actual unit triangle edges and the extra hair color of weight \(h_L\). The latter always resolves within that finite hair, even if its entire abstract two-edge tree has the same color. Replacing a hair representative by its full actual grove is the same simultaneous boundary-partition replacement as for any other branch, and preserves the partial tree exactly. Thus with \(b=k-1\) the core message recursion is precisely the one for the regular product with within-fiber weight \(w_{\mathrm{eff}}=1+h_L\): at an interior core bag the total weight is \(1+h_L+bc\), and at the top it is \(1+h_L+kc\). On any selected edge the weight \(1+h_L\) denotes the two finite colors aggregated. The offspring calculation only counts core colors. If both selected edges use the same core color it gives one triple task; otherwise each used core color gives an independent pair task; any hair task is resolved at once, with no core children. Consequently the limiting pair-task process on the core has exactly the extinction/survival test in the triangle proof with \(w_{\mathrm{eff}}\) in place of \(w\). Every real path has finite core depth, since the hair lengths are finite. The same expanded-tree criterion therefore makes a surviving core task equivalent to failure of finite connection, irrespective of how a finite hair was realized.

## 3. A fixed \(k\) works for every hair length

For the effective weight \(1+h_L<4/3\), let \(a\in(0,1/b)\) satisfy \(3w_{\mathrm{eff}}a=(1-a)(1-ba)\). Then
\[
 ba=\frac{1-(1+3w_{\mathrm{eff}})a}{1-a}
   >1-\frac5b .
\]
For \(b=32\), it follows that
\[
 4ba(1-a)^2>4\,\frac{27}{32}\left(\frac{31}{32}\right)^2
            =\frac{103788}{32768}>3
            \ \ge\ 3(1-ba^2)^2.
\]
Thus every \(L\) lies strictly on the disconnected side of the exact test, giving a positive probability that two vertices in a fixed core bag fail to connect in the FUSF. Formula (1) now tends to \(2\) with a fixed core degree and a fixed triangle cross-section. The opposite lower bound is [Aldous–Lyons, Theorem 6.1 (Minimal Expected Degree)](https://rdlyons.pages.iu.edu/pdf/urn.pdf#page=32), since an infinite unimodular connected network has expected degree at least two. This proves the claimed infimum.
