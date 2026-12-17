# Line graphs of arbitrary bipartite roots: uniformly bounded spheres

Research draft, independently proof-checked. 17 December 2026. This allows arbitrary mixed degrees and squares in the root graph, assuming bipartiteness. It is a distinct extension of the arbitrary-degree girth-five (not necessarily bipartite) theorem and of the regular triangle-free (not necessarily bipartite) theorem. No priority claim. The main device is an exact geodesic tube plus finite strict-decrease accounting, not an assumption that the root graph inherits curvature.

**Theorem.** Let \(H\) be a connected bipartite simple graph of maximum degree \(D<\infty\), finite or infinite, and let \(G=L(H)\). If the half-lazy simple random walk on \(G\) has nonnegative Ollivier curvature, then all spheres in \(H\) have size bounded in terms of \(D\) alone, uniformly in the root and radius. In particular \(H\) and \(G\) have uniform linear upper volume growth and counting-measure doubling with constants depending only on \(D\). The trivial one-vertex/one-edge cases can be omitted and below \(D\ge2\).

## 1. A two-step overlap bound on internally extendible paths

On a 2-path \(x-y-z\) of distinct vertices put \(a=d_H(x)\), \(b=d_H(y)\), \(c=d_H(z)\), and
\(\mu=|N_H(x)\cap N_H(z)|\), counting the middle vertex \(y\). We invoke the exact line-star dual from `doubling-line-graphs-triangle-free-regular.md`, §1; its local estimate was proved without assuming regularity. The hypotheses apply here since bipartite graphs are triangle-free. In a bipartite graph the neighbor \(u\) of \(x\) lies in the opposite bipartition class from \(z\), hence has odd distance from \(z\). Thus every noncommon neighbor of \(x\) has distance at least three from \(z\), and the bad count in that dual is exactly \(R=a-\mu\). With \(A=a+b-2\) and \(B=b+c-2\), the estimate reads
\[
 a-\mu\le b-1-\frac A B(c-1-\mu),
 \qquad \mu(A+B)\ge(a-b+1)B+(c-1)A. \tag{1}
\]
An internally extendible 2-path is a three-vertex segment of a geodesic with at least one additional vertex of that geodesic at each end. In this case \(\mu\le\min(a,c)-1\): the additional neighbor of either endpoint on the axis is not adjacent to the other endpoint, since their subpath along the axis has length three and is geodesic. Swap \(x,z\) if necessary so \(a\ge c\). Then \(\mu\le c-1\) in (1), after cancellation of \((c-1)A\), gives \(a-c\le b-2\). Expanding (1) gives
\[
 2\mu\ \ge\ a+c-b+
 \frac{(a-c)(b-2-(a-c))}{a+c+2b-4}\ \ge\ a+c-b.
 \tag{2}
\]
The extendibility and bipartiteness hypotheses are important at precisely these steps.

## 2. A finite budget of strict windows

Fix a rooted geodesic \(P=(v_0,\ldots,v_r)\) from \(o\) to distance \(r\), put \(d_i=d_H(v_i)\) for degrees, and let \(s_j=d_{j+1}-d_j\) for \(0\le j<r\). For \(3\le i\le r-3\), write \(\mu_-=|N(v_{i-2})\cap N(v_i)|\), \(\mu_+=|N(v_i)\cap N(v_{i+2})|\). Their underlying subsets of \(N(v_i)\) are disjoint because \(v_{i-2},v_{i+2}\) are at distance four. Each corresponding 2-path is internally extendible. Applying (2) to both yields
\[
 d_i\ \ge\ \mu_-+\mu_+\ \ge\
 d_i+\frac{d_{i-2}+d_{i+2}-d_{i-1}-d_{i+1}}2,
 \qquad s_{i+1}\le s_{i-2}. \tag{3}
\]
Call an index \(j\) strict if \(4\le j\le r-2\) and \(s_j<s_{j-3}\). Since the increments lie between \(1-D\) and \(D-1\), each of the three residue classes mod 3 permits at most \(2D-2\) strict decreases. Set \(S=6D-6\) as a uniform strict-index budget. At an equality in (3) the two overlap subsets partition all of \(N(v_i)\), since their summed lower bound is exactly \(d_i\).

## 3. A saturated tube cannot leak at a good layer

For \(1\le i\le r-1\) put \(C_i=N(v_{i-1})\cap N(v_{i+1})\), and let \(C_0=\{o\}\), \(C_r=\{v_r\}\). Each \(C_i\) contains \(v_i\), has size at most \(D\), and is entirely at root distance \(i\) (take the upper and lower bounds from its two defining neighbors). Say \(i\) is good if \(5\le i\le r-5\) and there are equalities in (3) at the three centers \(i-2,i,i+2\), or equivalently none of the strict indices \(i-1,i+1,i+3\) occurs. The number of not-good positions \(i\in\{0,\ldots,r-1\}\) is at most \(3S+10\).

We claim
\[
 N_H(C_i)\subseteq C_{i-1}\cup C_{i+1}\qquad(i\text{ good}).\tag{4}
\]
Indeed fix \(u\in C_i\). Replacing \(v_i\) by \(u\) makes another geodesic from \(o\) to \(v_r\) because the adjoining incidences and layer indices are unchanged. Thus (2) applies to the two paths \(v_{i-2}-v_{i-1}-u\) and \(u-v_{i+1}-v_{i+2}\) within this revised geodesic. By the equality partitions for \(v_{i\pm2}\) in the original geodesic,
\[
 N(v_{i-2})=C_{i-3}\sqcup C_{i-1},\qquad
 N(v_{i+2})=C_{i+1}\sqcup C_{i+3}.
\]
The layer distance from \(u\) excludes adjacency to \(C_{i-3}\) and \(C_{i+3}\). Consequently the two lower bounds (2), when added, give
\[
 2|N(u)\cap(C_{i-1}\cup C_{i+1})|
 \ \ge\ 2d_H(u)+d_{i-2}+d_{i+2}-d_{i-1}-d_{i+1}
 \ =\ 2d_H(u).
\]
The last equality uses saturation at center \(i\) on \(P\). This proves (4) for arbitrary degrees of the replacement \(u\).

## 4. Uniform width by lex-max geodesics and charged exits

Here are the details preventing a polynomial-in-radius count of arbitrary exit sites. Fix \(o,r\). If \(r\le8\), the degree bound suffices. For larger \(r\), initially use every geodesic prefix of length eight from \(o\) that extends to depth \(r\); at most \(D^8\) prefixes. A state consists of a fixed prefix of length \(p\ge8\) and some distinct already charged strict indices \(j\le p-5\), exhibited by every extension of that prefix. Initially the charge set is empty. Our goal in a state is to cover the set of depth-\(r\) endpoints of all its extending geodesics. A charge is certified by vertices up to \(j+1\), hence by the prefix.

In this state choose an extending geodesic \(P\) with lexicographically maximal increment word \((s_0,\ldots,s_{r-1})\); it exists because all balls of finite radius are finite. Ties do not matter. Compute its tube \(C_i\). The terminal vertex \(v_r\) needs no further work. For any other endpoint take a witnessing geodesic \(Q\) extending the fixed prefix. Its first exit from the tube is an edge from \(u_i\in C_i\) to \(u_{i+1}\notin C_{i+1}\). Such an exit exists since \(C_r=\{v_r\}\), and \(i\ge p\) by the common initial prefix. By (4), this \(i\) is one of at most \(3S+10\) not-good positions of \(P\). If \(i+8>r\), the terminal endpoint lies within at most seven geodesic steps of one of the at most \(D\) vertices in \(C_i\), accounting for at most \(D^8\) endpoints at this position.

Otherwise replace the part of \(Q\) up to index \(i-1\) by \((v_0,\ldots,v_{i-1})\) and retain \(Q\) starting at \(u_i\). This replacement is geodesic since \(u_i\in C_i\) is adjacent to \(v_{i-1}\), and it preserves the prescribed prefix (including index \(p\) when \(i=p\), for then \(u_i=v_i\)). Call the resulting geodesic \(Q'\). We claim \(Q'\) has a strict index among \(i-1,\ldots,i+3\). If not, its increments in that whole range are determined by equality with the ones three positions earlier. Its increments through \(i-2\) agree with \(P\). For each successive \(j\in[i-1,i+3]\), assuming equality of the words so far, (3) bounds the increment of \(P\) by \(s^P_{j-3}=s^{Q'}_{j-3}=s^{Q'}_j\). Lexicographic maximality precludes a strict inequality at this first differing position. Induction gives equality throughout the range; hence \(i-1,i+1,i+3\) were not strict for \(P\). The index \(i\) is in the good range here (\(i\ge8\), \(i+8\le r\)), contradiction to the exit.

Now keep the prefix of \(Q'\) through index \(i+8\) as a child state and charge one such strict \(j\) (choose the least). It is a new charge because prior ones are at most \(p-5\), whereas \(j\ge i-1\ge p-1\). Also \(j\le i+3=(i+8)-5\), so the child state has the same buffer invariant. The altered prefix preserves prior charges. At this \(i\), choices of \(u_i\in C_i\) and of the next eight vertices give at most \(D^9\) child prefixes, since the part through \(i-1\) follows \(P\); each prefix certifies its chosen charge. This covers every endpoint not already in the bounded terminal cases.

At each state the number of child states is at most \(L=(3S+10)D^9\), and terminal cases account for at most \(1+L\) endpoints. Recursion depth is at most \(S\) by the distinct-charge budget. Thus for example \(D^8(1+L)^{S+1}\) bounds the whole sphere, uniformly in \(r,o\). The point of choosing lex-max is that branching cannot repeatedly occur at a plateau without one new strict window on the *actual escaping geodesic*. Merely counting strict windows on the chosen axis would not suffice.

## 5. Growth and transfer

With \(W(D)\) the sphere bound, \(|B_H(o,r)|\le1+W(D)\lfloor r\rfloor\). For integer \(r\), the inner ball is the entire component or contains at least \(r+1\) points along a geodesic, giving a doubling constant at most \(2W(D)\). Round real radii using at most two integer doublings, and the degree bound for small radii. As in the other line-graph proofs, for \(e=xy\) and integers \(r\ge1\),
\[
 \frac12|B_H(x,r)|\ \le |B_G(e,r)|,\qquad
 |B_G(e,2r)|\ \le D|B_H(x,2r+1)|.
\]
For the first, choose the last edge of a shortest H-path to each nonroot point; these edges are distinct because the farther endpoint is unique, giving at least $|B_H(x,r)|-1$ edges (the trivial one-point ball is covered by $e$); for the second, any chain of incident edges lifts to a walk reaching its endpoints in at most one additional step. This transfers volume and doubling. Under original G-curvature the known HM diffusion consequences of doubling then apply.

The new scope is bipartite roots of arbitrary degrees even with many squares, not all line graphs of triangle-free roots. The latter could have pentagons, where a noncommon neighbor of \(x\) may lie at distance two from \(z\); then \(R=a-\mu\) in (1) fails, and the tube proof has no substitute yet. The exact regular girth-five antecedent [Chen–Liu–Zhang, arXiv:2602.10396](https://arxiv.org/abs/2602.10396), Lemmas 3.2–3.3, treats positive curvature in a finite regular/amply regular setting, not this square-rich, nonnegative degree-budget theorem.