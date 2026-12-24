# Distinct tree-of-triangles FUSF components touch only finitely often

On the weighted network \(T_k\times K_3\) of the companion manuscript, \(k\ge3\), put conductance \(w>0\) on every triangle edge and \(1\) on every matching edge between adjacent triangle fibers. Almost surely, **every two distinct components of the free uniform spanning forest (FUSF) are joined by only finitely many edges of the underlying network**. In the disconnected regime of the companion this is nonvacuous. In particular it holds for every unweighted \(T_k\times K_3\), \(k\ge13\), where the forest has infinitely many components.

This answers the second, special-choice clause of [Pete–Timár, Problem 6.2, author version pp. 22–23](https://arxiv.org/pdf/2006.06387#page=23), in *Annals of Probability* 50 (2022), 2218–2243, [DOI 10.1214/22-AOP1581](https://doi.org/10.1214/22-AOP1581). It does not assert pairwise finite contacts for other cross-sections, nor a conclusion about independent sprinkling in Problem 6.3. We use the exact finite-volume sampling and infinite expansion proved in [the triangle transition companion](pete-timar-triangle-fusf-exact-connectivity-threshold.md), §§1–3.

## 1. Two partitions in each branch

Root the base tree at any fixed bag. In the companion's top-down representation, a branch consists of its boundary \(A=(A_1,A_2,A_3)\) in the parent bag, the selected matching edges between \(A\) and its next bag \(U\), and the branch interior below. Write \(\pi\) for the prescribed virtual partition of \(A\), and \(\rho\) for the actual partition, made by finite real paths in this branch only. Thus \(\rho\) refines \(\pi\). For the local choices at \(U\), write \(C=w+bc\), \(b=k-1\), \(a=c/C=(1+3C)^{-1}\), \(\theta=ba\), and \(r=ba^2\). The uncolored virtual \(U\) forest has at most two edges, and each of its selected edges is independently actual with probability \(1-\theta\), or has any specified child color with probability \(a\). Two edges of one child color prescribe a triple for that child, and are always expanded simultaneously.

After selecting the local forest and matches, reveal the actual partitions of the child branches on \(U\). Together with the actual horizontal edges and matching set these partitions determine \(\rho\) at \(A\), since a finite path across the branch can be cut at its visits to \(U\), and conversely each such child connection is a finite real path. Given the local choices and the two partitions of each child, the child interiors are independent with the respective conditioned laws. Indeed they are independent originally given their virtual partitions, and any extra information about the actual partition of \(A\) imposes no further restriction once the children's actual partitions and the local choices are known.

Suppose two distinct FUSF components meet the fixed top bag. Label their vertices there red and blue, leaving the other vertices unmarked. In any descendant branch give its boundary \(A\) these same component labels. After the local revelation, a vertex of \(U\) receives a label exactly when it is joined by an actual path in the branch to a labeled \(A\) vertex, and then receives that label. This is exact even if some vertices of \(A\) are connected through the exterior: any connection of a \(U\) vertex to the fixed anchor components passes through an \(A\) vertex of the corresponding color. If \(U\) fails to contain both colors, we stop examining that branch; no descendant can have both. Otherwise give every child branch the resulting three \(U\) labels, along with its new \(\pi,\rho\).

This is a finite-type branching exploration whose state specifies both partitions and all three boundary labels (up to permutations and interchange of red and blue). At the top bag, the actual child partitions and its actual horizontal edges already determine the components meeting that bag, so that choosing the two top component labels based on that information does not bias the still-hidden interiors. Independence after the revelation above makes the offspring law depend only on the current state; all probability calculations below can be done conditional on this state. It is not necessary to assume independence between the children of one parent.

## 2. Failure probabilities in a virtual connection

It suffices to study the strictly disconnected regime, where
\[
  \Xi=r+\frac{4(\theta-r)(1-a)}{3(1-r)}>1.
\]
Let \(s\) be the conditional probability a virtual pair \(P\) fails to be an actual pair, let \(e=1-s\), and let \(y\) be the conditional probability a specified pair in a virtual triple \(T\) fails to be actually connected. The companion shows \(s>0\); also \(e>0\) by choosing the \(U\)-pair case with its edge actual. The exact branch sampling gives
\[
 \begin{split}
 s&=a\theta s+(1-a)y,\\
 (1-r)y&=\frac{4}{3}(\theta-r)s-\frac{1}{3}(\theta^2-r)s^2.
 \end{split}
 \tag{1}
\]
For \(P\) the \(U\)-pair case has probability \(a\), and otherwise the prescribed \(A\)-pair goes through a uniform \(U\)-triangle tree. For \(T\) that triangle tree is always used. Its specified path has length one with probability \(2/3\), length two with probability \(1/3\). If its entire pair of edges has one child color (probability \(r\)), the requested connection fails with probability \(y\), even if the second edge was not on the specified path. Otherwise each used virtual edge supplies one pair task with failure probability \(s\); the only intersection term is on the two-edge path when both colors are distinct children. This gives (1). Dividing by \(s\) yields the useful identity
\[
 \Xi-1=\frac{(1-a)(\theta^2-r)}{3(1-r)}\,s.
 \tag{2}
\]

## 3. Cross states die out

Call a branch state **cross** if one of its virtual blocks contains a red and a blue boundary vertex. A non-cross (neutral) parent cannot produce a cross child. In fact, if two marked \(U\) vertices in a virtual child block carry different colors, their actual paths to \(A\), joined by that virtual connection, give a virtual connection between differently colored \(A\) vertices. Below we write \(S=(R,B,*)\) and \(D=(R,R,B)\) up to symmetry, where \(*\) denotes unmarked; a subscript \(0\) denotes an actual singleton partition.

For a virtual pair across the colors the actual partition necessarily has three singletons. In the \(U\)-pair case there is at most one cross child. In the \(U\)-triple case the third matching edge is absent, so the third vertex of \(U\) is either unmarked or in the actual component of one of the two matched marked vertices. If the two abstract edges share a child color, there is at most one cross child; otherwise, in the unmarked case at most the direct red–blue abstract edge crosses, and in the marked case one abstract edge is an actual connection between equal colors, leaving at most one cross child. In none of these cases can a child be of virtual triple, actual singletons, and marking \(D\): to give the unmatched third \(U\) vertex a mark in the triple case requires an actual \(U\)-connection.

Now suppose the virtual partition is a triple, so all three matches are present and the actual partition at \(U\) is identical to \(\rho\) at \(A\). If \(\rho=0\) and the marking is \(S\), the same-child case produces one such triple and otherwise at most the direct opposite-color edge crosses. In either this state or the preceding virtual-pair cross state, there is positive probability of no cross descendants in the very next generation: choose the \(U\)-triple path from red to blue through the third vertex, give its two edges distinct child colors, and have both requested child pairs fail. This event has positive probability before conditioning on the required actual singleton partition (because \(b\ge2\) and \(s>0\)); it implies that partition and the third \(U\) vertex is unmarked in both cases. If instead \(\rho\) is a same-color pair (necessarily with marking \(D\)), the same-child case gives one triple of the same kind; otherwise one of the two edges resolves and joins the same-color pair, leaving at most one cross child, a virtual pair. There is positive probability of this latter transition: take the actual horizontal edge for the same-color pair and a failing virtual edge to the third vertex, with different colors for those edges. Thus all these ordinary cross states have at most one cross successor and, uniformly over their finite state set, have positive probability of extinction within two generations.

The one remaining cross state is a virtual triple with \(\rho=0\) and marking \(D\). It has a successor of that same type if and only if both abstract edges of the \(U\) tree use the same child color. Conditional on \(\rho=0\) this has probability exactly \(r\): on the same-child event, \(\rho\) is precisely the independent actual partition of a child prescribed a virtual triple, with the same probability of being \(0\) as for the parent prescribed a virtual triple. (That probability is positive, as seen by giving the two edges different child colors and having both pairs fail.) Otherwise this exceptional parent produces at most two ordinary cross children, and the exceptional type never arises from ordinary cross states. Since \(r<1\), every cross process started at a single branch dies in finite time almost surely.

## 4. Neutral states are strictly subcritical

There are five neutral types, using \(0\) for the singleton partition:
\[
\begin{array}{c|c|c|c}
\text{type} & \text{marking} &\pi & \rho\\ \hline
0D&D&0&0\\
0S&S&0&0\\
J&D&\text{duplicate-color pair}&\pi\\
I&S&\text{marked--unmarked pair}&0\\
K&D&\text{duplicate-color pair}&0
\end{array}
\]
A virtual triple cannot be neutral while both colors are present. Define \(q=1-\theta s=(1-\theta)+\theta e\), \(g=Ca^2=a(1-a)/3\), and \(A_*=bq-\theta e\). Assign positive weights
\[
 v_D=1,\quad v_S=\tfrac12,\quad
 v_J=\frac{aA_*}{e(1-r)},\quad
 v_I=\frac{(b-1)r v_S}{1-r},\quad
 v_K=\frac{(b-1)r v_D}{1-r}.
 \tag{3}
\]
Here \(A_*=b(1-\theta)+(b-1)\theta e>0\). We compute the mean sum of successor weights.

For \(J\), only the \(U\)-pair case keeps the solitary opposite color (the \(U\)-triple case omits its matching edge). This has probability \(a\) before conditioning, and the selected edge must resolve in the branch. Before conditioning it is actual with probability \(1-\theta\), giving \(b\) successors of type \(0D\); with probability \(\theta e\) it is a resolved child pair, giving \(b-1\) successors of type \(0D\) and one \(J\). Dividing by \(e\) for the required parent partition gives mean \((a/e)[A_*v_D+\theta e v_J]=v_J\), with self coefficient \(r\). For \(I\) or \(K\), the relevant \(U\)-pair case must fail to resolve, and occurs with conditional probability \(a\theta s/s=r\). Again the \(U\)-triple case has no match for the opposite-colored singleton and is killed. Thus the respective means are \(r[(b-1)v_S+v_I]=v_I\) and \(r[(b-1)v_D+v_K]=v_K\), also with self coefficient \(r\).

For a singleton parent, the singleton \(U\) case matches all vertices and has probability \(a^2\), giving mean contribution \(r v_D\) or \(r v_S\). The triple \(U\) case has only one match and is killed. In the \(U\)-pair case there are four matching options preserving both colors for \(D\) (two ways to match a duplicate-color pair, and one way for each mixed pair), and two for \(S\) (the two pairs containing the unmarked vertex, matching the marked member). Each option has unconditioned probability \(g\) under the parent-singleton law, by the weights in the companion; each preserves both colors independently of whether that virtual edge resolves. Resolution gives marking \(D\) at \(U\), and failure gives \(S\). Averaging the real and child cases, the contribution per option is
\[
 B_*=A_*v_D+(b-1)\theta s\,v_S+\theta e\,v_J+\theta s\,v_I.
\]
For example, the unresolved case has one child of type \(I\) and \(b-1\) of type \(0S\), and an actually resolved child gives one \(J\) and \(b-1\) of type \(0D\). Since \(4/v_D=2/v_S=4\), the two singleton parent means divided by their own weights have the same value. Substituting (3) and \(\theta^2-r=(b-1)a\theta\), and then using (2), yields
\[
 \begin{split}
 r+4gB_* &=
 r+\frac{4g}{1-r}\left[b-\theta-\frac{(b-1)\theta s}{2}\right]\\
 &=\Xi-2\,\frac{(1-a)(\theta^2-r)}{3(1-r)}s
 =2-\Xi<1 .
 \end{split}
\]
Now increase each of \(v_J,v_I,v_K\) by the same sufficiently small positive amount. The two singleton strict inequalities persist, and the other three become strict, since their self coefficients are \(r<1\) and none of their other terms uses any of \(v_J,v_I,v_K\). By finiteness of the type set there is a uniform factor below one for the ratio of each neutral offspring mean weight to its parent weight. Iteration and positivity of the minimum type weight imply almost-sure extinction of any finite neutral population.

By §3, there are only finitely many cross generations and finitely many neutral immigrants from them almost surely; by this section none of the neutral families survives. There are finitely many initial branches at the top bag, so the entire two-label exploration dies out almost surely for each pair of distinct components meeting a fixed bag.

## 5. Contacts

The projection of a connected FUSF component to the locally finite base tree is a connected subtree. Two such subtrees have connected intersection; if the intersection is infinite and contains the anchor bag, it contains an infinite descending ray from that bag. Along that ray every bag would contain both labels, contrary to extinction. A countable union over anchor bags and their at most three pairs of distinct components therefore gives finite intersection for every pair almost surely.

Each same-bag contact projects into this finite intersection. Each matching contact projects to a base-tree edge with one endpoint in each subtree. If such an edge has neither endpoint in the intersection, the subtrees must be disjoint, since otherwise the unique path through an intersection point would conflict with that edge. When the subtrees are disjoint there is at most one such base-tree edge, also by uniqueness of paths. All remaining candidate base-tree edges are incident to the finite intersection, and each fiber and each edge cut are finite. This proves pairwise finiteness of contacts in the underlying network.