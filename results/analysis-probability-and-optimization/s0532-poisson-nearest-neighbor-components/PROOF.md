# The complete high-dimensional component law of the Poisson nearest-neighbour graph

19 December 2026. Research manuscript; independent check requested. This concerns directed edges to the single nearest point and weakly connected components. It is not the fixed-dimensional tail problem or high-dimensional percolation of the geometric radius graph.

Insert a point at zero into the unit-intensity Poisson process on \(\mathbb R^d\), take the nearest-neighbour graph, and root the component at zero. Mark each undirected edge \(xy\) by its volume \(s=\kappa_d|x-y|^d\), retaining both arrows on the mutual edge. The rooted marked component converges in total variation to the following finite random tree. First form a **core law**:

* Draw \(Y\) with density \(2y\) on \((0,1)\). Join two core endpoints by a mutual edge of mark \(-\log Y\).
* From each endpoint independently grow a rate-one Yule tree until time \(Y\): every existing node gives birth at rate one. Give the edge to a child born at time \(t\) the mark \(-\log(Y-t)\), and direct its arrow to its parent.

For the typical rooted law, size-bias this core law by the total number of vertices, then choose the root uniformly among its vertices. In particular with \(C_d\) the component of zero, for each \(k\ge2\),
\[
 \boxed{\displaystyle
 \mathbb P(|C_d|=k)\longrightarrow
       \frac{k(k-1)}2\int_0^1 y e^{-2y}(1-e^{-y})^{k-2}\,dy .}
\tag{1}
\]
The proof gives a coupling rate \(O(e^{-c d^{1/6}})\) in TV for the entire rooted volume-marked component. This exponent is not asserted optimal. In (1), the mean of the **limiting** size law is \((3e^2-1)/4\); no convergence of the actual typical-root means or of higher moments is asserted.

**Prior and scope.** [Kozáková–Meester–Nanda (2006), printed pp.529–530 and Theorem 1.3](https://arxiv.org/pdf/math/0605640#page=3) explicitly pass from the difficult fixed-\(d\) component-size question to an indirect high-dimensional statistic, the generation law \(k/(k+1)!\); they do not give the full high-dimensional size or marked tree. The finite-radius branching approximation is classical [Penrose (1996), Theorem 1 and proof](https://doi.org/10.1214/aoap/1034968142), for the undirected geometric threshold graph at a fixed mean degree. Here the local exploration is used with a growing radius-volume cutoff and the directed nearest-neighbour rule, the long edges are controlled, and the complete components are then identified by a Yule and Palm size-bias calculation. In particular, (1) is not a new claim for Penrose's threshold-graph clusters.

## 1. Existence of the core and the size-bias identity

Every forward nearest-neighbour chain reaches a mutual pair. Indeed edge lengths strictly decrease unless the previous point is selected back, except for the null ties. For any prescribed \(L\), the expected number of \(j\)-step distinct paths starting at the Palm point with decreasing edge volume marks all at most \(L\) is at most \(L^j/j!\), even when their void requirements are ignored. This is the \(j\)-point Mecke formula in the successive displacement coordinates, whose radial-volume measures are ordinary Lebesgue measure. Let \(j\to\infty\), then take integer \(L\) covering the first edge, to rule out an infinite descending path. Campbell extends this from the Palm point to all points. The two endpoints of any directed edge lead to the same mutual pair, so components have unique such cores. Sending half a unit from each vertex to each of its two core endpoints gives finite mean mass received under the Palm law; hence no core has infinitely many senders (again Campbell upgrades the Palm null event to all points). Components are finite.

Write \(E_d\) for the event that the Palm point is a core endpoint and \(p_d=\mathbb P(E_d)\). For any bounded test \(F(C,x)\) of the rooted marked component, send \(F(C,x)/2\) from \(x\) to each core endpoint. The mass-transport identity gives
\[
 E\,F(C_d,0)=\frac{p_d}{2}\ E\!\left[\sum_{x\in C_d}F(C_d,x)\,\middle|\,E_d\right].
\tag{2}
\]
In particular the **core-conditional** mean size is exactly \(2/p_d\). This differs from the typical-root mean. A two-point Mecke calculation gives \(p_d=1/(2-\omega_d)\), where \(\omega_d\) is the relative intersection volume of two equal balls whose centers are one radius apart. In fact for a candidate mutual point of volume mark \(s\) the required union void volume is \((2-\omega_d)s\), and the mark measure is \(ds\). The intersection sits in the midpoint ball of radius \(\sqrt3/2\) times the common radius, so \(\omega_d\le(3/4)^{d/2}\). Consequently \(p_d=1/2+O((3/4)^{d/2})\).

## 2. Coupling the truncated Euclidean and weighted trees

The ideal tree is the Poisson weighted infinite tree: from each node run an independent unit-rate Poisson process of positive real marks for its edges to children, with its previously assigned parent edge also available for nearest-edge decisions. Consider a volume cutoff \(L\), and truncate by retaining the potential edges of mark at most \(L\). The corresponding Euclidean potential graph is the graph with distance cutoff \(r_d=(L/\kappa_d)^{1/d}\). In either potential graph a vertex selects its shortest present edge, if any. Such a short choice is its true full nearest edge, because all omitted choices are longer. Thus the resulting directed graph is exactly the full nearest graph with longer edges removed.

Here is a quantitative local coupling. Put \(m=\lfloor d^{1/6}\rfloor\), \(L=d^{1/3}\), \(h=m+2\), and process the ideal truncated tree breadth first to depth \(h\) (process balls only at depths \(<h\)). Its total expected number of vertices through that depth is \(\sum_{j=0}^h L^j\). With probability \(1-O(e^{-c d^{1/4}})\) it has at most \(M=\lceil e^{d^{1/4}}\rceil\) vertices by Markov's inequality.

In the Euclidean exploration, reveal each processed point's ball except parts already exposed. Conditional on the exploration, the Poisson process on the unexposed complement is still fresh; this follows inductively since the next ball is chosen from the past. Complete the fresh part of each new ball by adding an independent ghost Poisson process on the intersection with earlier exposed balls. The completed full-ball Poisson process gives the ideal children for this step, exactly in volume marks and with independent uniform orientations. Old exposed points are not counted as children. The full-ball marks conditional on the past have the undisturbed law, so this construction indeed gives the ideal tree (after any coupling failure just continue generating the ideal tree independently).

Assign ideal positions by their independent directed increments. Conditional on the truncated tree topology, these increments have uniform volume marks in \([0,L]\) and independent uniform directions. Up to the vertex cap, with probability \(1-O(e^{-c d^{1/4}})\) all relative increment radii are at least \(9/10\) and all pairs of distinct increment directions have absolute dot product at most \(1/(40h)\). The failure bounds are \(M(9/10)^d\) and \(C M^2\sqrt d\,e^{-c d/h^2}\), respectively. A path between two ideal nodes of length \(k\ge2\) then has squared displacement in units \(r_d^2\) at least
\[
                     (9/10)^2 k-\frac{k(k-1)}{40h}>1
                        \qquad(2\le k\le2h).
\]
Its increments may occur with either sign, which the absolute dot-product bound controls. Thus there are no off-tree geometric edges between discovered nodes. The separations of all distinct ideal positions, including adjacent ones, are at least \((9/10)r_d\). For any two of their exploration balls, averaging the two squared-distance membership inequalities gives an overlapping volume at most \(L(1-(9/10)^2/4)^{d/2}\). As long as these properties hold in the current prefix, the total conditional chance of a ghost, summed over at most \(M\) reveals, is bounded by \(M^2L(1-(9/10)^2/4)^{d/2}\). Hence, except with stretched-exponentially small probability, the coupled radius graph and ideal truncated tree agree through depth \(h\), exactly in edge marks; for vertices at depth \(<h\) all candidates at most \(L\) have been exposed and their nearest short choices are known.

## 3. Long edges and the core law of the limit

In the Euclidean graph the probability of a long outgoing edge at the root is \(e^{-L}\). At any vertex reached by a geometric path of at least one cutoff edge a long outgoing edge is impossible, since that vertex already has a short candidate. To control **incoming** long edges, for each \(0\le j\le m\) consider a distinct simple geometric path of \(j\) cutoff edges from the root to \(x\), and a point \(y\) with \(y\to x\) and volume mark \(s>L\). The point \(y\) must be off the path: every path vertex has a short candidate when \(j\ge1\). (The \(j=0\) case has only the root.) Mecke, ignoring any further void restrictions and any exclusions involving the prescribed points, bounds the expected number of such choices by \(L^j\int_L^\infty e^{-s}ds=L^j e^{-L}\), since \(B(y,|y-x|)\) must be void of other fresh points. Summing these bounds is \(O(e^{-c d^{1/3}})\). Thus no unexposed long edge can attach to a truncated root component of size at most \(m\), except at this controlled error.

In the full weighted tree the root's smallest child mark is exponential of rate 1. Conditional on it being \(t\), the corresponding child chooses the root back with probability \(e^{-t}\), independently of the root's other children. Thus the core probability is \(1/2\), and conditional on it the common mark \(T\) has \(\operatorname{Exp}(2)\) law. At either endpoint the other available mark processes above \(T\) are independent Poisson processes. A candidate child of mark \(s>T\) points back exactly if it has no child mark below \(s\), independently for each such child, a probability \(e^{-s}\). At an incoming child with parent mark \(s\), the conditioning leaves its child candidates above \(s\) unaltered and independent. This repeats recursively. Hence the backward descendants of each endpoint form a tree with Poisson child intensity \(e^{-s}\,ds\) above their parent mark, independently of the other endpoint. Set \(Y=e^{-T}\); under the core law \(Y\) has density \(2y\). Changing the marks \(s\) into birth times \(Y-e^{-s}\) gives exactly the two independent rate-one Yule trees in the statement, with observation horizon \(Y\).

In particular for \(Y=y\) each endpoint tree size is geometric on \(\{1,2,\ldots\}\) of parameter \(e^{-y}\), by the standard rate-one Yule law (or solve the forward equations of the pure birth chain with rates \(1,2,\ldots\)). The core component therefore has conditional mean \(2e^y\), unconditional mean 4, and an exponential size tail uniformly since \(y\le1\). The probability under its core law of any edge of mark \(>L\) is \(O(e^{-L})\): the core mark has exponential rate 2 and at each incoming vertex the expected number of its children above \(L\) is at most \(e^{-L}\); sum over the finite expected core component size.

The coupled truncated graphs thus agree on the entire marked core component unless the ideal core component has more than \(m\) vertices, a long edge occurs in it or can attach in the real graph, or one of the couplings fails. Indeed if the ideal component is smaller and wholly short, any additional short attachment to its corresponding real truncated component would be visible at geometric depth at most \(m+1\), where all outgoing decisions are known. Any longer attachment is covered by the preceding Mecke path bound. The root core event itself is tested by the short choices unless its outgoing length exceeds \(L\), an event of probability \(e^{-L}\) in both models. It follows that the **core-conditional** marked component laws agree up to \(O(e^{-c d^{1/6}})\) in TV, dividing by the core probabilities bounded away from zero.

## 4. Typical root and explicit law

To transfer the core coupling through (2), truncate the size weight at \(m\). Its bounded part incurs at most \(O(m e^{-c d^{1/6}})\) error. The real conditional tail in expected size is controlled by the exact mean identity:
\[
 E[|C_d|\,{\bf1}_{|C_d|>m}\mid E_d]
 \le |2/p_d-4|
   +E_{\rm core}[|C|{\bf1}_{|C|>m}]
   +O(m e^{-c d^{1/6}}).
\]
The first term decays exponentially in \(d\), and the second exponentially in \(m\) by the Yule description. Thus the same stretched-exponential TV rate, with adjusted constants, holds after size-biasing and uniform rerooting. This proves convergence of the entire finite rooted marked component, not just its radius or one generation.

For fixed \(Y=y\), the sum of the two geometric sizes has mass \((k-1)e^{-2y}(1-e^{-y})^{k-2}\). Mix over density \(2y\) and multiply by the typical size-bias factor \(k/4\) to get (1). Its limiting second moment under the core law is \(E_{\rm core}|C|^2=3e^2-1\) (conditionally it is \(6e^{2Y}-2e^Y\)); this gives the stated mean of the limiting typical law. At level \(j\ge0\) from the mutual pair there are \(2y^j/j!\) expected vertices given \(Y=y\). Dividing their core mean by 4 and setting \(k=j+1\) retrieves \(k/(k+1)!\), exactly the Kozáková–Meester–Nanda generation law, not an additional claim.

## Additional earlier work

Newman–Rinott (1985) already prove the Poisson(1) limiting indegree law. The distinct claims here concern the full component law and marked high-dimensional approximation, not the indegree marginal.
