# Residual odd detectors have a heavy vertex after portable elimination

**Theorem.** Fix \(c\ge39/10\) and a positive integer \(K\). In \(Y_3(n,c/n)\), fix \(P\) to be the union of any collection of whole acyclic components of the incidence graph of \(P_K\); delete those rows and all sampled columns meeting them. Denote the retained integer boundary matrix by \(A'\). There is \(\delta_c>0\), independent of \(K\) and of the choice of those components, such that with high probability every odd-prime detector on every such \(A'\) has a vertex supporting more than \(\delta_c n^2/4000\) nonzero retained triangles. More precisely some vertex is incident to more than \(\delta_c n\) edges each contained in more than \(n/2000\) triangles of the support. A detector is a mod-\(p\) functional on the row cokernel nonzero on an integral torsion class. No independence of the retained sample is asserted.

This uses the [residual sparse-support theorem](linial-meshulam-residual-sparse-support.md), including its **relative-row** and one-further-deletion statements. Work on the event that the full \(P_K\) mask has edge codegree at most \(.0285 n\). Its failure is \(o(1)\). Other probability estimates are joint with, not conditional on, this event.

## 1. Working graphs and the comparison for retained sparse components

Fix a nonempty working graph \(J\) on the vertices, \(m=|J|\) and \(\Delta=\Delta(J)\le\delta n\), with \(\delta\le10^{-5}\) sufficiently small below. A tetrahedron is zero-edge, unique-edge, or hard according to whether it has zero, one or at least two \(J\)-edges. A light row is a retained triangle containing no \(J\)-edge. An allowed light support consists of light rows, has maximum edge codegree \(\le n/1000\), and supports an actual mod-\(p\) cocycle on the retained zero-edge columns. Its components connect along those sampled columns. An interface is a **retained present** nonzero-edge tetrahedron touching that component. It meets at most two light rows, hence at most two light components. A multi component has at least two interfaces.

For a union \(S\) of true light components, \(s=|S|\), any zero-edge tetrahedron with exactly one \(S\)-facet is either absent or deleted by \(P\). If it were retained present, it could neither touch exactly one original support facet nor use another component. The number \(D_S\) of such candidates is at least \(n a s\), where
\[
           a=1-3/n-3/1000-3\Delta/n .
\]
The term \(3\Delta\) per row accounts for adding the fourth vertex and creating a \(J\)-edge. Disjoint selected light trees have their own prescribed sampled retained columns. Use the proof of residual sparse-support comparison (2), keeping only this zero-edge singleton set: it works with any subset of the singleton candidates and allows any additional required retained \(B\) disjoint from that set. Thus the joint probability is bounded by
\[
                      u^{|B|}\exp[-u(1-\theta)D_S],
 \qquad u=c/n,\quad \theta=.015043.                          \tag{1}
\]
The portable witness tree bound remains valid with \(\Delta_S\le n/1000\) here. No restriction on the other light components or their values is imposed.

Write \(F_c(x)=x\exp[c((1+F_c(x))^3-1)]\) for the weighted rooted support-tree series. At both arguments
\[
 x'=\exp[-c(1-\theta)a+3u\Delta/(1-u)],\quad
 x''=\exp[-c(1-\theta)a+3u\Delta]
\]
there is a fixed positive margin below the evaluation radius \(.04e^{-c((1.04)^3-1)}\); \(F_c(x'),F_c(x'')\le .04\) for large \(n\), and every fixed size moment at \(x''\) is \(O_c(1)\). For example \((1.04)^3-1=.124864\) and \(3.90[(1-\theta)(1-.003-.00003)-.00003-.124864]>\log25+.10\), before \(o(1)\) terms. The margin increases with \(c\).

## 2. Uniform budgets for hard samples and multi interfaces

Let \(\rho>0\) be a small constant chosen later. With high probability for every such graph \(J\), every allowable \(P\) and every one common allowed light support, both
\[
 \#\{\text{present hard tetrahedra, including deleted ones}\}
                    \le\rho mn/100,\qquad
 \sum_{\text{multi }C}\deg_{\rm interface}(C)
                    \le\rho mn/20                              \tag{2}
\]
hold. The number of potential hard faces is at most \(m\Delta n+\binom{m}{2}\le 2\delta mn^2\): two of their working edges share a vertex or are disjoint. The binomial tail at threshold \(\rho mn/100\) is \(e^{-\Omega_\rho(mn)}\) if \(\delta\) is sufficiently smaller than \(\rho/c\).

For the second bound write \(b\) for the sum of degrees. Select two distinct interfaces of each multi component. The conflict graph of the selected pairs has maximum degree two since a face can touch at most two light components. An independent color class in a 3-coloring carries at least \(b/3\) of the incidence weight; the interfaces touching those chosen components therefore include at least \(b/6\) distinct retained faces. For an unordered family of \(r\) such components and their chosen pairs, give each a primary and secondary mark. Choices are at most \(mn^2\) for a primary, two candidate light roots inside it, and \(3\Delta s_i\) for the second mark of a component of size \(s_i\). All selected marks are distinct. Their presences and the trees are disjoint from the zero-edge singleton set in (1). For a fixed such code use \(2^{D}=\sum_{W}1_{\{W\text{ all retained present}\}}\), over all subsets of the candidate interface family of size \(\le3\Delta s\), where \(D\) counts the distinct retained present interfaces of the union. Applying (1) with the extra requirements \(W\) bounds its expectation on the code event by
\[
    2^{2r}u^{2r+t}(1+u)^{3\Delta s}
                         \exp[-u(1-\theta)D_S] .
\]
Here \(t\) is the number of specified tree faces; marked faces can be repeated in \(W\) at cost at most \(2^{2r}\) instead of a second presence probability, and tree faces are zero-edge so never in \(W\). This handles dependence of the retained interface sample on the masks. Markov at \(D\ge b/6\) supplies \(2^{-b/6}\). The exponential in \(s\) is absorbed into \(x''\). Summing each component's rooted tree weight times its marks thereby costs \(C_c m\Delta\), since the size moment is bounded. The factorial \(r!\) divides the unordered family encoding since its distinct primary faces and component roots recover the components. The total upper bound for a certificate with \(D\ge\rho mn/120\) is \(2^{-\rho mn/120}\exp(C_c m\Delta)\). Choose \(\delta\) small so this is exponentially small in \(mn\). For each \(m\) the choice of \(J\) costs at most \((en^2/m)^m\), beaten by these exponents. This gives (2) simultaneously, not by conditioning on any one chosen support.

## 3. Joint effective-cut bound with portable deletions

For \(e=\{a,b\}\in J\) let \(V_e\) be the vertices other than \(a,b\) adjacent in \(J\) to neither, \(N_e=|V_e|\ge(1-2\delta)n-2\). The host edges \(vw\) on \(V_e\) are the pairs not themselves in \(J\). They index potential tetrahedra having \(e\) as their unique \(J\)-edge. Let \(V_e^*\subset V_e\) keep those \(v\) with \(e+v\) retained, so at most \(.0285n\) vertices were discarded. An effective clean link is any graph on \(V_e^*\) formed from retained sampled host edges and retaining every one not touching the chosen light support.

Choose distinct \(e\)'s, each with a fixed set \(W_e\subset V_e\) of size \(w_e\), and any prescribed interior spanning tree or rooted forest on \(W_e\). In the event counted assume \(W_e\subset V_e^*\) and require those interior edges retained and present. Let
\[
 Q_e=\#\{\text{host edges between }W_e\text{ and }V_e\setminus W_e\}
          \ \ge w_e(N_e-w_e-\Delta).
\]
The crossing count uses the **full** \(V_e\), so no union over which right-side vertices are deleted is made. For a common \(P\) and common light support allowing no effective crossing from any \(W_e\), the joint probability of existence together with the interior requirements \(B_{\rm int}\) is at most
\[
 u^{|B_{\rm int}|}
        \exp\!\left(-.90u\sum_e Q_e+.0285un\sum_e w_e\right).     \tag{3}
\]

Here is the full combined count. A sampled crossing face that is retained must meet the chosen light support; otherwise its two \(e\)-rows would both be retained and it would give a clean crossing. Assign each retained sampled crossing to one common light component touching it and designate one primary crossing per used component, globally across all cuts. Take \(S\) to be the union of those components, with disjoint retained zero-edge witness trees. Within a component, optional additional assigned crossing faces lie among at most \(3\Delta s_i\) interface candidates. The set \(D_S\) of zero-edge singletons is disjoint from the full crossing candidate pool \(Q\), with \(|Q|=\sum Q_e\). In \(D_S\) every sampled face must be deleted by \(P\).

Now take the whole portable components meeting a sampled deleted member of \(Q\cup D_S\), choose one such primary per component, and use their full tree codes as in the residual sparse comparison. Any portable primary has at least two and at most three candidate \(P\) rows: for a \(D_S\) face its unique \(S\)-facet is retained, and for a crossing face the \(e+v\) row with \(v\in W_e\) is retained. The bound by \(\theta=3(.07)^2+(.07)^3\) per primary will therefore apply. Let \(U\) be the selected portable rows (disjoint from \(S\)). Charge absence for all singleton-\(U\) candidates outside \(Q\cup D_S\). Their count is at least
\[
 |U|\,n(1-3/n-3(.0285)-3/1000-3\Delta/n)
                  -.0285 n\sum_e w_e .                         \tag{4}
\]
Indeed counting singleton-\(U\) incidences loses \(3(.0285)n\) per row, and excluding all faces with an \(S\)-facet loses at most \(3n/1000\) more. To exclude crossing candidates through a portable row containing no \(J\)-edge, at most \(3\Delta\) new fourth-vertex choices introduce a \(J\)-edge. A portable row containing at least two \(J\)-edges lies in no crossing. A portable row containing a sole \(J\)-edge \(e\) can be in a crossing only for that \(e\); its outside vertex must lie on the right, since left rows are retained. For each of its at most \(w_e\) extensions into the left there are at most \(.0285 n\) such right portable rows in total per \(e\). This gives the last term of (4). It deliberately pays for overlap with the whole crossing pool instead of asserting disjoint absence factors.

Factor \((1-u)^{|Q|+D_S}\), replacing weight for each required sampled member of this pool by \(u/(1-u)\). The present set of this pool is exactly its coded retained light-assigned crossings together with the portable-tree top faces in it. Outside the pool all distinct required faces have weight \(u\); for portable tree presences one can overestimate with \(u/(1-u)\). The required interior edges and light tree faces are disjoint from one another, the pool and the portable presences in every valid code (the former are retained). The singleton-\(U\) absences from (4) are disjoint from the pool and from all required faces. Thus (4) supplies the common cost \(\exp(.0285 u n\sum w_e)\) and a factor \(x_P^{|U|}\), where \(x_P=\exp[-c(1-3/n-3(.0285)-3/1000-3\Delta/n)]\). With \(C=c/(1-u)\) one has \(F_C(x_P)\le.07\) by the same radius bound as before (since \(3/1000+3\delta<3/500\)). As each portable component is entirely coded, its other faces within the pool are already charged as tree presences, not separately chosen independent events.

For each fixed light code, sum over all portable primary subsets of \(Q\cup D_S\), ignoring the restriction of disjointness from chosen light primaries only in the upper bound. This turns the pool absence factor into \((1-u+u\theta)^{|Q|+D_S}\), times the stated common overlap cost. For the light trees the bound on \(D_S\) turns its portion into \(\exp[-c(1-\theta)a|S|]\); all optional extra assigned crossings add weight at most \(\exp[3u\Delta |S|/(1-u)]\). Sum the light witness tree weights using \(F_c(x')\le .04\). Each light primary has at most two root choices, so its weight after this sum is \(\le .08u/(1-u)\). Choosing their unordered subset of \(Q\) gives the extra \((1+.08u/(1-u))^{|Q|}\). The log per crossing candidate is at most \(-u(1-\theta)+.08u/(1-u)\le-.90u\) at large \(n\). The interior presence cost remains \(u^{|B_{\rm int}|}\), giving (3). All products arose from distinct face labels in actual codes and positivity when relaxing the code enumeration, not from independence of different choices of masks.

## 4. Most working links have a large unmarked component

Fix \(\beta=1/10000\), and choose \(\rho>0\) with \(\rho\log(2e/\rho)<.02\beta\), then use a \(\delta\) small enough for (2) as well as \(\delta\le10^{-5}\). Call \(e\) bad if some effective clean link either lacks a component of size \(>N_e/2\), or has a union of nonlargest components meeting some designated set of at most \(\lfloor\rho n\rfloor\) roots with total size \(\ge\beta n\). The roots may depend on the whole sample, support and portable choices. There are fewer than \(\lceil m/4\rceil\) bad links with high probability, simultaneously for each \(J\) and a common allowed \(P\) and light support.

As before each bad link gives one candidate \(W_e\) of type:
1. \(N_e/4\le w_e\le N_e/2\), no interior requirements.
2. \(\beta n\le w_e\le N_e/4\), with a retained spanning tree on it.
3. \(\beta n\le w_e\le2\beta n\), with a retained spanning forest rooted at some of the designated roots.
All chosen \(W_e\)'s consist only of retained rows. If no giant exceeds \(N_e/2\), the retained graph still has at least \(N_e-.0285n>N_e/2\) vertices, so take a component of medium size or accumulate smaller ones. In the root-union case each nonlargest component is at most \(N_e/2\); a large nonlargest one supplies type 1 or 2, otherwise accumulate root-hit components of size \(<\beta n\) to get type 3.

For type 1 put \(z=w_e/N_e\). The type count \(\binom{N_e}{w_e}\) has entropy cost \(\le w_e[-\log z+1-z/2]\) for \(z\in[1/4,1/2]\), using the binary entropy inequality. The per-row amount in the magnitude of the exponent of (3) is at least
\[
        c[.90(N_e/n)(1-z)-.90\delta-.0285].
\]
The difference from that cost is \(>.19\) for all large \(n\): at the minimum \(c=3.90\) it is concave in \(z\), with endpoints exceeding .20 before the \(O(\delta+1/n)\) margin, and increases in \(c\). For types 2 and 3, their \(w_e\le N_e/4\) for all large \(n\), so the coefficient is at least \(.646c\), while \(.646c-\log(ec)>.14\) throughout \(c\ge3.90\). Choice of vertices and a spanning tree, with \(u^{w_e-1}\) required edge presences from (3), has cost at most \(C_c n(ec)^{w_e}\). For type 3 take \(h\) distinct root vertices in \(W_e\) from a set of size \(r\le\lfloor\rho n\rfloor\). Choices of a parent map for the other \(w_e-h\) vertices and its presence, together with the new labels, cost at most \(\binom rh(ec)^{w_e}\); use \(\binom{N_e-h}{w_e-h}w_e^{w_e-h}u^{w_e-h}\le(ec)^{w_e}\). Sum \(h\) then allow all root sets (enlarge to size \(\lfloor\rho n\rfloor\)); combined extra cost \(\le\exp[\rho n\log(2e/\rho)]\) is beaten by \(e^{-.14 w_e}\). These counts prove an \(e^{-\gamma n}\) bound per edge with a common constant \(\gamma>0\), jointly via (3). Choosing \(\lceil m/4\rceil\) affected edges and summing over \(J\) is negligible against this exponential. This is the same-support statement needed for the deterministic clearing below.

## 5. Integral cleaning iteration in the residual matrix

Suppose \(q\) detects odd torsion in \(A'\). Let \(J_0\) consist of all edges supporting \(>n/2000\) of its retained nonzero triangles, and suppose \(\Delta(J_0)\le\delta n\). Keep a working subset \(J\subseteq J_0\) and maintain that each edge outside \(J\) has support codegree at most \(n/1000\). Initially this is immediate. Its restriction to the light (no-\(J\)) retained rows is an allowed light support. If \(J\) is empty, the residual sparse theorem already contradicts detection.

For each working \(e\), mark the relevant host vertices in every retained hard tetrahedron containing \(e\), and both outside endpoints of each retained unique-link tetrahedron of \(e\) touching a multi light component. Across the working graph there are at most 12 marks per hard tetrahedron and at most 2 per multi interface incidence. By (2) total marks are therefore less than \(\rho mn/4\). Fewer than \(m/4\) edges have more than \(\rho n\) marks. Together with §4 choose an edge \(e\) that has at most that many and is not bad.

For this \(e\) take the effective clean link formed by omitting retained unique-link edges touching multi components and edges where a once-interface component has nonzero mod-\(p\) flux. It retains all untouched retained edges; all other omitted edges are allowed by the effective-cut definition. On a clean edge the cocycle equation says that \(q([a,b,v])\) at \(e=\{a,b\}\) takes the same value at both endpoints, orienting \(e\) consistently. If a once-interface component occurs, its flux is the signed sum on the light facets of the tetrahedron. A retained unique-edge tetrahedron has exactly two \(e\)-rows and two light rows. Different once-interface components can have cancelling flux; omitting whenever either has nonzero flux is allowed. Subtract an integral coboundary on the \(e\)-edge, restricted to retained rows, so the common value on the largest link component is zero. This vanishes on all retained columns, since all their rows are retained, and does not change any light row.

On unmarked nonlargest link components choose a constant integer representative of the resulting value on each retained \(e+v\) row; take zero initially on all other rows. A nonzero flux of this partial lift can only occur on an omitted link edge, never on a hard face (its relevant host vertices were marked) or an omitted multi interface (its endpoints were marked). At any remaining nonzero flux there is a once-interface component with nonzero mod-\(p\) flux there. The relative residual matrix on that component's rows **after deleting that one interface column** has no odd \(p\)-torsion by the one-column, relative-row sparse theorem. All its other touched retained columns are internal zero-edge columns. Hence restriction of \(q\) to that component lifts to a \(\mathbb Z_{(p)}\)-valued functional zero on its internal columns: the relative cokernel over \(\mathbb Z_{(p)}\) is free and any mod-\(p\) functional lifts. Its flux on that unique interface is a unit in \(\mathbb Z_{(p)}\). Multiply it by a localized coefficient cancelling the prescribed flux, and extend by zero off the component. Each such component is used at only its unique interface. The total is an actual \(\mathbb Z_{(p)}\)-valued functional vanishing on every retained column. Its reduction has zero evaluation on integral torsion, so subtracting it preserves detection. The light corrections create no supports outside the original light support and do not touch \(e\)-rows.

The remaining supported \(e+v\) rows consist only of those on the marked nonlargest link components (\(<\beta n\)) and those on at most \(2\Delta\) nonhost outside vertices. Deleted rows never enter the calculation. Now remove \(e\) from \(J\). Every other edge \(f\ne e\) can gain a triangle only if it shares a vertex with \(e\), and then at most one (their union); light corrections only subtract on their old supports. Thus across the whole iteration any original light edge gains at most \(2\Delta(J_0)\) entries and any cleared edge at most that many after clearance. The bounds \(n/2000+2\Delta(J_0)<n/1000\) and \(\beta n+4\Delta(J_0)<n/1000\) maintain the invariant. The uniform estimates (2)–(3) permit repeating without an independence assumption. With \(J=\emptyset\) contradiction to the residual sparse theorem follows. Hence \(\Delta(J_0)>\delta_c n\), and summing the incident heavy-edge codegrees counts each supported incident triangle at most twice. This gives the claimed retained heavy vertex.

**Scope.** The proof transports heavy-vertex concentration to the true residual matrix. It makes no claim that such detectors cannot exist in the original sample, nor that the comparison holds for arbitrary adaptively deleted bits outside full acyclic portable components.
