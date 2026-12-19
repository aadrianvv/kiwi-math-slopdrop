# Clique-sensitive sharp regularity for a linear section of a flag face ring

Research note, 19 December 2026. A refinement of [the squarefree quadratic support theorem](caviglia-special-hyperplane-regularity-unbounded-sharp-support.md), not a new answer to Caviglia's original general question. Nguyen's earlier determination of that question remains credited there.

**Theorem.** Let \(I\) be squarefree quadratic, let \(\Delta\) be its flag Stanley–Reisner complex, let \(0\ne L\) be linear with variable support \(W\), and set \(m=|W|\), \(c=\omega(\Delta|_W)\), and \(r=\operatorname{reg}(S/I)\). Over every field,
\[
        \operatorname{reg}(S/(I,L))\ \le\ r+\max(0,m-c-1). \tag{1}
\]
This is simultaneously sharp for every \(r\ge1\) and \(1\le c\le m\). The feasible case \(r=0\) has \(I=0,c=m\) and equality. For every fixed support graph on \(W\), it is also sharp whenever \(r\ge c\); if the prescribed support graph is a clique, equality is achievable for every \(r\ge0\). No claim of fixed-graph sharpness is made for nonclique support and \(r<c\). This is separate from the all-squarefree, nonflag bound.

## 1. One extra vertex costs nothing after a clique

Set \(\Gamma_A=\bigcup_{w\in A}\operatorname{st}_\Delta(w)\) with closed stars. As in the companion, \(I:L=I_{\Gamma_W}\) and \(\operatorname{reg}(S/(I,L))\le\max(r,\operatorname{reg}k[\Gamma_W])\). By Hochster's formula every induced \(\Delta|_U\) has \(\widetilde H_j=0\) for \(j\ge r\). Assume \(r\ge1\).

Any restriction \(\Gamma_C|_V\) with \(C\subseteq V\) a nonempty clique is acyclic: each nonempty subfamily intersection of the stars is a cone at any subfamily member, since in a flag complex it is the induced complex on the common closed neighbors. Augmented Čech or the nerve lemma gives the assertion. For arbitrary \(U\), the union of \(\Gamma_C|_{U\cup C}\) with \(\Delta|_U\) is \(\Delta|_{U\cup C}\), and their intersection is \(\Gamma_C|_U\). Mayer–Vietoris gives \(\widetilde H_j(\Gamma_C|_U)=0\) for \(j\ge r\).

Now take a vertex \(d\notin C\). Fix arbitrary \(U\), put \(T=U\cap N_\Delta[d]\), \(C_+=C\cap N_\Delta[d]\), and set \(V=T\cup C\cup\{d\}\). Consider
\[
  F=\Gamma_C|_{T\cup C},\qquad E=\operatorname{st}_\Delta(d)|_V .
\]
The first complex is acyclic by the clique argument and the second is a nonempty cone. Their union is \(\Delta|_V\): every face containing \(d\) lies in \(E\), as does every face contained in \(T\) by flagness. Any other face contains a member of \(C\) and not \(d\), so lies in \(F\). Their intersection is \(\Gamma_C|_{T\cup C_+}\), including when \(d\in T\). Therefore Mayer–Vietoris gives
\[
 \widetilde H_{j-1}(\Gamma_C|_{T\cup C_+})=0\qquad(j\ge r),
\]
since \(\widetilde H_j(\Delta|_V)=0\). Next,
\(\Delta|_{T\cup C_+}=\Delta|_T\cup\Gamma_C|_{T\cup C_+}\) with intersection \(\Gamma_C|_T\). The vanishing just proved and \(\widetilde H_j(\Delta|_{T\cup C_+})=0\) yield an injection
\[
       \widetilde H_{j-1}(\Gamma_C|_T)\longrightarrow
       \widetilde H_{j-1}(\Delta|_T)\qquad(j\ge r).
\]
Finally \(\Gamma_{C\cup\{d\}}|_U=\Gamma_C|_U\cup\Delta|_T\) with intersection \(\Gamma_C|_T\). In its Mayer–Vietoris sequence the two degree-\(j\) terms vanish for \(j\ge r\) and the displayed injection kills the connecting term. Hence all induced restrictions of this enlarged union still vanish in degrees \(j\ge r\). The statement is valid also for \(r=1\), where the injection uses reduced \(H_0\).

Adding any one further star can raise this vanishing threshold by at most one: its restriction is induced in \(\Delta\), and its intersection with the old restricted union is the restriction of that same old union to the closed neighborhood of the new vertex. Apply Mayer–Vietoris in all \(U\). Start with a maximum clique of \(W\), and when \(W\) is not itself a clique use the free singleton step above before adding the remaining \(m-c-1\) stars. This proves (1).

## 2. Simultaneous sharpness and fixed support graphs

Assume \(c<m\), and put \(b=m-c+1\ge2\). Start with the independent-support example of the companion on \(b\) base variables \(x_1,\ldots,x_b\) and \(b\) support vertices. Replace the first support vertex by a \(c\)-clique of true twins: these support vertices are mutually adjacent, see every base vertex except \(x_1\), and are nonadjacent to the other \(b-1\) support vertices. Each other support vertex sees every base vertex except its individually paired one. Thus \(W\) has \(m\) vertices and clique number exactly \(c\). All restrictions of the complex are a base simplex with simplexes attached along simplex faces, so their positive reduced homology vanishes; a nonedge supplies reduced \(H_0\). Hence \(r=1\). With \(L\) the sum of all support variables, the colon deletes precisely the full base face \(X\) besides the original nonfaces, and \(I:(x_X)\) is the ideal of all support variables. This is because all proper base faces are in a peripheral facet, and all support vertices miss their paired base vertex. The exact sequences from the companion now give
\(\operatorname{reg}(S/(I:L))=\operatorname{reg}(S/(I,L))=b-1=m-c\), using \(b>1\). Tensor with a complete intersection of \(r-1\) disjoint squarefree quadrics in fresh variables, not in \(L\), to attain \(r+m-c-1\) for every \(r\ge1\). For \(c=m\) take the support variables freely adjoined to the complete intersection of \(r\) disjoint squarefree quadrics; their nonzero sum eliminates one free variable, so both regularities are \(r\).

For a prescribed noncomplete support graph \(J\) on \(m\) vertices, instead use the edge ideal of the fully whiskered graph of \(\overline J\), with base leaf \(x_i\) adjacent only to \(w_i\) in the edge-ideal graph. Its Stanley–Reisner graph on the supports is \(J\). The quotient regularity is \(c=\omega(J)\) by [Mahmoudi–Mousivand–Crupi–Rinaldo–Terai–Yassemi, Theorem B](https://arxiv.org/pdf/1006.1087#page=3): the graph is very well-covered, since every maximal independent set includes exactly one of each matched leaf and its base vertex. Its induced matching number is \(\alpha(\overline J)\): the whisker edges of independent vertices attain it, and from each induced-matching edge one may choose an original nonleaf endpoint, producing independent vertices of \(\overline J\). Every face containing a support belongs to its star, every proper face of the central base simplex extends by a missing support, and the full central face does not. Thus \(I:L=I+(x_1\cdots x_m)\) and \(I:(x_1\cdots x_m)\) is the support variable ideal once more. Since \(m>c\), the two exact sequences give section quotient regularity \(m-1\), attaining (1) at \(r=c\). A tensor product with \(r-c\) disjoint squarefree quadric factors then preserves this exact support graph and gives equality at every \(r\ge c\).