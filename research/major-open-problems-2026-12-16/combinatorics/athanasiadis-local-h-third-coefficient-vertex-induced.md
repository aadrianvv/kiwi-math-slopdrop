# The second local Lefschetz map for vertex-induced subdivisions

**Research draft, 19 December 2026.** [Athanasiadis, *Flag subdivisions and \(\gamma\)-vectors* (2012), Question 3.5, p. 266](https://msp.org/pjm/2012/259-2/pjm-v259-n2-p01-p.pdf#page=11) asks whether local \(h\)-vectors of vertex-induced homology subdivisions of a simplex are unimodal. [Larson–Stapledon, *Lefschetz properties of local face modules* (2025), Theorems 1.3 and 1.6](https://arxiv.org/pdf/2504.02038#page=2) prove the first inequality \(\ell_1\le \ell_2\) and its local Lefschetz lift in every dimension, giving full unimodality through simplex dimension four. We prove the next inequality in every dimension, and hence full unimodality through dimension six, for topological (in particular geometric) vertex-induced subdivisions and, more generally, vertex-induced \(\mathbb F_2\)-homology subdivisions. The full problem in higher dimensions and for subdivisions which are homology subdivisions only in other characteristics is not claimed.

**Theorem.** Let \(\sigma:\Gamma\to 2^V\) be a vertex-induced homology subdivision over \(\mathbb F_2\), with \(d=|V|\ge5\). The rank of the subdivided simplex is \(d\), so its dimension is \(d-1\). Over the rational function field in the coefficients of a generic special l.s.o.p., over any ground field of characteristic \(2\) or zero, multiplication by the sum \(\lambda=\sum_v x_v\) of the vertex variables gives an injection
\[
  \lambda:L^2(\Gamma)\longrightarrow L^3(\Gamma).
\]
In particular the numerical inequality \(\ell_2(\Gamma)\le\ell_3(\Gamma)\) holds for all such subdivisions. Together with the known first inequality and symmetry, this proves full unimodality for \(d\le7\), including the newly covered five- and six-dimensional simplices.

## 1. The doubled Hall obstruction

Write \(C(F)=\bigcup_{v\in F}\sigma(v)\), equal to \(\sigma(F)\) by the vertex-induced hypothesis. Since \(F\) belongs to its carrier restriction, \(|C(F)|\ge|F|\). In particular this holds on every subset of any face. For \(G\) an interior face of size \(d-2\), call \(G\) admissible if each of the \(d\) elements of \(V\) can be assigned to a vertex whose carrier contains it, with at most two elements assigned to any vertex. The assignments need not use all vertices. For a set \(T\subseteq V\), let \(N_G(T)\) be the vertices of \(G\) whose carriers meet \(T\). The carrier of \(G\setminus N_G(T)\) avoids \(T\), so
\[
  |T|\le d-|G\setminus N_G(T)|=2+|N_G(T)|.
\]
For \(T\ne\varnothing\) the neighbor set is nonempty because \(G\) is interior. Applying Hall with two copies of each vertex, the sole way admissibility can fail is \(|T|=3\) and \(N_G(T)=\{v\}\). Equivalently, one vertex privately supplies three carrier elements. In that case \(S=V\setminus T\) has size \(d-3\) and \(A=G\setminus\{v\}\) is a facet of \(\Gamma_S=\sigma^{-1}(2^S)\): it has size \(d-3\) and its carrier lies in \(S\).

## 2. Squarefree ridge straightening removes that obstruction

Use independent variables \(a_{i,w}\) for \(i\in \sigma(w)\), and let \(\theta_i=\sum_{i\in\sigma(w)}a_{i,w}x_w\). For \(i\in S\), write \(\theta_i^S\) for the restriction to \(k[\Gamma_S]\). The \(S\)-by-facet matrix of coefficients is invertible for every facet of \(\Gamma_S\): every subset of the facet has carrier size at least its cardinality, so Hall gives a nonzero matching monomial in the determinant, and distinct matchings give distinct monomials. Each ridge \(B\) of \(\Gamma_S\), meaning a face of size \(|S|-1\), thus has a one-dimensional space of combinations \(\phi_B=\sum_{i\in S}c_i(B)\theta_i^S\) whose coefficients vanish on all vertices of \(B\). For every facet \(B+w\) containing \(B\) the coefficient of \(x_w\) in \(\phi_B\) is nonzero by that same facet invertibility.

The relation \(x_B\phi_B\) is a linear combination of the two squarefree facet monomials containing an interior ridge \(B\), with both coefficients nonzero. Its multiplier \(x_B\) has carrier \(S\). For a boundary ridge the carrier is \(S\setminus\{i\}\) for one \(i\): it is proper and has at least \(|B|=|S|-1\) elements. Choose \(\phi_B=\theta_i^S\), so \(x_B\phi_B\) is a nonzero multiple of the unique facet monomial containing \(B\). The ridge adjacency graph of the facets of a homology ball is connected, and the ball has a boundary ridge. Thus the \(x_B\phi_B\) span the vector space of squarefree facet monomials, by propagating from a boundary ridge along any spanning tree of the adjacency graph. This applies also at \(d=5\), where \(\Gamma_S\) is a homology \(1\)-ball. These homology-ball facts follow from the manifold link condition and the usual strong connectivity of a pure Cohen–Macaulay complex along ridges.

In particular express \(x_A\) as a linear combination of those relations in the face ring of \(\Gamma_S\). As \(\Gamma_S\) is induced, its ring embeds by the same vertex variables in \(k[\Gamma]\); thus the identity remains true for the truncated forms \(\theta_i^S\) there. In the quotient by the full \(\theta_i\), each \(\theta_i^S\) equals \(-(\theta_i-\theta_i^S)\). Multiplying the identity by \(x_v\) rewrites the class of \(x_G\) as a linear combination of terms
\[
  x_vx_wx_B,\qquad w\notin \Gamma_S,\quad B\in\Gamma_S,\quad i\in \sigma(w)\cap S
\]
where \(B\) is a ridge and \(c_i(B)\ne0\). In the boundary-ridge case this \(i\) is exactly the missing carrier element, so in either case \(C(B+w)\) contains \(S\). If \(w=v\), the term has a repeated variable; otherwise it is squarefree when nonzero. We address that one possible repetition explicitly below.

If \(w\ne v\) and the monomial survives the Stanley–Reisner ideal, \(G'=B+w+v\) is an interior face. The vertex \(v\) cannot privately supply three elements: the other carriers cover \(S\) and \(w\) supplies at least one of the three elements of \(T\). The vertex \(w\) cannot privately supply three since \(v\) covers \(T\) and \(B\) covers all but at most one element of \(S\). If \(u\in B\) privately supplied three, those three would be in \(S\). But then \(B\setminus\{u\}\), of size \(d-5\), would be carried by a subset of \(S\) of size \(d-6\), a contradiction. Hence \(G'\) is admissible.

If \(w=v\), the class is represented by \(M=x_v^2x_B\), with interior support \(B+v\). Define admissibility for this monomial by giving a vertex capacity twice its exponent, so \(v\) has capacity four and the vertices of \(B\) have capacity two. For a nonempty carrier subset \(R\), write \(N_B(R)\) for its neighbors in \(B\). If \(v\) does not meet \(R\), then \(R\subseteq S\), \(N_B(R)\ne\varnothing\) since the support is interior, and the face \(B\setminus N_B(R)\) is carried on \(S\setminus R\). Hence
\[
  |R|\le |S|-|B\setminus N_B(R)|=1+|N_B(R)|\le 2|N_B(R)|.
\]
If \(v\) meets \(R\), the analogous bound using all of \(V\) is
\[
  |R|\le d-|B\setminus N_B(R)|=4+|N_B(R)|\le 4+2|N_B(R)|.
\]
Hall with the given capacities applies to both kinds of subsets. Thus the repeated terms are admissible without further straightening.

## 3. Differential and characteristic transfer

The squarefree monomials of interior faces span the local face module by Larson–Stapledon Lemma 2.8, so §2 proves that the admissible monomials span \(L^{d-2}\). The perfect pairing \(B:L^s\times L^{d-s}\to K\) is their Lemma 2.6. For \(0\ne u\in L^2\), select an admissible monomial \(M\) with \(B(u,M)\ne0\). The Hall assignment gives a valid matrix \(I\) in their Corollary 3.3, meaning one \(1\) in each carrier row, only in allowed positions. The monomial \(x^I\) divides \(M^2\). The quotient has degree \(d-4\ge1\). Select one factor \(x_j\) of that quotient and let \(x^J=M^2/(x^I x_j)\), of degree \(d-5\). In characteristic two apply the cited differential identity to each monomial term of \(B(u,x^J\lambda u)\). Since \(x^I x^J=M^2/x_j\) has exactly one odd exponent, the only nonzero differential contribution comes from the summand with \(x_j\), giving
\[
   \partial^I B(u,x^J\lambda u)=B(u,M)^2\ne0.
\]
It follows that \(\lambda u\ne0\).

For characteristic zero, use the rectangular matrix indexed by every interior squarefree face of size \(2\) and of size \(d-3\), with entries \(B(\lambda x_E,x_F)\). Over each field these monomials span the relevant spaces. The matrix in characteristic two has rank \(\ell_2\) by injection. The entries lift over the localization of \(\mathbb Z[a_{i,w}]\) at the facet determinant denominators by Larson–Stapledon Remark 2.7 and the argument of their §4, with all such denominators nonzero mod \(2\); a nonzero maximal minor remains nonzero in characteristic zero. In the homology case the same pairing and identity apply by their Remarks 2.2 and 3.7. A homology ball or link over \(\mathbb F_2\) is one over \(\mathbb Q\) with the same boundary by universal coefficients (the free rank in each degree is forced, including the spherical top degree). Thus the characteristic-zero transfer uses actual local modules over both fields and a common orientation for the determinant construction reducing mod \(2\).

**Priority.** The pairing, differential square identity and rank transfer are Larson–Stapledon’s machinery, building on Papadakis–Petrotou and Karu–Xiao. Their published first map is distinct; the doubling obstruction and its squarefree ridge straightening are the new input. A targeted search for the second local Lefschetz inequality and for Athanasiadis’s question in dimensions five and six did not locate an intervening exact result.
