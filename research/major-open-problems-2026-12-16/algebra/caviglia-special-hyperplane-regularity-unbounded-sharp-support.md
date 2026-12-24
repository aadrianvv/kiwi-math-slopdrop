# Sharp support bounds for special linear sections of squarefree quadratic ideals

**Theorem 1.** Over every field, for every integer \(m\ge2\) there is a squarefree quadratic ideal \(I_m\), with \(S_m/I_m\) Cohen–Macaulay and \(I_m\) having a 2-linear resolution, and a linear form \(L_m\) such that
\[
                        \operatorname{reg}(I_m)=2,\qquad
                  \operatorname{reg}(I_m+(L_m))=m .
\]
Hop D. Nguyen already proved that no function of \(\operatorname{reg}(I)\) bounds \(\operatorname{reg}(I+(L))\) for arbitrary \(L\), answering **Caviglia's Problem 3.7** in the [Peeva–Stillman 2008 author version, p. 4](https://pi.math.cornell.edu/~irena/papers/finiteRes.pdf#page=4) and the [published 2009 article](https://doi.org/10.1216/JCA-2009-1-1-159). In [Nguyen, *Regularity bounds for complexes and their homology*, Remark 7.9](https://arxiv.org/pdf/1311.2572#page=22) a determinantal ideal of 2-minors of a concatenation matrix already has regularity two and its section \(x_{n+1}=0\) has ideal regularity \(n+1\). That construction is not a squarefree monomial ideal in its given presentation. We make **no new claim for the negative answer itself**: the contribution here is an explicit squarefree quadratic witness and the exact support-dependent theorem below for that class. Targeted searches did not locate the support-sensitive formula. There is no claim about generic, regular, or filter-regular sections.

**Theorem 2 (exact support-sensitive replacement).** Let \(I\) be a squarefree quadratic monomial ideal, \(L\ne0\) a linear form with \(m\) variables in its support, and \(r=\operatorname{reg}(S/I)\). Then
\[
                   \operatorname{reg}(S/(I,L))
                         \ \le\ r+\max(0,m-2).                          \tag{1}
\]
If the support is a clique of the Stanley–Reisner graph, the stronger upper bound \(r\) holds. The bound (1) is sharp for every \(r\ge1,\ m\ge1\). These are quotient regularities; for a nonzero proper homogeneous ideal the ideal regularity is the quotient regularity plus one.

## 1. The explicit witness

In \(S_m=k[x_1,\ldots,x_m,w_1,\ldots,w_m]\), take
\[
            I_m=(w_iw_j:i<j)+(x_iw_i:1\le i\le m),
            \qquad L_m=w_1+\cdots+w_m.
\]
Write \(X=\{x_1,\ldots,x_m\}\). The facets of its Stanley–Reisner complex are the simplex \(X\) and, for each \(i\), the simplex \((X\setminus\{x_i\})\cup\{w_i\}\). The central simplex followed by the other facets in any order is a shelling: a new facet intersects the preceding complex exactly in its full ridge \(X\setminus\{x_i\}\). In particular the complex is Cohen–Macaulay over every field. Every induced subcomplex is a base simplex with simplexes attached along individual simplex faces (possibly disjoint), so has zero reduced homology in positive degrees by Mayer–Vietoris. There is a nonedge, giving nonzero reduced \(H_0\) on two vertices. By Hochster's formula \(\operatorname{reg}(S_m/I_m)=1\), hence the quadratic ideal is 2-linear.

The squarefree ideal is the intersection of its facet primes. The linear form belongs to the central facet prime and to none of the peripheral facet primes. Therefore
\[
        I_m:L_m=\bigcap_i P_{(X\setminus\{x_i\})\cup\{w_i\}}
              = I_m+(x_1\cdots x_m),                                  \tag{2}
\]
since the only face covered by the central but no peripheral facet is the full face \(X\). Also \(I_m:(x_1\cdots x_m)=(w_1,\ldots,w_m)\). Applying multiplication by \(x_1\cdots x_m\), one has
\[
 0\longrightarrow k[x_1,\ldots,x_m] (-m)
       \longrightarrow S_m/I_m
       \longrightarrow S_m/(I_m+(x_1\cdots x_m))
       \longrightarrow0 .
\]
The two modules on the left have regularities \(m\) and 1, so the module on the right has regularity \(m-1\) by the usual two exact-sequence inequalities. Now apply the exact sequence
\[
 0\longrightarrow S_m/(I_m:L_m)(-1)
       \overset{\,L_m\,}{\longrightarrow} S_m/I_m
       \longrightarrow S_m/(I_m,L_m)
       \longrightarrow0 .
\]
Again the two left regularities are \(m\) and 1. The quotient on the right has regularity \(m-1\), proving Theorem 1 including \(m=2\). The formula (2) uses only coefficients 0 and 1, so there is no characteristic exception.

## 2. Upper bound with a fixed variable support

Let \(\Delta\) be the Stanley–Reisner complex of \(I\). It is flag: a vertex set is a face exactly when its pairs are faces. Put \(W=\operatorname{supp}(L)\). If \(I=0\) there is nothing to prove; hence \(r\ge1\). As the facet primes are coordinate primes, the condition \(L\notin P_F\) is exactly \(F\cap W\ne\varnothing\), regardless of the nonzero coefficients. It follows that \(I:L=I_\Gamma\), where
\[
       \Gamma=\bigcup_{w\in W} \operatorname{st}_{\Delta}(w)
\]
is the union of closed stars, \(\operatorname{st}_{\Delta}(w)=\{F:F\cup\{w\}\in\Delta\}\). The multiplication sequence gives \(\operatorname{reg}(S/(I,L))\le\max(r,\operatorname{reg} k[\Gamma])\). By [Hochster's formula](https://sites.lsa.umich.edu/hochster/wp-content/uploads/sites/1337/2026/03/Cohen-Macaulay-Rings-Combinatorics-and-Simplicial-Complexes.pdf), the latter regularity is the largest \(d+1\) for which a restriction of \(\Gamma\) to some vertex set has nonzero reduced \(d\)-homology over \(k\). Likewise every induced restriction of \(\Delta\) has zero reduced homology in degrees \(d\ge r\). (The formula follows by identifying the squarefree multigraded Koszul strands with the reduced simplicial cochains on the corresponding restriction; nonsquarefree strands are acyclic by toggling a positive-excess variable.)

For any vertex set \(U\), cover \(\Gamma|_U\) by the restrictions of the stars. A nonempty subfamily \(A\subseteq W\) has intersection
\[
             \bigcap_{w\in A}\operatorname{st}_{\Delta}(w)|_U
                   =\Delta|_{U\cap\bigcap_{w\in A}N[w]},               \tag{3}
\]
where \(N[w]\) is the closed neighborhood in the graph of \(\Delta\). This is exactly where flagness is used: a face in the common neighborhoods can be enlarged by each \(w\) separately.

If \(W\) contains two nonadjacent vertices \(v,w\), the vertex set \(U'\) on the right of (3) for \(A=W\) contains neither of them and is adjacent to both. The restriction \(\Delta|_{U'\cup\{v,w\}}\) is the suspension of \(\Delta|_{U'}\) (the two suspending vertices are not joined). Thus the full intersection of the cover has zero reduced homology in degrees \(d\ge r-1\), while all smaller intersections have vanishing in degrees \(d\ge r\).

The reduced-chain Čech complex now gives the bound. Explicitly, in horizontal degree \(a-1\) take the direct sum of augmented simplicial chain complexes of all \(a\)-fold intersections, with the alternating deletion maps. For each fixed simplex, including the empty simplex, the horizontal augmentation resolving the union is the augmented chain complex of a simplex on the nonempty set of indices containing it; hence it is exact. The total complex computes the union's reduced homology. Taking vertical homology first, an \(a\)-fold term of reduced degree \(d\) lies in total degree \(a-1+d\). For \(a<m\) a nonzero contribution has \(d\le r-1\), and for \(a=m\) it has \(d\le r-2\). Both give total degree at most \(r+m-3\) (the possible reduced degree \(-1\) of an empty geometric intersection causes no problem). Therefore \(\operatorname{reg} k[\Gamma]\le r+m-2\).

If \(W\) is a clique, apply (3) on \(U\cup W\). Every nonempty subfamily intersection is a nonempty cone: any one \(w\) from that subfamily is among the common closed neighbors and is joined to all of them. The same Čech complex, or the nerve lemma, makes \(\Gamma|_{U\cup W}\) acyclic in reduced homology, since the nerve is the full simplex. Now
\[
 \Delta|_{U\cup W}=\Delta|_U\ \cup\ \Gamma|_{U\cup W},
 \qquad
 \Delta|_U\ \cap\ \Gamma|_{U\cup W}=\Gamma|_U.
\]
All faces using a vertex of \(W\) lie in its star, which proves the union. Mayer–Vietoris forces \(\widetilde H_d(\Gamma|_U;k)=0\) for \(d\ge r\), because the neighboring terms \(\widetilde H_{d+1}(\Delta|_{U\cup W})\), \(\widetilde H_d(\Delta|_U)\), and \(\widetilde H_d(\Gamma|_{U\cup W})\) vanish. This proves \(\operatorname{reg} k[\Gamma]\le r\), including the singleton support case.

Sharpness for \(m\ge2\) at \(r=1\) is Theorem 1. Adjoin \(r-1\) disjoint variable pairs and their squarefree product relations to that example, leaving \(L_m\) unchanged. The rings before and after the linear section are tensor products, over \(k\), with a complete intersection of \(r-1\) disjoint quadrics; the tensor products of the minimal resolutions add \(r-1\) to both regularities. This attains \(r+m-2\). For \(m=1\), any squarefree quadratic example of regularity \(r\) extended by a free variable and cut by that variable attains \(r\).