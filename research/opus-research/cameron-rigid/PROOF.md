# Four questions of P. J. Cameron on weakly homogeneous structures and rigid Fraïssé classes

*AI-generated research draft (25 December 2026). Not peer reviewed, not formally verified.*

**Verdict: SOLVED** (four questions as worded below; the simplicity theorem uses a published-as-preprint criterion of Y. Li, see §4.1).

## 0. Questions and answers

[AH] P. J. Cameron, *Around homogeneity*, [arXiv:2602.22181](https://arxiv.org/abs/2602.22181) (v1, 25 Feb 2026).
[CL] P. J. Cameron, S. Lashkarighouchani, *A footnote to the KPT theorem in structural Ramsey theory*, [arXiv:2512.05684](https://arxiv.org/abs/2512.05684) (v1, 5 Dec 2025; also Electron. J. Combin. 33(3) (2026), P3.13, where the question below is repeated).

| Source, exact wording | Answer |
|---|---|
| [AH] **Question 10.2** (setting: $\mathcal C$ a Fraïssé class of rigid structures, $M$ its Fraïssé limit, $M$ has no reduct which is a total order): "Are there examples where Aut(M) is a simple group?" | **Yes**, in a finite relational language (Theorem 4) |
| [AH] **Question 10.3**: "In our first example, the tournament and AM-relation suffice to make the structures rigid; presumably this is not true in general. Find examples." | The same $M$ is an example (Theorem 3) |
| [CL] **§5(b)**, on the limit of (finite tournaments)⊙(finite C-relations): "does it have any properties related to amenability? **Is it simple?** What are its reducts?" | **Not simple** (Theorem 2). The other two parts are not treated |
| [AH] **Question 2.3**: "Is there a weakly homogeneous infinite structure M for which, for every k, there is an isomorphism between two k-element substructures which does not extend to an automorphism of M?" | **Yes**, for every $k\ge2$, with one ternary relation (Theorem 1); $k\le 1$ is impossible for trivial reasons |

*Rigid*: no non-trivial automorphism. *AM-relation*: a ternary relation which distinguishes one of its three arguments. *Weakly homogeneous*: if two finite induced substructures are isomorphic, then some isomorphism between them extends to an automorphism.

**Not claimed.** Nothing on amenability or on the reducts of these structures; nothing on [AH] Questions 10.1, 10.4; no classification. Theorem 4 depends on Li's theorem. Theorems 1–3 are self-contained.

---

## 1. Question 2.3

**Theorem 1.** Let $M=(\mathbb Q;\rho)$, where $\rho(x,y;z)$ holds iff $x,y,z$ are distinct, $x<z$ and $y<z$. Then $M$ is weakly homogeneous, and for every $k\ge2$ and every $k$-subset $S$ there is an automorphism of the induced substructure $S$ which does not extend to an automorphism of $M$.

*Proof.* $x<y$ iff $\exists w\,\rho(w,x;y)$ (for "⇒" take $w<x$). So $\operatorname{Aut}(M)=\operatorname{Aut}(\mathbb Q;<)$. Any two $k$-subsets are conjugate under this group, and the conjugating automorphism induces an isomorphism of $\rho$-substructures; so $M$ is weakly homogeneous. Let $S=\{s_1<\dots<s_k\}$ and let $\sigma$ swap $s_1,s_2$ and fix the other points. If $\rho(x,y;z)$ holds in $S$ then $z=s_j$ with $j\ge3$, and $\sigma$ preserves the set of points of $S$ below $s_j$. So $\sigma\in\operatorname{Aut}(S)$, but $\sigma$ does not preserve $<$. $\square$

(For $k=1$: weak homogeneity makes the unique isomorphism between two isomorphic one-point substructures extend. In [AH], just before the question, automorphisms of 2-sets are counted in the same way.)

---

## 2. The group in [CL] §5(b) is not simple

$M$ is the Fraïssé limit of the class of finite sets with a tournament and, independently, a C-relation, i.e. the structure of the leaves of a finite rooted binary tree. $M$ carries a (dense) binary tree: nodes are the joins $x\vee y$ of distinct leaves, the root direction is up, $\operatorname{Aut}(M)$ acts on it. Nodes above a leaf $a$ form a chain $\{a\vee x:x\ne a\}$, unbounded above. Since the tree is binary, if $a\vee x=a\vee d$ then $x=d$ or $x\vee d<a\vee x$.

**Theorem 2.** $N=\{g\in\operatorname{Aut}(M):$ there is a node $v$ such that $g$ fixes every node $\ge v\}$ is a normal subgroup of $\operatorname{Aut}(M)$ with $1\ne N\neq\operatorname{Aut}(M)$.

*Proof.* The nodes $\ge v$ form a chain, and any two nodes have a common upper bound; so $N$ is closed under products and inverses. If $g\in N$ fixes all nodes $\ge v$, then $qgq^{-1}$ fixes all nodes $\ge qv$.

*$N\ne\operatorname{Aut}(M)$.* Fix a leaf $a$, let $M\setminus\{a\}=\{m_1,m_2,\dots\}$. Build $g$ by back-and-forth with $g(a)=a$. At stage $n$ we have a finite partial isomorphism $f$; choose a new leaf $x_n$ with $a\vee x_n$ above $a\vee m_n$ and above all $a\vee d$, $d\in\operatorname{dom}f\cup\operatorname{ran}f$, and a leaf $y_n$ with $a\vee y_n>a\vee x_n$ which has the same arcs to $f(d)$ as $x_n$ has to $d$. Then $f\cup\{(x_n,y_n)\}$ is a partial isomorphism ($x_n$, $y_n$ are attached above everything). Continue with the usual steps making $g$ total and onto. Then $g(a\vee x_n)=a\vee y_n\ne a\vee x_n$ for all $n$. If $v=p\vee q$ is a node, then one of $a\vee p,a\vee q$ is $\ge v$, so $v\le a\vee m_n<a\vee x_n$ for some $n$, and $g$ does not fix all nodes $\ge v$.

*$N\ne1$.* Fix $a$, a node $v_0=a\vee b$, a node $w=a\vee z>v_0$, and distinct leaves $x_0,y_0$ with $a\vee x_0=a\vee y_0=w$ and $T(a,x_0)\Leftrightarrow T(a,y_0)$. Call a finite partial isomorphism $f$ *good* if $f(a)=a$ and for every $x\in\operatorname{dom}f\setminus a$: if $a\vee x\ge v_0$ then $a\vee f(x)=a\vee x$, and if $a\vee x<v_0$ then $a\vee f(x)<v_0$. Then $\{(a,a),(x_0,y_0)\}$ is good and the inverse of a good map is good. So it is enough to extend a good $f$ to a new $x$. If $a\vee x=a\vee d$ for some $d\in\operatorname{dom}f$, take any $y$ realising the $f$-image of the type of $x$ over $\operatorname{dom}f$: then $x\vee d<a\vee x$, so $a\vee y=a\vee f(d)$, and goodness for $d$ gives it for $x$. Otherwise $a\vee x$ is not a node of the finite tree spanned by $\operatorname{dom}f$, and $x$ is attached to this tree at $a\vee x$. If $u=a\vee x\ge v_0$, then $u$ lies in the image tree in the corresponding open segment of the chain above $a$ (nodes $\geq v_0$ of the form $a\vee d$ are fixed, those $<v_0$ stay $<v_0$), $u$ is not a node of the image tree, and we take a leaf $y$ with $a\vee y=u$ and the required arcs. If $a\vee x<v_0$, the corresponding segment contains nodes $<v_0$, and we choose $y$ with $a\vee y$ there. All this is possible because $M$ realises every one-point extension of a finite substructure (after adding a leaf $z'$ with $a\vee z'=u$, or with $a\vee z'=v_0$, to the finite set). The union $g$ of a chain of good maps fixes every node $a\vee x\ge v_0$, i.e. every node $\ge v_0$, and $g(x_0)=y_0$. So $1\ne g\in N$. $\square$

---

## 3. The structure $M$ and Question 10.3

A *cubic tree* is a finite tree all of whose vertices have degree 1 (leaves) or 3. A *D-structure* is a finite set $X$ with the quaternary relation $D(xy|zw)$ for which there is a cubic tree with leaf set $X$ such that $D(xy|zw)$ holds iff $x,y,z,w$ are distinct and the paths $xy$, $zw$ are disjoint. As is well known (Adeleke–Neumann; also used in Cameron's work on treelike objects) $D$ determines the tree $\operatorname{tree}(X)$, and restriction to $Y\subset X$ corresponds to the subtree spanned by $Y$ with vertices of degree 2 suppressed. (For $|X|=2$ the tree is one edge.) A one-point extension $X\cup z$ of a D-structure is given by the edge of $\operatorname{tree}(X)$ on which $z$ is attached; $z_1,z_2$ attached on the same edge may be attached at different points, so finite D-structures have strong amalgamation.

Let $\mathcal C$ be the class of finite sets $X$ with: a tournament $T$, a D-structure, and a ternary relation $R$ which chooses one point $c(S)\in S$ in each 3-subset $S$ (that is, $R(x;y,z)$ iff $x=c\{x,y,z\}$). The three are independent of each other. $T$ is regarded as a choice $c(S)$, the source, for 2-subsets $S$. So a structure in $\mathcal C$ is a D-structure with **an arbitrary choice function $c$ on the subsets of size 2 and 3**. $\mathcal C$ is a Fraïssé class in a finite relational language with strong amalgamation. Let $M$ be its limit and $G=\operatorname{Aut}(M)$; $M$ is homogeneous and ω-categorical.

**Lemma 3.1.** *Structures in $\mathcal C$ are rigid, and $M$ has no reduct which is a total order.*

*Proof.* Let $X\in\mathcal C$ have an automorphism $\alpha$ of prime order $p$. If $p=2$, $\alpha$ swaps two points and reverses an arc. If $p=3$, an orbit of size 3 is preserved but its chosen point is moved. If $p\ge5$ then $|X|\geq 5$ and $\alpha$ acts on $\operatorname{tree}(X)$; an automorphism of a finite tree fixes a vertex or an edge setwise, so $\alpha$, of odd order, fixes a vertex; it permutes the at most three neighbours of a fixed vertex, hence fixes them; so $\alpha=1$, a contradiction. A $G$-invariant total order is a tournament; $G$ is transitive on the arcs of $T$ by homogeneity, so the order would be $T$ or its reverse; but $T$ contains 3-cycles. $\square$

**Theorem 3 (Question 10.3).** *There is a 5-element substructure $X$ of $M$ and a permutation $\alpha$ of $X$ of order 5 which preserves the restriction to $X$ of every $G$-invariant relation of arity $\le3$. In particular no tournament and AM-relation (and no set of at most ternary relations) among the reducts of $M$ makes all finite subsets of $M$ rigid.*

*Proof.* Let $X=\mathbb Z_5$, $\alpha(x)=x+1$. $\alpha$ permutes the 2-subsets and the 3-subsets of $X$ in orbits of length 5, so there is a choice function $c$ on them commuting with $\alpha$. Take any D-structure on $X$. This is in $\mathcal C$, so it is a substructure of $M$ up to isomorphism. $D$ is empty on 3-subsets, so by homogeneity the $G$-orbit of a triple (with possible repetitions) is determined by $c$ on the subsets of its underlying set. Hence $\bar x$ and $\alpha\bar x$ are in the same $G$-orbit for every triple $\bar x$ from $X$. $\square$

---

## 4. Question 10.2: $\operatorname{Aut}(M)$ is simple

**Theorem 4.** *$G=\operatorname{Aut}(M)$ is a simple group. By Lemma 3.1, $M$ is the Fraïssé limit of a class of rigid structures in a finite relational language and has no total order as a reduct.*

### 4.1 Li's criterion

$N$ countable homogeneous structure in a relational language. $\bar a\equiv_B\bar a'$, "type over $B$": orbits of the pointwise stabiliser of the finite set $B$. A *stationary weak independence relation* (SWIR) is a relation $A\perp_BC$ between finite subsets with: **invariance**; **monotonicity** $A\perp_BCD\Rightarrow A\perp_BC,\ A\perp_{BC}D$, and $AD\perp_BC\Rightarrow A\perp_BC,\ D\perp_{AB}C$; **transitivity** (the converses: $A\perp_BC,\,A\perp_{BC}D\Rightarrow A\perp_BCD$; $A\perp_BC,\,D\perp_{AB}C\Rightarrow AD\perp_BC$); **existence**: every type over $B$ has realisations $\bar a,\bar a'$ with $\bar a\perp_BC$, $C\perp_B\bar a'$; **stationarity**: if $\bar a\equiv_B\bar a'$ and both $\bar a,\bar a'\perp_BC$, or both $C\perp_B\bar a,\bar a'$, then $\bar a\equiv_{BC}\bar a'$.
$k\in\operatorname{Aut}(N)$ *moves almost R-maximally* (*L-maximally*) if every type over every finite $X$ has a realisation $\bar a$ with $\bar a\perp_Xk(\bar a)$ (with $k(\bar a)\perp_X\bar a$).

> **Theorem (Y. Li, [arXiv:1911.08540](https://arxiv.org/abs/1911.08540), Thm 1.2).** If $N$ has a SWIR and $k,k^{-1}$ move both almost R-maximally and almost L-maximally, then every element of $\operatorname{Aut}(N)$ is a product of eight conjugates of $k$.

(It generalises Tent–Ziegler, *On the isometry group of the Urysohn space*. It is quoted again, from Li's thesis, as Fact 1.4 in Bernert–Sullivan–Winkel–Yang, [arXiv:2603.27890](https://arxiv.org/abs/2603.27890). I read the proof in 1911.08540; its last step refers to Tent–Ziegler, which I did not re-derive.)

The plan "find a SWIR on an expansion by constants and go back to $M$" is that of arXiv:2603.27890.

### 4.2 The tree of $M$

$M\cup\mathcal N$, where $\mathcal N$ is the set of *nodes* (medians of three distinct points of $M$), is the union of the trees $\operatorname{tree}(X)$, $X\subset M$ finite. $G$ acts on it. The points of $M$ are called *leaves*. For $u\ne v$ in $M\cup\mathcal N$ the *segment* $(u,v)\subset\mathcal N$ is a dense linear order without endpoints. An edge of $\operatorname{tree}(X)$ is identified with the segment between its ends. Removing a node $m$ splits the rest of the tree into three *cones at $m$*. If $m$ lies on a segment, the *hanging cone* at $m$ is the one which does not meet the segment. If $X\subset M$ is finite, $|X|\ge2$, $z\in M\setminus X$, then $z$ is attached to $\operatorname{tree}(X)$ at a node $\pi_X(z)$ inside an edge, and $z$ is in the hanging cone there.

**(E)** *Let $F\subset M$ be finite, $W$ a cone. For every prescription of $c(S\cup z)\in S\cup z$ for all $S\subset F$ with $|S|\in\{1,2\}$ there are infinitely many $z\in W\setminus F$ satisfying it.*
Proof. Enlarge $F$ so that $W$ is a cone at a vertex $m$ of $\operatorname{tree}(F)$. Attach a new point on the edge at $m$ which points into $W$; the prescribed $c$ is unconstrained. This is a one-point extension in $\mathcal C$, realised in $M$, infinitely often by strong amalgamation. $\square$

### 4.3 An element without finite orbits in every normal subgroup

Write $[g,h]=g^{-1}h^{-1}gh$. Fix $1\ne g\in G$. Let $\Phi$ be the set of nodes fixed by $g$ and $\bar\Phi$ the union of $\Phi$ and the set of leaves fixed by $g$. (Warning: if $g$ fixes both ends of a segment it need not fix the nodes between them.) A segment is *solid* if it is contained in $\Phi$, and *free* if it is disjoint from $\Phi$; a cone is *free* if it contains no node of $\Phi$ and no leaf fixed by $g$.

**Lemma 4.1.** *(i) If $s$ is a node or leaf, an end of a segment in which fixed nodes occur arbitrarily close to $s$, then $s\in\bar\Phi$. In particular the ends of a solid segment are in $\bar\Phi$, and if a segment is not solid, infinitely many of its nodes are not in $\Phi$.
(ii) Every cone contains a node outside $\Phi$, and for all prescriptions as in (E) infinitely many leaves with this prescription which are not fixed by $g$.
(iii) If $t$ is a node, $gt\ne t$, and $V$ is a cone at $t$ with $gt\notin V$, $t\notin gV$, then $V$ is free. At least one of the three cones at $t$ has this property.
(iv) Let $m\notin\Phi$ be a node and $W$ a cone at $m$. There is a free cone $U\subset W$ such that $(m,y)$ is free for all $y\in U$.*

*Proof.* (i) Let $r_0$ be a fixed node on the segment. $(r_0,s)\cap(r_0,gs)$ is an initial segment of $(r_0,s)$ containing all fixed nodes of $(r_0,s)$, so it is all of $(r_0,s)$. If $s$ is a leaf, this gives $gs=s$. If $s$ is a node and $gs\ne s$, then $s\in(r_0,gs)$; the same for $g^{-1}$ gives $s\in(r_0,g^{-1}s)$, so $gs\in(r_0,s)$, a contradiction. The last claim follows because the complement of $\Phi$ in a segment contains, with a node $r$, a neighbourhood of $r$.

(ii) Suppose all nodes of a cone $W$ at $m$ are fixed. Then $gm=m$ and all leaves in $W$ are fixed, by (i). Let $y$ be a leaf with $gy\ne y$; then $y\notin W$ and $gy\notin W$ (if $gy\in W$ then $g(gy)=gy$, $gy=y$). By (E) there is $w\in W$ with $c\{w,y\}=w$, $c\{w,gy\}=gy$. Apply $g$ to the first: $c\{w,gy\}=w$, a contradiction. If all leaves in $W$ were fixed, all nodes in $W$ would be fixed, since each of them is a median of three leaves in $W$. So there is a leaf $y_1\in W$ with $gy_1\ne y_1$. If $U\ni y_1$ is a cone at a node close enough to $y_1$, then $U\subset W$ and $U\cap gU=\emptyset$, and (E) in $U$ gives the claim.

(iii) $V$ is a component of the tree minus $t$, $gV$ a component of the tree minus $gt$. If $gt\notin V$ and $t\notin gV$ then $V\cap gV=\emptyset$, so $V$ is free. Two of the cones at $t$ do not contain $gt$, and at most one cone $V$ has $t\in gV$ (the cones $gV$ are the three cones at $gt$).

(iv) Take $y_0\in W$. By (i) there is $q_1\in(m,y_0)$ such that $(m,q_1)$ is free. Take nodes $t_1,t_2\in(m,q_1)$ with $t_1\in(m,t_2)$. *Claim: for $i=1$ or $i=2$ one of the two cones at $t_i$ not containing $m$ is free.* Such a cone $U$ is as required, since $(m,y)=(m,t_i]\cup(t_i,y)$ for $y\in U$. Suppose the claim is false. Let $i\in\{1,2\}$. If $gt_i$ were in the cone at $t_i$ containing $m$, then one of the other two cones would satisfy the condition in (iii). So one of these two contains $gt_i$; call it $P_i$ and the other one $Q_i$. Since $Q_i$ is not free, (iii) gives $t_i\in gQ_i$. Now:
 – $t_1\notin Q_2$ (it is on the side of $m$), so $gt_1\notin gQ_2\ni t_2$, hence $gt_2\in(t_2,gt_1)$.
 – $gt_2\in P_2$ and $t_1\notin P_2$, so $t_2\in(t_1,gt_2)$.
 – If $t_2\in Q_1$: since $gt_1\in P_1$, $t_1\in(gt_1,t_2)$. With $t_2\in(t_1,gt_2)$ this gives a segment on which $gt_1,t_1,t_2,gt_2$ lie in this order, contrary to $gt_2\in(t_2,gt_1)$.
 – If $t_2\in P_1$: $t_2\notin Q_1$, so $gt_2\notin gQ_1\ni t_1$, hence $gt_1\in(t_1,gt_2)$. So $t_2$ and $gt_1$ both lie on the segment $(t_1,gt_2)$, and $gt_2$ is not between them, again a contradiction. $\square$

**Lemma 4.2.** *There is $h\in G$ such that $[g,h]$ fixes no node.*

*Proof.* A finite partial isomorphism $f:A\to B$ of $M$, $|A|\ge2$, induces a bijection of vertices (including leaves) and edges $\operatorname{tree}(A)\to\operatorname{tree}(B)$, also written $f$. Call $f$ *good* if

 (N1) there is no node $u$ among the vertices of $\operatorname{tree}(A)$ such that $gu$ is a vertex of $\operatorname{tree}(A)$ and $f(gu)=g f(u)$;
 (N2) there is no vertex or leaf $u$ of $\operatorname{tree}(A)$ with $u\in\bar\Phi$ and $f(u)\in\bar\Phi$;
 (G) for each edge $e$ of $\operatorname{tree}(A)$: if $e$ is solid then $f(e)$ is free, and if $f(e)$ is solid then $e$ is free.

If $h$ is the union of a chain of good maps, then $[g,h]$ fixes no node: $g^{-1}h^{-1}gh(u)=u$ means $h(gu)=g h(u)$, and $u,gu$ are both vertices of $\operatorname{tree}(A)$ at some stage. Inverses of good maps are good. There is a good map with $|A|=2$: by (ii) and (iii) there is a free cone; take leaves $y_1,y_2$ in it with $c\{y_1,y_2\}=y_1$, and any $x_1,x_2$ with $c\{x_1,x_2\}=x_1$; the segment $(y_1,y_2)$ lies in the cone, so it is free. So it is enough to show: *a good $f:A\to B$ and $x\in M\setminus A$ have a good extension with domain $A\cup x$.*

Let $x$ be attached at $s=\pi_A(x)$ in the edge $e=(u,v)$. We choose the image $m\in f(e)=(u^*,v^*)$ of $s$. (N1) is kept if (N2) holds for $(s,m)$ and $m\notin g^{\pm1}(\text{vertices of }\operatorname{tree}(B))$: a violation concerns pairs $(u_1,v_1)$ and $(gu_1,gv_1)$, one of which is $(s,m)$; if they are equal, then $s,m\in\Phi$; if not, then $m\in g^{\pm1}(\text{vertices of }\operatorname{tree}(B))$. So for (N1) only finitely many $m$ are forbidden.
 1. *$e$ or $f(e)$ is solid.* Then the other one is free, any $m$ which is not forbidden is suitable for (N2), and (G) holds for the two parts of $e$.
 2. *Neither $e$ nor $f(e)$ is solid, $s\notin\Phi$.* By (i) choose $m\in f(e)\setminus\Phi$, not forbidden. By (i) no part of $e$ or $f(e)$ is solid, since $s,m\notin\bar\Phi$.
 3. *Neither is solid, $s\in\Phi$.* At most one of the parts $(u,s),(s,v)$ is solid. If none is, choose $m$ as in 2; then the parts of $f(e)$ are not solid. If, say, $(u,s)$ is solid, then $u\in\bar\Phi$ by (i), so $u^*\notin\bar\Phi$ by (N2), so by (i) some segment $(u^*,q)$ is free. Choose $m\in(u^*,q)\cap f(e)$, not forbidden. Then $(u^*,m)$ is free, $m\notin\Phi$, and $(m,v^*)$ is not solid.

Now choose $y$ in the hanging cone $W$ at $m$ with the right values of $c$ and not fixed by $g$. Then (N2) holds for $(x,y)$, and $(m,y)$ is not solid by (i). If $(s,x)$ is not solid, nothing more is needed for (G), and $y$ exists by (ii). If $(s,x)$ is solid, then $s\in\Phi$, so $m\notin\Phi$ by (N2), and by (iv) and (E) we can choose $y$ in a free cone such that $(m,y)$ is free. $\square$

**Lemma 4.3.** *Every non-trivial normal subgroup $K$ of $G$ contains an element $g$ such that all orbits of $\langle g\rangle$ on leaves and on nodes are infinite.*

*Proof.* By Lemma 4.2, $K$ contains $g_1$ without fixed nodes. It has at most two fixed leaves, as the median of three fixed leaves would be fixed. We build $h$ such that $k=[g_1,h]$ is as required. For a finite partial isomorphism $f:A\to B$ let $\Pi(f)$ be the set of pairs $(u,f(u))$, $u$ a leaf in $A$ or a vertex of $\operatorname{tree}(A)$. Two pairs $(u,v),(u',v')$ (possibly equal) are V-linked if $v'=g_1^{\pm1}v$, and U-linked if $u'=g_1^{\pm1}u$. Build $h$ by back-and-forth such that at the moment when a pair $(u,v)$ is added, it is not V-linked to itself or an earlier pair, or it is not U-linked to itself or an earlier pair. This is possible: in a "forth" step for $x$, attached at $s$ in $e$, choose $m\in f(e)$ outside $g_1^{\pm1}(\text{vertices of }\operatorname{tree}(B))$, and then $y$ in the hanging cone at $m$ with the right $c$, outside $g_1^{\pm1}(B)$ and not fixed by $g_1$; there are infinitely many candidates, and $g_1m\neq m$ holds automatically. So the new pairs $(s,m),(x,y)$ have no V-links (nodes and leaves are never linked). "Back" steps are symmetric and give pairs without U-links. The first two leaf pairs are chosen in the same way.
Suppose $k^n(u)=u$ with $n\ge1$. Put $u_0=u$, $v_{2i}=h(u_{2i})$, $v_{2i+1}=g_1v_{2i}$, $u_{2i+1}=h^{-1}(v_{2i+1})$, $u_{2i+2}=g_1^{-1}u_{2i+1}$; then $u_{2n}=u_0$. So $(u_j,v_j)$, $j\in\mathbb Z/2n$, is a cyclic sequence of pairs of $h$ in which each term is V-linked to one neighbour and U-linked to the other. The term which was added last to $h$ is V-linked and U-linked to itself or earlier pairs, a contradiction. $\square$

### 4.4 A SWIR after naming two points

Fix leaves $a\ne a'$. Let $N=(M,a,a')$; $\operatorname{Aut}(N)=G_{aa'}$ (pointwise stabiliser). ($N$ is a homogeneous relational structure: replace the constants by unary predicates and add the finitely many relations obtained by substituting $a,a'$ in $T,D,R$.) For finite $B$ put $B^+=B\cup\{a,a'\}$. On each edge of $\operatorname{tree}(B^+)$ use the order in which nodes closer to $a'$ are larger; the lower end of the edge is its *bottom*, the upper end its *top*. If $B\subset B_1$ this is compatible with passing to $\operatorname{tree}(B_1^+)$, which subdivides edges and adds new ones. Put $c(\{x\})=x$.

**Definition.** $A\perp_BC$ iff
 1. $A\cap C\subset B^+$;
 2. if $x\in A\setminus B^+$, $y\in C\setminus B^+$ are attached to $\operatorname{tree}(B^+)$ on the same edge, then $\pi_{B^+}(x)<\pi_{B^+}(y)$;
 3. $c(S)=c(S\cap(A\cup B^+))$ for every $S\subset A\cup B^+\cup C$, $|S|\in\{2,3\}$, which meets $A\setminus B^+$ and $C\setminus B^+$.

**Lemma 4.4.** *$\perp$ is a SWIR on $N$.*

*Proof.* Invariance holds because $G_{aa'}$ preserves the trees, the orders and $c$.

*First equivalence:* $A\perp_BCD\iff A\perp_BC$ and $A\perp_{BC}D$. Condition 1 is immediate. Assume now $A\perp_BC$ (it is part of both sides). Then $A\setminus B^+=A\setminus(BC)^+$. *Condition 2.* Let $x\in A\setminus B^+$ be attached on the edge $f$ of $\operatorname{tree}(B^+)$. All elements of $C\setminus B^+$ attached on $f$ are attached above $x$, so $x$ is attached to $\operatorname{tree}((BC)^+)$ at the same node, in the lowest part $f_0$ into which $f$ is subdivided. Let $y\in D\setminus (BC)^+$. If $y$ is attached to $\operatorname{tree}((BC)^+)$ in $f_0$, then $\pi_{B^+}(y)=\pi_{(BC)^+}(y)$ and the conditions for $(x,y)$ over $B$ and over $BC$ are the same. Otherwise there is no condition for $(x,y)$ over $BC$; over $B$, either $y$ is not attached on $f$, or $\pi_{B^+}(y)$ lies in a higher part of $f$ or is a node $\pi_{B^+}(y')$ with $y'\in C$, hence is above $\pi_{B^+}(x)$. *Condition 3.* Assume it for $A\perp_BCD$. If $S\subset A(BC)^+D$ meets $A\setminus B^+$ and $D\setminus (BC)^+$, then $c(S)=c(S\cap AB^+)$, and also $c(S\cap A(BC)^+)=c(S\cap AB^+)$ (the two sets are equal or the first one meets $C\setminus B^+$). So $c(S)=c(S\cap A(BC)^+)$. Conversely assume it for $A\perp_BC$ and $A\perp_{BC}D$, and let $S$ meet $A\setminus B^+$ and $(C\cup D)\setminus B^+$. If $S\subset A(BC)^+$ use $A\perp_BC$. If not, $c(S)=c(S\cap A(BC)^+)$, and this is $c(S\cap AB^+)$ by $A\perp_BC$ or because the sets are equal.

*Second equivalence:* $AD\perp_BC\iff A\perp_BC$ and $D\perp_{AB}C$. Condition 1 is immediate. Assume $A\perp_BC$. Let $y\in C\setminus B^+$ be attached on the edge $f$ of $\operatorname{tree}(B^+)$. It is above all elements of $A$ attached on $f$, so it is attached to $\operatorname{tree}((AB)^+)$ at the same node, in the highest part $f^1$ of $f$. For $d\in D\setminus(AB)^+$ attached in $f^1$ the conditions over $B$ and over $AB$ are the same; for other $d$ attached (over $B$) on $f$, $\pi_{B^+}(d)$ is in a lower part or at a node where an element of $A$ is attached, hence below $\pi_{B^+}(y)$. Condition 3 for $D\perp_{AB}C$ says $c(S)=c(S\cap ADB^+)$ for the sets $S$ meeting $D\setminus (AB)^+$ and $C\setminus B^+$; this is what $AD\perp_BC$ says for these $S$. For $S\subset (AB)^+C$ it is what $A\perp_BC$ says.

*Existence and stationarity.* Let $\bar x$ be a tuple; we may assume that its entries are not in $B^+$. Given $C$ and the type of $\bar x$ over $B^+$, a structure on $\bar xB^+C$ with $\bar x\perp_BC$ exists in $\mathcal C$: on each edge of $\operatorname{tree}(B^+)$ attach the nodes belonging to $\bar x$, with everything hanging there, below those belonging to $C$, and define the new values of $c$ by 3 (the value lies in $S$). It is unique: 2 determines the tree and 3 determines $c$. Homogeneity of $M$ gives existence and stationarity. The other side ($C\perp_B\bar x$) is the same with "above" instead of "below", and $c(S)=c(S\cap CB^+)$. $\square$

### 4.5 The main step

Let $K\ne1$ be normal in $G$, $g\in K$ as in Lemma 4.3, $a\ne a'$ any two leaves, $A_0=\{a,a',ga,ga'\}$, and $\mathcal P$ the set of finite partial isomorphisms of $M$ which extend $\operatorname{id}_{A_0}$. If $h\in G$ extends $\operatorname{id}_{A_0}$, then $k=[g,h]$ fixes $a,a'$, so $k\in K\cap G_{aa'}$.

**Lemma 4.5.** *Let $f\in\mathcal P$, $X\ni a,a'$ finite, $p$ a type over $X$ of tuples of distinct elements outside $X$. There are $f_1\in\mathcal P$ extending $f$ and a realisation $\bar x$ of $p$ such that for every $h\in G$ extending $f_1$ the element $k=[g,h]$ satisfies $\bar x\perp_X kX\cup k\bar x$. Similarly one can get $kX\cup k\bar x\perp_X\bar x$.*

*Proof.* Extend $f$ to $f:A\to B$ with $X\cup gX\subset A$ and $f(X)\cup g f(X)\subset B$. So $k$ is determined on $X$: $gkX=f^{-1}(g f(X))\subset A$.

*Germs.* A *germ* at a leaf or node $s$ is a direction at $s$ (one at a leaf, three at a node). If $s$ is a leaf in $A$ or a vertex of $\operatorname{tree}(A)$, each germ $\gamma$ at $s$ is given by an edge $E(\gamma)$ of $\operatorname{tree}(A)$; similarly for $B$; and $f$ maps germs to germs. "Close to $\gamma$" means: in $E(\gamma)$, close to $s$. Let $e_1,\dots,e_r$ be the edges of $\operatorname{tree}(X)$ on which entries of realisations $\bar x$ of $p$ are attached, $\bar x=\bar x_1\cdots\bar x_r$ accordingly. Consider first the statement $\bar x\perp_X kX\cup k\bar x$. Let $s_j$ be the bottom of $e_j$ and $\gamma_j$ the germ of $e_j$ at $s_j$. Put $\delta_j=f^{-1}(g f(\gamma_j))$, a germ at the point $f^{-1}(g f(s_j))$; here $f(s_j)$, $g f(s_j)$ are leaves in $B$ or vertices of $\operatorname{tree}(B)$ because $f(X),gf(X)\subset B$. The $\gamma_j$ are distinct, and so are the $\delta_j$. The edges $E(\gamma_j)$ are distinct (they are the lowest parts of the different $e_j$).

*Step 1.* Choose segments $C_j\subset E(\delta_j)$ (non-empty, open); if $E(\delta_i)=E(\delta_j)$, $i\ne j$, then $\delta_i,\delta_j$ are the two ends of this edge and we choose $C_i$, $C_j$ disjoint, each nearer to its own end.

*Step 2.* Choose segments $J_j\subset E(\gamma_j)$ so close to $\gamma_j$ that (a) if $C_i\subset E(\gamma_j)$, then $J_j$ lies strictly between $s_j$ and $C_i$; (b) $gJ_j\subset E(g\gamma_j)$, and if $C_i\subset E(g\gamma_j)$, then $gJ_j$ lies strictly between $gs_j$ and $C_i$. ($gs_j$ is a leaf in $A$ or a vertex of $\operatorname{tree}(A)$ because $gX\subset A$.)

*Step 3.* Choose a realisation $\bar x$ of $p$ such that $\bar x_j$ is attached to $\operatorname{tree}(X)$, equivalently to $\operatorname{tree}(A)$, inside $J_j$; $c(S)=c(S\cap(\bar x\cup X))$ for all $S\subset\bar x\cup X\cup kX$ which meet $\bar x$ and $kX\setminus X$; $\bar x\cap(A\cup g^{-1}A)=\emptyset$; $\bar x\cap g\bar x=\emptyset$. This is possible: the type $p$ only fixes the order of the attaching nodes on $e_j$, what hangs there, and $c$ on subsets of $\bar x\cup X$. Choose the entries one after another by (E); each has infinitely many candidates, $g$ fixes no leaf, and we avoid $A\cup g^{-1}A$ and $g^{\pm1}$ of earlier entries.

*Step 4.* Choose segments $C_j'\subset C_j$ which contain no vertex of $\operatorname{tree}(A\cup\bar x\cup g\bar x)$.

*Step 5.* Write $i\to j$ if $f(\gamma_i)=g f(\gamma_j)$. This is a partial injective function on $\{1,\dots,r\}$. It has no cycles: a cycle of length $d\ge1$ gives $f(\gamma_i)=g^df(\gamma_i)$, so $g^d$ fixes the leaf or node $f(s_i)$, contrary to the choice of $g$. So we can choose segments $J_i'\subset E(f(\gamma_i))$ one after another, $J'_j$ before $J'_i$ if $i\to j$, such that $J_i'$ is close to $f(\gamma_i)$, $gJ_i'$ lies in $E(gf(\gamma_i))$ and is close to $gf(\gamma_i)$ ("close" meaning: in the nearer half with respect to a node fixed in advance on each edge of $\operatorname{tree}(B)$), and if $i\to j$, then $J_i'$ lies strictly between $f(s_i)$ and $gJ_j'$.

*Step 6.* Choose $\bar z$ such that $f\cup(\bar x\mapsto\bar z)$ is a partial isomorphism, $\bar z_j$ is attached to $\operatorname{tree}(B)$ inside $J_j'$, $\bar z\cap(B\cup g^{-1}B)=\emptyset$, $\bar z\cap g\bar z=\emptyset$. This is possible as in Step 3, because $J_j$ contains no vertex of $\operatorname{tree}(A)$. Then $g\bar z\cap(B\cup\bar z)=\emptyset$, and $g\bar z_j$ is attached to $\operatorname{tree}(B)$ inside $gJ_j'$.

*Step 7.* Now we choose $\bar w=\bar w_1\cdots\bar w_r$ with $\bar w_j$ attached to $\operatorname{tree}(A)$ inside $C_j'$ such that
$$f_1=f\cup(\bar x\mapsto\bar z)\cup(\bar w\mapsto g\bar z)$$
is a partial isomorphism and, in addition, $\bar w\cap(A\cup\bar x\cup g\bar x)=\emptyset$ and
$$c(S)=c(S\cap g(X\cup\bar x))\quad\text{for all }S\subset gX\cup gkX\cup g\bar x\cup\bar w\text{ meeting both }g\bar x\text{ and }\bar w.\tag{1}$$
Tree: on each edge $E$ of $\operatorname{tree}(A)$ the groups $\bar x_i$ (at $J_i$) and $\bar w_j$ (at $C'_j$) occur in the same order as the groups $\bar z_i$ (at $J_i'$), $g\bar z_j$ (at $gJ_j'$) on $f(E)$. Indeed $J_i\subset E$ iff $E(\gamma_i)=E$ iff $J_i'\subset f(E)$, and $C_j'\subset E$ iff $E(\delta_j)=E$ iff $gJ'_j\subset f(E)$. There is at most one such $i$. For $J_i$ versus $C_j$: if $\delta_j=\gamma_i$, then $i\to j$, and $J_i$ is nearer to $s_i$ than $C_j$ by (a) and $J_i'$ is nearer to $f(s_i)$ than $gJ_j'$ by Step 5; if $\delta_j$ is the other end of $E$, then the same holds by (a) and by the choice of halves. For $C_i$ versus $C_j$ use Step 1 and the choice of halves. So the tree of $f_1$ is as it should be if inside $C_j'$ we attach a copy of what $g\bar z$ has inside $gJ_j'$. The values of $c$ needed for $f_1$ concern sets $S\subset A\cup\bar x\cup\bar w$. The sets in (1) are not of this form, because $g\bar x\cap(A\cup\bar x\cup\bar w)=\emptyset$ (Step 3). So the requirements on $c$ do not conflict. The tree over $A\cup\bar x\cup g\bar x$ is determined because $C_j'$ contains no vertex of it. So by (E), choosing entries one after another, $\bar w$ exists.

*Step 8.* Let $h\in G$ extend $f_1$, $k=[g,h]$. Then $k\bar x=g^{-1}h^{-1}g\bar z=g^{-1}\bar w$. We show $g\bar x\perp_{gX}gkX\cup\bar w$ in $(M,ga,ga')$; applying $g^{-1}$ we get the claim. Condition 1: $g\bar x\cap(A\cup\bar w)=\emptyset$ and $gkX\subset A$. Condition 3: for $S$ meeting $\bar w$ it is (1); for $S\cap\bar w=\emptyset$ it is the $g$-image of the condition on $c$ in Step 3. Condition 2: $g\bar x_j$ is attached to $\operatorname{tree}(gX)$ on $ge_j$ inside $gJ_j$, which by Step 2(b) lies in $E(g\gamma_j)$, the lowest part of $ge_j$ in the subdivision given by $\operatorname{tree}(A)$. An element of $gkX\setminus gX\subset A$ is attached to $\operatorname{tree}(gX)$ at a vertex of $\operatorname{tree}(A)$; if this is on $ge_j$, it is above $gJ_j$. An entry of $\bar w_i$ is attached to $\operatorname{tree}(A)$ inside $C_i$, which lies in an edge $E$ of $\operatorname{tree}(A)$. If $E$ is not contained in $\operatorname{tree}(gX)$, the entry is attached to $\operatorname{tree}(gX)$ at a vertex of $\operatorname{tree}(A)$, and this is above $gJ_j$ if it is on $ge_j$. If $E\subset ge_j$ and $E\ne E(g\gamma_j)$, then $C_i$ is above $gJ_j$. If $E=E(g\gamma_j)$, then $C_i$ is above $gJ_j$ by (b).

*The other statement* is proved in the same way with the following changes: $s_j$ is the *top* of $e_j$, $\gamma_j$ the germ there (so "highest part" replaces "lowest part" and Step 8 gives that $g\bar x$ is attached above $gkX\cup\bar w$); in Step 3 the condition is $c(S)=c(S\setminus\bar x)$ for $S\subset \bar x\cup X\cup kX$ meeting $\bar x$ and $kX\setminus X$, and in Step 7 it is $c(S)=c(S\setminus g\bar x)$ for the sets in (1); here $S\setminus g\bar x\subset A\cup\bar w$, so this prescribes $c(S)$ from values determined by $f_1$. $\square$

**Lemma 4.6.** *$G_{aa'}\subset K$.*

*Proof.* We construct $h$ as the union of a chain in $\mathcal P$. There are countably many pairs $(X,p)$. By Lemma 4.5 we can achieve that $k=[g,h]$ satisfies both statements of 4.5 for all $(X,p)$. A type over $B$ in $N$ determines the type over $X=B^+$. For a tuple $\bar x'$ whose set of entries is $\bar x\cup X_0$, $X_0\subset X$, $\bar x\cap X=\emptyset$: $\bar x\perp_X kX\cup k\bar x$ implies $\bar x\perp_Xk\bar x'$ (monotonicity), and this is the same as $\bar x'\perp_Xk\bar x'$, by the definition of $\perp$. So $k$ moves almost R-maximally in $N$, and likewise almost L-maximally.
For $k^{-1}$ note
$$k^{-1}=h^{-1}g^{-1}hg=g^{-1}\,[g^{-1},h]\,g .$$
$h$ extends $\operatorname{id}$ on $A_0=\{ga,ga',g^{-1}(ga),g^{-1}(ga')\}$, and all orbits of $\langle g^{-1}\rangle$ are infinite. So Lemma 4.5 also applies to $g^{-1}$ and the pair $ga,ga'$ in place of $g$ and $a,a'$, with the same $\mathcal P$, and we can interleave: $[g^{-1},h]$ satisfies both statements for all $(X,p)$ with $ga,ga'\in X$, in $(M,ga,ga')$. Applying $g^{-1}:(M,ga,ga')\to(M,a,a')$ we get that $k^{-1}$ moves almost R- and L-maximally in $N$.
By Li's theorem and Lemma 4.4, every element of $G_{aa'}=\operatorname{Aut}(N)$ is a product of conjugates of $k\in K$. $\square$

### 4.6 End of the proof

$a,a'$ were arbitrary, so $K$ contains $G_{xy}$ for all $x\ne y$ in $M$. Let $q\in G$, $a\ne a'$, $c\{a,a'\}=a$, $(e,e')=(qa,qa')$. Choose $b,b'$ with $c\{b,b'\}=b$, $\{b,b'\}\cap\{a,a',e,e'\}=\emptyset$. *There is $l\in K$ with $l(a)=b$, $l(a')=b'$:* let $F=\{a,a',b,b'\}$, let $W$ be a cone at a node inside an edge of $\operatorname{tree}(F)$ which contains no element of $F$, and by (E) choose $x\in W$, then $y\in W$, with $c(S\cup x)=x$ for $S\subset F$, and $c(S\cup y)=y$ for $S\subset F\cup x$, $|S|\in\{1,2\}$. Then $D(aa'|xy)$ and $D(bb'|xy)$ hold, and $a,a',x,y\mapsto b,b',x,y$ is an isomorphism. It extends to an element of $G_{xy}\subset K$. In the same way there is $l'\in K$ mapping $(b,b')$ to $(e,e')$. Then $(l'l)^{-1}q\in G_{aa'}\subset K$, so $q\in K$. Hence $K=G$. $\square$

---

## 5. Checks

`check.py` (this folder; Python standard library, about 2 minutes). It tests small cases only; it does not test the back-and-forth arguments of 4.3 and 4.5.

```
$ python3 -I check.py
1 ok: swapping the two least points preserves rho on k-sets, k=2..6
2 ok: 715 structures, all rigid
3 ok: (T,c) on Z_5 has 5 automorphisms; with any of the 15 D-relations it has 1
4 ok: tree part on 60000 random configurations (33322 / 33432 with the independence true), choice part on 6000
5 ok: claim in Lemma 4.1(iv) on 40000 configurations
```

The two counts in line 4 vary slightly from run to run. Item 4 tests the two equivalences in Lemma 4.4. Item 5 tests the combinatorial claim about two nodes $t_1,t_2$ and their images on random finite trees.

## 6. Literature

Searched on 25 December 2026: the arXiv listing of both sources, papers citing them in OpenAlex (one other paper, arXiv:2610.25022, by its title on B-groups, not opened), general web search, web search restricted to hexagonmath.org and zenodo.org. No answer to any of the four questions was found. Related: Droste–Holland–Macpherson on normal subgroups of automorphism groups of semilinear orders (groups like that of Theorem 2 without the tournament); Calderoni–Kwiatkowska–Tent [arXiv:1908.05249](https://arxiv.org/abs/1908.05249) (simplicity for tournament expansions of free amalgamation structures; those structures are not rigid); arXiv:2603.27890 (SWIR expansions). None of them treats rigid classes without an order, as far as I could see.

## Remarks added after the review

An independent AI referee rederived every step by hand and found **all four claims correct, with no gap**
([report](../cameron-rigid-review/REPORT.md)); its suggested repairs are wording only. Not human peer review. The
edits below have not been carried out in the text above.

1. **Q10.2 need not be conditional on Li.** The referee read arXiv:1911.08540: Theorem 1.2 needs a countable
   homogeneous structure with a non-local stationary weak independence relation, and g, g⁻¹ each moving almost
   R- and L-maximally; free amalgamation and symmetry are not assumed; all hypotheses hold for (M, a, a′). It
   checked Li's proof line by line and wrote out the final step that Li defers to Tent–Ziegler. Drop the
   reservation by including that four-step argument.
2. **Q10.3:** correct; the example covers every choice of tournament and AM-relation reduct at once.
   **[CL] §5(b):** correct; the subgroup is closed, normal, proper and nontrivial. **Q2.3:** correct for every
   k ≥ 2; k = 1 is impossible, so say so in the verdict line.
3. **The three steps the author doubted hold.** Lemma 4.5: the order of choices is not circular; acyclicity follows
   from g having no finite orbits; condition (1) never prescribes a set twice. Lemmas 4.1 and 4.2: the old error
   is gone everywhere; (N1), (N2) and (G) are maintained in all cases.
4. **Weight of the claims.** The simplicity result is the substantial new one; Q10.3 and Q2.3 are short
   observations; §5(b) is a routine transfer of a known idea about trees.
5. **To add.** Cite arXiv:2310.07614 (Rado meet-tree), the closest earlier result combining trees with a second
   structure; rename the overloaded N; say that the 715 structures are a random sample.
6. **Computation by the referee** (own script): no permutation of order 5 or 7 preserves a cubic tree with 5–7
   leaves; all 36 rotation-invariant (T, R) on ℤ₅ have automorphism group C₅, trivial once any D-structure is
   added; the tree part of the independence axioms holds on small cases; Q2.3 for k ≤ 7.
7. **Not reached:** Droste–Holland–Macpherson, Li's thesis, Lashkarighouchani's 2025 St Andrews thesis (the
   likeliest place for an overlooked remark on §5(b)); Cameron's problem page did not respond. The back-and-forth
   lemmas were verified by hand only.
