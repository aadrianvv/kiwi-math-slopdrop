# Thomas's conjecture for stable homogeneous structures

*AI-generated research draft (22 December 2026). Not peer reviewed, not formally verified.*

## 0. Question, verdict, theorem

**Source question.** S. Thomas, *Reducts of the random graph*, J. Symbolic Logic 56 (1991) 176–181
([link](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/reducts-of-the-random-graph/CACCC61310D1164F82FC166F55D3EE42)):
does every countable homogeneous structure in a finite relational language have only finitely many reducts up to first-order
interdefinability? Equivalently, does its automorphism group have only finitely many closed supergroups in the full symmetric group?

**Verdict on the full conjecture: NOT SOLVED.** The stable case is proved here:

> **Theorem A.** Every countable stable structure that is homogeneous in a finite relational language has only finitely many reducts up to
> first-order interdefinability.

More generally:

> **Theorem A′.** Every countable ω-categorical ω-stable structure with a first-order interpretation in $(\mathbb Q;<)$ has only finitely many reducts
> up to first-order interdefinability. In particular this holds for every structure with a first-order interpretation in $(\mathbb N;=)$.

These answer positively two questions asked by Bodirsky and Bodor
([arXiv:1810.05657](https://arxiv.org/abs/1810.05657), §10): "Do ω-stable homogeneous structures with finite relational signature in general
satisfy Thomas' conjecture", and "Do the structures in $K_=$ satisfy Thomas' conjecture?", where $K_=$ is the class of structures interpretable over
$(\mathbb N;=)$.

**What was known.** Bodor ([arXiv:2011.08793](https://arxiv.org/abs/2011.08793)) proved the conjecture for ω-categorical *monadically* stable
structures, extending Bodirsky–Bodor; a 2025 preprint ([arXiv:2507.16985](https://arxiv.org/abs/2507.16985)) treats a class $\mathcal S$ whose stable members are
exactly the monadically stable ones. Simon ([arXiv:1807.07102](https://arxiv.org/abs/1807.07102)) treats primitive NIP structures of rank 1. The graph
"same row or same column" on $\mathbb N^2$, and the Johnson graphs on $[\mathbb N]^k$ with constants or finite covers, are stable but not monadically stable.
I found no published proof of Theorem A or A′. I did not have the full text of Lachlan's survey *Stable finitely homogeneous structures* (1996).

**Not claimed.** Nothing is claimed for unstable structures, no reducts are counted or listed, and no bound on their number is given.

### Cited facts

* **(C1)** (Lachlan) A stable structure homogeneous in a finite relational language is interpretable in $(\mathbb Q;<)$. Moreover, for a countable ω-categorical structure:
  "stable and interpretable in $(\mathbb Q;<)$" is equivalent to membership in **Lachlan's class** $\mathfrak D$: ω-categorical, ω-stable, and every strictly
  minimal structure interpretable in it with parameters is bidefinable with a pure set. Source: Bodirsky–Bodor–Marimon, *Taking model-complete cores*
  ([arXiv:2512.21278](https://arxiv.org/abs/2512.21278)), Theorem 5.2, based on Lachlan, APAL 34 (1987) 245–273 (for the first sentence also Lachlan, Israel J. Math. 49 (1984) 69–153).
  Here *strictly minimal* means strongly minimal with primitive automorphism group.
* **(C2)** (Cherlin–Harrington–Lachlan, *ℵ₀-categorical, ℵ₀-stable structures*, APAL 28 (1985) 103–135) An ω-categorical ω-stable structure has finite Morley rank, hence
  finite U-rank, and is one-based.
* Standard stability theory: forking symmetry and transitivity, Lascar's equality $U(ab/C)=U(a/bC)+U(b/C)$ for finite ranks, canonical bases.
* The finite product Ramsey theorem, and elementary facts on Polish groups (a continuous surjective homomorphism of Polish groups is open).

Conventions. For $\mathcal N\in\mathfrak D$ we work with $\mathcal N^{eq}$; "set" means a subset of finitely many sorts. We write
$N=\operatorname{Aut}(\mathcal N)$, $N_{(B)}$ for the pointwise stabiliser of $B$, and $N|_S$ for the group induced on an invariant set $S$. For finite $B$, $x\in\operatorname{acl}(B)$
(resp. $\operatorname{dcl}(B)$) iff the $N_{(B)}$-orbit of $x$ is finite (resp. $\{x\}$), by ω-categoricity. For infinite $B$ take unions over finite subsets.
$\mathfrak D$ is closed under reducts, naming finitely many (possibly imaginary) parameters, and passing to imaginary sorts.

---

## 1. Reduction to isolation

Let $M$ be as in Theorem A′, infinite, with domain $M$. By (C1), $M\in\mathfrak D$; also Theorem A follows from Theorem A′, and $(\mathbb N;=)$ is ω-stable and interpretable in $(\mathbb Q;<)$, properties
inherited by structures interpretable in it. Fix a parameter-free interpretation of $M$ in $(\mathbb Q;<)$ (if the interpretation uses parameters $e$, use that
$(\mathbb Q;<,e)$ is itself interpretable in $(\mathbb Q;<)$ without parameters). It gives a continuous homomorphism $G:=\operatorname{Aut}(\mathbb Q;<)\to\operatorname{Aut}(M)$, through which $G$ acts on $M^{eq}$
with finitely many orbits on every sort.

Let $X$ be the set of closed subgroups of $\operatorname{Sym}(M)$ containing $\operatorname{Aut}(M)$. For $H\in X$ let $E_n(H)$ be its orbit equivalence relation on $M^n$; each class is a union of
$\operatorname{Aut}(M)$-orbits, so for each $n$ there are finitely many possibilities. $H$, being closed, is determined by $(E_n(H))_n$. Write $K_i\to H$ if for each $n$, $E_n(K_i)=E_n(H)$ for all large $i$.

**1.1.** *Every sequence in $X$ has a subsequence converging to some $H\in X$.* By a diagonal argument $E_n(K_i)$ is eventually constant, say $E_n$, for every $n$. The system $(E_n)$ is closed under
coordinate restriction and permutation, and has the extension property: if $t\,E_n\,t'$ and $s\in M$ then there is $s'$ with $ts\,E_{n+1}\,t's'$. (All of this holds for $K_i$, $i$ large.) By back-and-forth the closed group
$H$ of permutations preserving all $E_n$-classes has orbit relations exactly $E_n$.

So if $X$ is infinite, there are pairwise distinct $K_i\to H$ in $X$ with $K_i\ne H$. We shall prove:

> **(Above)** If $K_i\to H$ and $K_i\ge H$ for all $i$, then $K_i=H$ for all large $i$.
> **(Below)** If $K_i\to H$ and $K_i\le H$ for all $i$, then $K_i=H$ for all large $i$.

These suffice. Given $K_i\to H$, let $L_i$ be the closed group generated by $K_i\cup H$. If $E_n(K_i)=E_n(H)$ then $E_n(L_i)=E_n(H)$, so $L_i\to H$, and (Above) gives $L_i=H$, i.e. $K_i\le H$, for large $i$. Then (Below) gives $K_i=H$.

For $H\in X$ let $\mathcal H$ be the canonical structure of $H$. It is a reduct of $M$, so $\mathcal H\in\mathfrak D$.

---

## 2. Theorem B: invariant closed subgroups of products of finite groups

Let $J$ be a $G$-set with finitely many orbits and open point stabilisers, and $T\to J$ a $G$-equivariant surjection with finite fibres $F_s$ $(s\in J)$, all point stabilisers in $T$ open. Let $c\subset\mathbb Q$ be finite. The group $G$ acts on
$\Pi=\prod_{s\in J}\operatorname{Sym}(F_s)\le\operatorname{Sym}(T)$ by conjugation. $\Pi$ is compact.

> **Theorem B.** There are only finitely many closed subgroups of $\Pi$ normalised by $G_{(c)}$.

**2.1. Coordinates.** Every open subgroup of $G$ equals $G_{(A)}$ for a unique finite $A\subset\mathbb Q$. [If $G_{(A)},G_{(B)}\le O$ then $G_{(A\cap B)}=\langle G_{(A)},G_{(B)}\rangle\le O$, a standard fact for $\mathbb Q$; so there is a least $A$
with $G_{(A)}\le O$; $O$ preserves $A$ setwise, hence pointwise.] So $G_{(A)}$ has no proper open subgroup of finite index, because $G_{(A')}$ with $A'\supsetneq A$ has infinite index in it. Write $G_s=G_{(A_s)}$. Then $G_s$ fixes $F_s$ pointwise.
Hence each orbit of $J$ is identified with $[\mathbb Q]^{k}$, and over it $T$ is $G$-isomorphic to $[\mathbb Q]^k\times F$ with $F$ a trivial finite $G$-set. Collecting orbits with the same $k$, there are $N$ and finite groups
$\Phi_0,\dots,\Phi_N$ with
$$\Pi=\prod_{A\subset\mathbb Q,\ |A|\le N}\Phi_{|A|},\qquad (g\cdot x)(gA)=x(A).$$

For finite $C\subset\mathbb Q$ call $x\in\Pi$ *canonical over $C$* if $x(A)$ depends only on $A\cap C$ and the numbers $|A\cap U|$, $U$ running over the components (gaps) of $\mathbb Q\setminus C$. Let $E\le\Pi$ be closed and
$G_{(c)}$-invariant.

**2.2. Pull-backs.** If $e:\mathbb Q\to\mathbb Q$ is an order embedding, not necessarily onto, fixing $c$ pointwise, and $x\in E$, then $x^e\in E$, where $x^e(A)=x(eA)$. Indeed on finitely many $A$ the map $e$ agrees with some $g\in G_{(c)}$, and $x^g=g^{-1}\cdot x\in E$; use closedness.

**2.3. Canonisation.** If $x\in E$ and $C\supseteq c$ is finite, there is $y\in E$ canonical over $C$ with $y(A)=x(A)$ for all $A\subseteq C$. By the product Ramsey theorem, for each $q$ there are $q$-subsets $B_U\subset U$ in the gaps $U$ of $C$ such that for $A\subset C\cup\bigcup B_U$
the value $x(A)$ depends only on $A\cap C$ and the numbers $|A\cap B_U|$. Choosing $g\in G_{(C)}$ carrying prescribed $q$-subsets of the gaps to the $B_U$, the element $x^g\in E$ is canonical on the prescribed finite set and agrees with $x$ on subsets of $C$. Let the prescribed sets exhaust $\mathbb Q\setminus C$ and use compactness of $E$.

**2.4. The finite list.** Let $\Theta$ be the set of all $x\in\Pi$ canonical over $c\cup E_0$ for some $E_0\subset\mathbb Q\setminus c$ with $|E_0|\le2N$. Up to $G_{(c)}$, $\Theta$ is finite. We show that $E$ is the closed subgroup generated by $E\cap\Theta$. Then $E$ is determined by
a subset of a fixed finite set, which proves the theorem. By 2.3 it suffices to show that every $y\in E$ canonical over a finite $C\supseteq c$ is a finite product of elements of $E\cap\Theta$ and their inverses. Put $C'=C\setminus c$.

*Step 1 (splitting off supports).* Claim: suppose $y\in E$ is canonical over $C$ and $y(A)=1$ whenever $|A\cap C'|<k$. For $I\subseteq C'$, $|I|=k$, let $e_I$ be an order embedding fixing $c\cup I$ pointwise, mapping each gap of $C$ into itself, and mapping each
$p\in C\setminus(c\cup I)$ to a point of the gap immediately to its right. Put $y_I=y^{e_I}\in E$. Then:

* $e_I(A)\cap C'=A\cap I$, so $y_I(A)=1$ unless $I\subseteq A$;
* if $A\cap C'=I$ then $A$ and $e_I(A)$ have the same type over $C$, so $y_I(A)=y(A)$;
* $y_I$ is canonical over $C$.

So $y':=y\cdot\prod_Iy_I^{-1}$ (any order) is in $E$, canonical over $C$, and trivial whenever $|A\cap C'|\le k$: if $|A\cap C'|=k$ only the factor with $I=A\cap C'$ is nontrivial at $A$, and it cancels $y(A)$. Starting with $k=0$ and applying the claim for $k=0,1,\dots,N$ we reach the trivial element, as $|A|\le N$. So $y$ is a finite product of elements
of the form $y_I$ and their inverses, with $|I|\le N$.

*Step 2 (rounding).* Let $z=y_I$ be one of them. For $q\notin c\cup I$ the gap of $C$ containing $e_I(q)$ depends only on the *cell* of $q$, where the cells are the maximal convex subsets of $\mathbb Q\setminus(c\cup I)$ containing no $p\in C\setminus(c\cup I)$ except possibly as least element. So $z(A)$ is a function of $A\cap(c\cup I)$ and the numbers of points of $A$ in the cells. Call such elements *cellular*.
In each component of $\mathbb Q\setminus(c\cup I)$ call the leftmost cell the base cell. Let $\Lambda$ be the set of nonbase cells, numbered $1,2,\dots$ from left to right. Each nonbase cell has a least element, in $C'$. For $A\subset\mathbb Q$, let its *support* be the set of nonbase cells met by $A$. For $S\subseteq\Lambda$, $|S|\le N$, let
$\rho_S$ send a cell to the last cell of $S\cup\{\text{base}\}$ in its component that is not to the right of it, and let $r_S$ be an order embedding of $\mathbb Q$ fixing $c\cup I$ pointwise and mapping each cell $u$ into $\rho_S(u)$. If $x\in E$ is cellular then $x^{r_S}\in E$ is cellular and canonical over $c\cup E_0$, where $E_0$ consists of $I$ and the least elements of
the cells in $S$ (the value does not even distinguish such a least element from the points immediately to its right). So $|E_0|\le2N$ and $x^{r_S}\in E\cap\Theta$.

Enumerate the sets $S\subseteq\Lambda$, $|S|\le N$, by increasing $|S|$, then by increasing sum of the numbers of their cells, ties broken arbitrarily. Start with $x=z$ and at step $S$ replace $x$ by $x\cdot(x^{r_S})^{-1}$. Claim: after step $S$, $x(A)=1$ for all $A$ whose support is $S$ or was treated earlier. If the support of $A$ is $S$, then $r_SA$ has the same intersection with $c\cup I$ and the same cell numbers as $A$,
so $x^{r_S}(A)=x(A)$ and the new value is 1. If the support $U$ of $A$ was treated earlier, then $x(A)=1$ already, and $r_SA$ has support $U'=\rho_S(U)\cap\Lambda\subseteq S$. If $U'\ne S$ then $U'$ was treated earlier, as $|U'|<|S|$, so $x^{r_S}(A)=x(r_SA)=1$. If $U'=S$ then $|U|\ge|S|$, so $|U|=|S|$ and $\rho_S$ maps $U$ bijectively onto $S$ without increasing any number;
since $U$ came earlier its sum is at most that of $S$; so $\rho_S$ is the identity on $U$ and $U=S$, a contradiction. This proves the claim. At the end $x=1$, as supports have at most $N$ elements. So $z$ is a finite product of elements of $E\cap\Theta$. $\square$

(The script `check_theoremB.py` executes Steps 1 and 2 literally on random data in $S_3$.)

---

## 3. Preliminaries on $\mathfrak D$

Let $\mathcal N\in\mathfrak D$ and $N=\operatorname{Aut}(\mathcal N)$.

**Lemma 3.1.** *Let $S\subset\mathcal N^{eq}$ be $\emptyset$-definable and $C$ a finite set. (a) If finite tuples $a,a'$ have the same type over $S\cup C$, some $g\in N_{(S\cup C)}$ maps $a$ to $a'$. (b) $N_{(C)}|_S$ is closed in $\operatorname{Sym}(S)$.*

*Proof.* Let $\alpha:S\cup C\to S\cup C_1$ be an elementary bijection with $\alpha(S)=S$, $C,C_1$ finite tuples. Claim: for every element $e$ there is $e_1$ with $\alpha\cup\{(e,e_1)\}$ elementary. Let $p=\operatorname{tp}(e/S\cup C)$ and choose $\varphi(x,a_0)\in p$ of least Morley rank $\rho$ and, for this rank, least degree.
For $\psi(x,y)$ and $a$ in $S\cup C$: $\psi(x,a)\in p$ iff $\operatorname{RM}(\varphi(x,a_0)\wedge\neg\psi(x,a))<\rho$. [If $\psi(x,a)\in p$, then $\varphi\wedge\psi\in p$ has the rank and degree of $\varphi$, so $\varphi\wedge\neg\psi$ has smaller rank; if not, $\varphi\wedge\neg\psi\in p$ has rank $\rho$.] The right side depends only on
$\operatorname{tp}(a_0,a)$. Let $h\in N$ agree with $\alpha$ on $C\cup a_0$, and $e_1=h(e)$. Then $\psi(x,a_1)\in\operatorname{tp}(e_1/S\cup C_1)$ iff $\operatorname{RM}(\varphi(x,h a_0)\wedge\neg\psi(x,a_1))<\rho$. For $a_1=\alpha(a)$ we have $\operatorname{tp}(ha_0,a_1)=\operatorname{tp}(\alpha a_0,\alpha a)=\operatorname{tp}(a_0,a)$, so this holds iff $\psi(x,a)\in p$. This proves the claim. By back-and-forth (the claim applies to $\alpha^{-1}$ and to the enlarged maps) $\alpha$ extends to an element of $N$. For (a) extend $\operatorname{id}_{S\cup C}\cup(a\mapsto a')$. For (b), $N_{(C)}|_S$ is the set of all $\alpha\in\operatorname{Sym}(S)$
with $\alpha\cup\operatorname{id}_C$ elementary, a closed condition. $\square$

**Definition.** Let $s\in\mathcal N^{eq}$. An infinite $s$-definable set $F$ is *pure over $s$* if $N_{(s)}|_F=\operatorname{Sym}(F)$. By Lemma 3.1(b) and the definition of $\mathfrak D$, a strictly minimal $s$-definable set (with its induced structure from $\mathcal N$ over $s$) is pure over $s$.

**Lemma 3.2.** *Let $F$ be pure over $s$, $b$ a finite tuple with $s\in\operatorname{dcl}(b)$, $F(b)=\operatorname{acl}(b)\cap F$. Then $F(b)$ is finite and $N_{(b)}$ induces on $F\setminus F(b)$ the full symmetric group. So $F$ is strongly minimal, and for $f\in F\setminus F(b)$, $\operatorname{acl}(bf)\cap F=F(b)\cup\{f\}$.*

*Proof.* Name $s$. As in the proof of 3.1, $\operatorname{tp}(b/F)$ is determined by a rank condition involving parameters from a finite set $F_0\subset F$. Let $\sigma\in\operatorname{Sym}(F)$ fix $F_0$ pointwise and let $h\in N_{(s)}$ induce $\sigma$. Then $h$ maps $\operatorname{tp}(b/F)$ to itself, i.e. $hb$ and $b$ have the same type over $F$; by 3.1(a) there is $g\in N_{(sF)}$ with $ghb=b$. So $gh\in N_{(b)}$ induces $\sigma$.
Thus $\Lambda:=N_{(b)}|_F$ is a closed group containing the pointwise stabiliser of $F_0$ in $\operatorname{Sym}(F)$. All $\Lambda$-orbits but one, $O$, are finite and contained in $F_0$; so $F(b)=F\setminus O$. The relation "$x=y$ or the transposition $(x\,y)$ is in $\Lambda$" is a $\Lambda$-invariant equivalence relation on $O$ with a cofinite class; $\Lambda$ is transitive on $O$, so it has one class. So the closed group $\Lambda$ contains all finitary permutations of $O$, and hence $\operatorname{Sym}(O)$. The last two statements follow. $\square$

**Lemma 3.3 (canonical matching).** *Let $F$ be pure over $s$, $F'$ pure over $y$, and let $b$ be a finite tuple with $s,y\in\operatorname{dcl}(b)$. Let $f\in F\setminus\operatorname{acl}(b)$, $f'\in F'\setminus\operatorname{acl}(b)$ with $f'\in\operatorname{acl}(bf)$. Then $f'\in\operatorname{dcl}(s,y,f)$ and $f\in\operatorname{dcl}(s,y,f')$.*

*Proof.* Both sets are strongly minimal, so exchange holds: also $f\in\operatorname{acl}(bf')$. If $f''\in F'\cap\operatorname{acl}(bf)$, $f''\notin\operatorname{acl}(b)$, then $f\in \operatorname{acl}(bf')$ gives $f''\in\operatorname{acl}(bf')$, so $f''=f'$ by 3.2. By symmetry, and as $N_{(b)}$ is transitive on $F\setminus\operatorname{acl}(b)$, there is a $b$-definable bijection $\beta_b:F\setminus\operatorname{acl}(b)\to F'\setminus\operatorname{acl}(b)$ with $\beta_b(f)=f'$, where $\beta_b(x)$ is the only element of $F'\cap\operatorname{acl}(bx)$ outside $\operatorname{acl}(b)$.
Let $\Delta=N_{(s,y)}$. For $b'=gb$, $g\in\Delta$, put $\beta_{b'}=g\beta_bg^{-1}$.

If $b',b''\in\Delta b$ and $x\in F\setminus\operatorname{acl}(b'b'')$ then $\beta_{b'}(x)=\beta_{b''}(x)$: put $x'=\beta_{b'}(x)$. As $x\in\operatorname{acl}(b'x')$, $x'\notin\operatorname{acl}(b'b'')$. So $x_2:=\beta_{b''}^{-1}(x')$ is defined, lies in $F\cap\operatorname{acl}(b'b''x)$, and is not in $\operatorname{acl}(b'b'')$. By 3.2, $x_2=x$.

If only $x\notin\operatorname{acl}(b')\cup\operatorname{acl}(b'')$, choose $b'''\in\Delta b$ independent from $b'b''x$ over $(s,y)$. Then $b'''$ is independent from $x$ over $b'$, so $x\notin\operatorname{acl}(b'b''')$; similarly $x\notin\operatorname{acl}(b''b''')$; so $\beta_{b'}(x)=\beta_{b'''}(x)=\beta_{b''}(x)$.

Now if $g\in\Delta$ fixes $f$, then $f\notin\operatorname{acl}(gb)$ and $gf'=\beta_{gb}(f)=\beta_b(f)=f'$. So $f'\in\operatorname{dcl}(s,y,f)$. The other statement is symmetric. $\square$

**Chained elements.** Say $b\in\mathcal N^{eq}$ is *chained* if there are $*=\zeta_0,\zeta_1,\dots,\zeta_K=b$ ($*$ an $\emptyset$-definable point) with $\zeta_{i}\in\operatorname{dcl}(\zeta_{i+1})$ such that the $N_{(\zeta_i)}$-orbit of $\zeta_{i+1}$ is finite, or infinite and pure over $\zeta_i$.

**Lemma 3.4.** *Let $F$ be pure over $s$, $B$ a finite set of chained elements and $f\in F\cap\operatorname{acl}(sB)$. Then $f\in\operatorname{dcl}(s,b)$ for some $b\in B$.*

*Proof.* List the elements of the chains of the members of $B$, one chain after the other, as $\zeta_1,\zeta_2,\dots$. By purity $f\notin\operatorname{acl}(s)$. Let $i$ be least with $f\in\operatorname{acl}(s\zeta_1\cdots\zeta_i)$, and $Z=(s,\zeta_1,\dots,\zeta_{i-1})$. Then $\zeta_i\notin\operatorname{acl}(Z)$, so $\zeta_i$ lies in a set $F'$ pure over its predecessor $y$, and $y\in\operatorname{dcl}(Z)$.
By exchange $\zeta_i\in\operatorname{acl}(Zf)$. Lemma 3.3 (with $b:=Z$) gives $f\in\operatorname{dcl}(s,y,\zeta_i)=\operatorname{dcl}(s,\zeta_i)\subseteq\operatorname{dcl}(s,b)$ for the $b\in B$ whose chain contains $\zeta_i$. $\square$

**Lemma 3.5 (coordinatisation).** *(a) If $a\notin\operatorname{acl}(z)$ there is $e\in\operatorname{acl}(az)\setminus\operatorname{acl}(z)$ with $U(e/z)=1$. (b) For every finite tuple $a$ there is a chained element $b$ with $a\in\operatorname{dcl}(b)$.
(c) If $F$ is an infinite $s$-definable set and $N_{(s)}$ is 2-transitive on $F$, then $F$ is pure over $s$.*

*Proof.* (a) This is the Coordinatisation Theorem of Cherlin–Harrington–Lachlan; here is the derivation from (C2). Name $z$. Let $n=U(a)\ge1$, choose $B$ (in an elementary extension) with $U(a/B)=n-1$, and let $e$ be the canonical base of $\operatorname{stp}(a/B)$, a finite imaginary. By one-basedness $e\in\operatorname{acl}(a)$. Also $U(a/e)=U(a/B)=n-1$. So $U(e)=U(ae)-U(a/e)=U(a)-U(a/e)=1$.

(b) Suppose $z$ is chained and $a\notin\operatorname{acl}(z)$. Take $e$ as in (a) and let $P$ be the $N_{(z)}$-orbit of $e$. Every nonalgebraic type over $\mathcal N$ containing "$x\in P$" has U-rank 1, so does not fork over $z$, so all these types have the same Morley rank, $\operatorname{RM}(P)$; their number is therefore finite, and so $\operatorname{RM}(P)=1$. Equality of types over $\operatorname{acl}(z)$ splits $P$ into finitely many strongly minimal sets; let $P_\varepsilon\ni e$ be one of them, with code
$\varepsilon\in\operatorname{acl}(z)$, and $z'=(z,\varepsilon)$. $N_{(z')}$ is transitive on $P_\varepsilon$, so $P_\varepsilon\cap\operatorname{acl}(z')=\emptyset$. The relation $\operatorname{acl}(z'x)=\operatorname{acl}(z'x')$ is a $z'$-definable equivalence relation $\sim$ with finite classes. Let $\bar P=P_\varepsilon/{\sim}$ and $\bar e$ the class of $e$. $\bar P$ is strongly minimal, $N_{(z')}$ is transitive on it, and $\operatorname{acl}(z'x)\cap\bar P=\{x\}$ for $x\in\bar P$.
It is primitive: the classes of a nontrivial invariant equivalence relation with more than one class are, by transitivity and strong minimality, finite, and then lie in $\operatorname{acl}(z'x)$ for their elements $x$, so are singletons. So $\bar P$ is strictly minimal, hence pure over $z'$. So $z''=(z',\bar e)$ is chained. Moreover $\bar e\in\operatorname{acl}(az')$, so $U(a/z'')=U(a\bar e/z')-U(\bar e/z')=U(a/z)-1$.
Iterating from $z=*$ we reach a chained $z$ with $a\in\operatorname{acl}(z)$, and then $b=(z,a)$ is chained.

(c) Name $s$; let $a\in F$. As $F$ is infinite and transitive $a\notin\operatorname{acl}(\emptyset)$. By (a) there is $e\in\operatorname{acl}(a)\setminus \operatorname{acl}(\emptyset)$, $U(e)=1$. Let $Z$ be the orbit of $e$ and $Z(x)=\operatorname{acl}(x)\cap Z$ for $x\in F$, a finite nonempty set. Take $a'\in F$ with the same type as $a$ and independent from $a$. Then $Z(a)\cap Z(a')\subseteq\operatorname{acl}(\emptyset)\cap Z=\emptyset$, and $a'\neq a$. By 2-transitivity $Z(x)\cap Z(x')=\emptyset$
for all $x\ne x'$ in $F$. So $a\in\operatorname{dcl}(e)$ and $U(a)=1$. As in (b), equality of types over $\operatorname{acl}(\emptyset)$ splits $F$ into finitely many strongly minimal sets. By 2-transitivity $N$ is primitive on $F$; since $F$ is infinite there is just one class. So $F$ is strongly minimal and primitive, i.e. strictly minimal, hence pure. $\square$

---

## 4. Towers

Let $H\in X$. By Lemma 3.5(b), applied to representatives of the finitely many $H$-orbits on $M$, there are finitely many $H$-orbits $T_0,\dots,T_{l-1}\subset\mathcal H^{eq}$ such that, with $S_0=\{*\}$ and $S_{m+1}=S_m\cup T_m$:

* there is an $H$-equivariant map $\pi$ from $T_m$ onto an $H$-orbit $B_m\subseteq S_m$; its fibres $F_t$, $t\in B_m$, are either all finite (**finite type**) or, for every $t$, infinite and pure over $t$ (**infinite type**);
* every element of $S:=S_l$ is chained, by its iterated images under $\pi$;
* $M\subseteq\operatorname{dcl}(S)$; precisely, there is an $H$-equivariant map from an $H$-invariant subset of $S$ onto $M$.

(List the orbits of all members of the chains in order, omitting repetitions.)

**Lemma 4.1 (infinite type).** *Let $\mathcal N\in\mathfrak D$ and let $S'\subset\mathcal N^{eq}$ be a finite union of orbits, $T\subset\mathcal N^{eq}$ an orbit disjoint from $S'$, $\pi:T\to B\subseteq S'$ equivariant and onto an orbit, with each $F_t$ pure over $t$, and all elements of $S'$ (hence of $T$) chained. Let $\bar s$ be a finite set of chained elements and let $Y$ be the group induced on $T$ by $N_{(S'\cup\bar s)}$. Exactly one of the following holds.*

*(i) For some, equivalently every, $f\in T$ there is $b\in S'$ with $f\in\operatorname{dcl}(\pi(f),b)$. Then $Y=1$.*

*(ii) $T\cap\operatorname{acl}(S')=\emptyset$. For $f,f'\in T$ write $f\approx f'$ if $f'\in\operatorname{dcl}(\pi(f),\pi(f'),f)$. This is an equivalence relation whose classes meet each $F_t$ in at most one point; if $f\approx f'$ for some $f\in F_t,f'\in F_{t'}$, then $\approx$ is a bijection $F_t\to F_{t'}$. The set $T_*=T\cap\operatorname{acl}(S'\cup\bar s)$ is $\approx$-saturated, meets each $F_t$ in a finite set, and is fixed pointwise by $Y$. And $Y$ consists of
all permutations of $T$ that preserve every $F_t$ and the relation $\approx$ and fix $T_*$ pointwise. So $Y\cong\prod_{\lambda}\operatorname{Sym}(\Omega_\lambda)$ topologically, with all $\Omega_\lambda$ countably infinite.*

*Proof.* If $f\in F_t\cap\operatorname{acl}(S')$, then by 3.4 $f\in\operatorname{dcl}(t,b)$ with $b\in S'$; as $T$ is an orbit the same holds for all elements of $T$, and $Y=1$. Otherwise (ii) $T\cap\operatorname{acl}(S')=\emptyset$. By 3.3 (with $b=(t,t')$), $\approx$ is symmetric; if $f\approx f'\approx f''$ then $f''\in\operatorname{acl}(\pi f,\pi f',\pi f'',f)$ and 3.3 gives $f\approx f''$. If $f\approx f'$ lie in the same $F_t$, then $f=f'$ by 3.2.
As $N_{(t,t')}$ is transitive on $F_t$ and on $F_{t'}$ (by 3.2, since $\operatorname{acl}(t,t')\cap(F_t\cup F_{t'})=\emptyset$), one pair $f\approx f'$ yields a bijection $F_t\to F_{t'}$.

If $f\in T_*\cap F_t$, then by 3.4 $f\in\operatorname{dcl}(t,b)$ for a $b\in S'\cup\bar s$, and $b\in\bar s$ by (ii). So $T_*\cap F_t$ is finite and $N_{(S'\cup\bar s)}$ fixes $T_*$ pointwise. $T_*$ is clearly $\approx$-saturated. Let $Y^+$ be the group of permutations described in the lemma. $Y\le Y^+$, and $Y$ is closed by 3.1(b). So it suffices that for $y\in Y^+$ and a finite $E\subset T$ some $h\in N_{(S'\cup\bar s)}$ agrees with $y$ on $E$. Let $f_1,\dots,f_r$ represent the $\approx$-classes met by $E\setminus T_*$. If $h\in N_{(S'\cup\bar s)}$ and $hf_i=yf_i$ for all $i$, then $h=y$ on $E$, since $h$ and $y$ preserve all $F_t$ and $\approx$.
Put $f_i'=yf_i$; this is in the same fibre $F_{t_i}$ as $f_i$, not in $T_*$, and the $f'_i$ are pairwise $\not\approx$. Suppose $g\in N_{(S'\cup\bar s)}$ maps $f_i$ to $f_i'$ for $i<j$. Then $gf_j$ and $f'_j$ are both in $F_{t_j}$ and not in $\operatorname{acl}(S'\cup\bar s\cup\{f_i':i<j\})$: otherwise by 3.4 such an element would be in $\operatorname{dcl}(t_j,b)$ with $b\in S'$ (impossible by (ii)), or $b\in\bar s$ (then it is in $T_*$), or $b=f'_i$, $i<j$ (then it is $\approx f_i'$; for $gf_j$ this gives $f_j\approx f_i$).
As $F_{t_j}$ is strongly minimal, $gf_j$ and $f_j'$ have the same type over $S'\cup\bar s\cup\{f_i':i<j\}$, so by 3.1(a) some element of $N_{(S'\cup\bar s)}$ fixing $f'_i$ $(i<j)$ maps $gf_j$ to $f_j'$. Induction on $j$ finishes the proof. For the last statement let $\lambda$ run over the equivalence classes of the $t\in B$ whose fibres are matched by $\approx$, and $\Omega_\lambda=F_t\setminus T_*$ for one $t\in\lambda$. $\square$

**Remark 4.2.** With $\bar s=\emptyset$, which of (i), (ii) holds, and the relation $\approx$, are determined by the $N$-orbits on *pairs* from $S'\cup T$: $f\in\operatorname{dcl}(t,b)$ (where $t=\pi(f)$) iff no $f_1\in F_t\setminus\{f\}$ has $(f_1,b)$ in the $N$-orbit of $(f,b)$; and $f\approx f'$ iff no $f_1'\in F_{\pi(f')}\setminus\{f'\}$ has $(f,f_1')$ in the $N$-orbit of $(f,f')$.

**Lemma 4.3 (few finite-index subgroups).** *Let $R=H|_{S_j}$, $\bar s\subset S_j$ finite, $W=R_{(\bar s)}$. The intersection $N^*$ of all open normal finite-index subgroups $L$ of $W$ containing the image of $G_{(\bar s)}$ is open in $W$.*

Here $G_{(\bar s)}$ is the pointwise stabiliser of $\bar s$ in $G$ acting on $S_j\subset M^{eq}$. It equals $G_{(c)}$ for a finite $c\subset\mathbb Q$, by 2.1.

*Proof.* Let $P=\varprojlim W/L$, a profinite group, with the natural continuous homomorphism $W\to P$; it has dense image, kernel $N^*$, and kills $G_{(\bar s)}$. We show that $P$ is finite; then $N^*$ is one of the $L$. For $m\le j$ let $W^{(m)}$ be the pointwise stabiliser of $S_m$ in $W$, a closed normal subgroup, and $P_m$ the closure of its image in $P$, normal in $P$. $P_0=P$, $P_j=1$. We show that $P_m/P_{m+1}$ is finite for $m<j$. Let $Y_m$ be the group induced by $W^{(m)}$ on $T_m$; the kernel of $W^{(m)}\to Y_m$ is $W^{(m+1)}$. $Y_m$ is closed in $\operatorname{Sym}(T_m)$, by 3.1(b), so $W^{(m)}\to Y_m$ is open and we get a continuous homomorphism $\theta:Y_m\to P_m/P_{m+1}$ with dense image.

*Infinite type.* By Lemma 4.1 (for $\mathcal N=\mathcal H$, $S'=S_m$, $T=T_m$) $Y_m$ is trivial or a product of groups $\operatorname{Sym}(\Omega_\lambda)$. A continuous homomorphism from such a product to a finite group is trivial: its kernel is open and normal, so its intersection with each factor contains the pointwise stabiliser of a finite set, hence, by normality, all finitary permutations; being closed, it contains each factor, and then the whole product. So $P_m=P_{m+1}$.

*Finite type.* $Y_m$ is a closed subgroup of the compact group $\prod_{t\in B_m}\operatorname{Sym}(F_t)$, so $\theta$ is onto. Let $Y'$ be a closed subgroup with $\ker\theta\le Y'\le Y_m$. If $g\in G_{(\bar s)}$ and $u\in Y'$ is induced by $w\in W^{(m)}$, then $gwg^{-1}w^{-1}\in W^{(m)}$ is mapped to $1$ in $P$, because $g$ is. So $gug^{-1}\in\ker(\theta)\,u\subseteq Y'$. So $Y'$ is normalised by $G_{(\bar s)}=G_{(c)}$. By Theorem B (with $J=B_m$, $T=T_m$) there are finitely many such $Y'$. So the profinite group $Y_m/\ker\theta$ has finitely many closed subgroups and is therefore finite. $\square$

---

## 5. Proof of (Above) and (Below)

Let $K_i\to H$ in $X$, with $K_i\ge H$ for all $i$, or $K_i\le H$ for all $i$. Fix a tower for $H$ as in §4. The orbits $T_m$ are sets of classes of $H$-invariant equivalence relations on $H$-invariant sets of tuples of $M$ of some bounded length. If $E_n(K_i)=E_n(H)$ for a sufficiently large $n$, then these sets, equivalence relations, and the graphs of the maps $\pi$ and of the map from a part of $S$ onto $M$ are $K_i$-invariant. So for large $i$, $K_i$ acts on $S$; and for each $n$, for all large $i$, $K_i$ and $H$ have the same orbits on $S^n$. (In the case $K_i\le H$ invariance is trivial.) In particular each $T_m$ is a $K_i$-orbit. We show by induction on $j$:

$$(\ast)_j\qquad K_i|_{S_j}=H|_{S_j}\quad\text{for all large }i.$$

$(\ast)_l$ gives the result, since an element of $K_i$ or $H$ is determined by its action on $S$, and then $K_i|_S=H|_S$ implies $K_i=H$.

$(\ast)_0$ is trivial. Assume $(\ast)_j$, and let $R=H|_{S_j}=K_i|_{S_j}$, $i$ large. Write $\hat H=H|_{S_{j+1}}$, $\hat K_i=K_i|_{S_{j+1}}$; these are closed (3.1(b), applied to $\mathcal H$ and to $\mathcal K_i\in\mathfrak D$). Let $V$ and $V_i$ be the kernels of $\hat H\to R$, $\hat K_i\to R$, acting on $T:=T_j$. One of $\hat H,\hat K_i$ contains the other and both map onto $R$, so
$$V_i=V\ \Longrightarrow\ \hat K_i=\hat H. \tag{1}$$

**5.1. $T_j$ of infinite type.** Each $F_t$ is pure over $t$ in $\mathcal H$. It is also pure over $t$ in $\mathcal K_i$ for large $i$: if $K_i\ge H$ this is clear. If $K_i\le H$, use that $H_t$ is 2-transitive on $F_t$, i.e. the triples $(t,f_1,f_2)$ with $f_1\ne f_2$ in $F_t$ form one $H$-orbit; for large $i$ they form one $K_i$-orbit; so $(K_i)_t$ is 2-transitive on $F_t$, and Lemma 3.5(c) applies to $\mathcal K_i\in\mathfrak D$. By $(\ast)_j$ the elements of $S_j$ are chained in $\mathcal K_i$, by the same chains as in $\mathcal H$.
So Lemma 4.1 with $\bar s=\emptyset$, $S'=S_j$, $T=T_j$ applies to both $\mathcal H$ and $\mathcal K_i$. For large $i$, $K_i$ and $H$ have the same orbits on pairs from $S_{j+1}$; by Remark 4.2 the same alternative (i) or (ii) holds for both, with the same relation $\approx$. So $V_i=V$, and (1) gives $(\ast)_{j+1}$.

**5.2. $T_j$ of finite type.** $V_i$ is a closed subgroup of $\prod_{t\in B_j}\operatorname{Sym}(F_t)$, normalised by $K_i$, hence by the image of $G$. By Theorem B (with $c=\emptyset$) there are only finitely many possibilities for $V_i$. Suppose $(\ast)_{j+1}$ fails. Passing to a subsequence we may assume that $\hat K_i\ne\hat H$ for all $i$ and that $V_i=U$ is constant.

*Case $K_i\ge H$.* Then $\hat K_i=\hat HU$ is the same group $\hat K$ for all $i$. For every $n$ it has the same orbits as $\hat H$ on $S_{j+1}^n$. Both are closed, so $\hat K=\hat H$, a contradiction.

*Case $K_i\le H$.* Then $U\le V$. We show $U=V$, which contradicts (1). As $U$ is closed it suffices to show, for each finite $\bar s\subset B_j$, that $U$ and $V$ induce the same group on the finite set $F_{\bar s}=\bigcup_{t\in\bar s}F_t$. Let $D_i$ be the pointwise stabiliser of $\bar s$ in $\hat K_i$; its image in $R$ is $W=R_{(\bar s)}$. $D_i$ acts on $F_{\bar s}$; let $\Psi_i\le\operatorname{Sym}(F_{\bar s})$ be the induced group. $U$ is a normal subgroup of $D_i$, so $U|_{F_{\bar s}}\trianglelefteq\Psi_i$. The kernel of $D_i\to W$ is $U$, and this continuous surjection of Polish groups is open. So we get a continuous homomorphism
$$\bar\psi_i:W\to\Psi_i/(U|_{F_{\bar s}}).$$
The image of $G_{(\bar s)}$ in $\hat K_i$ lies in $D_i$ and acts trivially on the finite set $F_{\bar s}$, because $G_{(\bar s)}$ has no proper open subgroup of finite index (2.1). So $\ker\bar\psi_i$ is an open normal subgroup of $W$ of finite index containing the image of $G_{(\bar s)}$. So it contains the group $N^*$ of Lemma 4.3. $N^*$ is open and does not depend on $i$. So there is a finite set $\bar s'\subset S_j$, independent of $i$, with $W_{(\bar s')}\le N^*$.

Let $v\in V$. For large $i$ the groups $K_i$ and $H$ have the same orbits on $S_{j+1}^n$, $n=|\bar s\cup\bar s'\cup F_{\bar s}|$. So there is $k\in\hat K_i$ that agrees with $v$ on $\bar s\cup\bar s'\cup F_{\bar s}$. Then $k$ fixes $\bar s\cup\bar s'$ pointwise, so $k\in D_i$ and its image in $W$ is in $W_{(\bar s')}\le\ker\bar\psi_i$. So $v|_{F_{\bar s}}=k|_{F_{\bar s}}\in U|_{F_{\bar s}}$. This proves $U=V$ and completes the induction, and with §1 the proof of Theorems A′ and A. $\square$

---

## 6. Remarks

* **Where the hypotheses enter.** ω-stability gives Lemma 3.1 and the tower; triviality of the strictly minimal sets gives Lemmas 3.3–3.4; interpretability in $(\mathbb Q;<)$ gives $G$, whose point stabilisers have no finite-index open subgroups, and Theorem B. The theorem fails for ω-stable ω-categorical structures with nontrivial geometries: an infinite-dimensional vector space over $\mathbb F_2$ with a nonzero constant has infinitely many reducts (Bodor–Cameron–Szabó, [arXiv:1609.07694](https://arxiv.org/abs/1609.07694)). By (C1) that structure is not interpretable in $(\mathbb Q;<)$.
* **Consequence.** By the equivalence of "finitely many reducts" with a bound on the arity of all reducts (Bodor, arXiv:2011.08793, Proposition 2.17), for every stable homogeneous $M$ in a finite relational language there is $n$ such that every reduct of $M$ is interdefinable with a structure all of whose relations are $n$-ary.
* **Unstable case.** §2 uses only $G$. In §§3–5 stability is essential: for $K_i\to H$ with unstable fibres one needs a classification of the possible fibres and of their mutual definability through cuts, not only through $\operatorname{dcl}$. This is not done here.

## Remarks added after the review

An independent AI referee assumed there was an error, rederived every step, and found none: Theorems A and A′ follow from the
written argument together with the cited theorems ([report](../thomas-review/REPORT.md)). It also wrote an independent
finite test of the statement of Theorem B, which found no failure. Its remarks, which are part of this document:

- **Scope.** This is the stable case only. Thomas's conjecture in general is not proved here. The known example with
  infinitely many reducts (a vector space over F₂ with a constant) lies outside the hypotheses; it fails exactly where the
  proof uses purity of the strictly minimal sets.
- **Novelty is not established.** No earlier proof of the stable case was found, but Lachlan's 1996 survey *Stable finitely
  homogeneous structures* (the likeliest place for an earlier remark) and Bodor's thesis could not be read. Until someone
  has read them, the right wording is "we found no earlier proof". Thomas (1996) already covers the k-subset actions
  without constants.
- In 2.1 the identity ⟨G_(A), G_(B)⟩ = G_(A∩B) needs a proof; a short one is in the report (Section 4).
- "Stable and finitely homogeneous implies ω-stable" should be cited separately (Lachlan 1984; Simon, arXiv:1807.07102,
  Section 8), because Theorem 5.2 of arXiv:2512.21278 assumes ω-stability.
- One-basedness needs a textbook reference; (Q;<,e) is interpretable in (Q;<) without parameters, which should be said;
  the closedness argument for Y in 4.1 should be expanded as in the report.
- Not checked by the referee: the full texts of Lachlan 1984 and 1987, Cherlin–Harrington–Lachlan 1985, Cherlin–Lachlan
  1986 and Hrushovski 1989, which were used as later papers quote them.

## Remarks added after the second review

A second independent AI referee, working slowly and writing its verdict on every section before opening the first
report or the remarks above, found **no error in Sections 0–6** ([report](../thomas-review2/REPORT.md)). This is not
human peer review; both referees are AI systems and may share blind spots.

**Verdicts.** Theorem B: correct; elementary and complete once the identity quoted in 2.1 is proved (the first referee
gives a correct short proof). Theorem A′: correct modulo textbook facts (classification of strictly minimal sets, finite
rank, one-basedness); it does not need Lachlan's theorem, because counting orbits on n-tuples (exp(O(n log n)) against
exp(cn²)) shows directly that strictly minimal sets are pure, and this passes to reducts. **Theorem A: correct,
conditional on one cited theorem** — Lachlan's result that stable finitely homogeneous structures are interpretable in
(ℚ;<) — whose statement the referee could confirm only in secondary sources.

**Steps the referee expected to fail, and why they hold.** In §1 one compactness argument excludes infinite chains and
infinite antichains together, so no chain condition is missing. In Lemma 4.3 and the case K_i ≤ H of 5.2, N* does not
depend on i, and the quotients used do kill the image of G_(s̄). The proof never assumes that a reduct is finitely
homogeneous. Theorem 5.2 of arXiv:2512.21278 was read with its proof and its hypotheses match the use; the two
questions of arXiv:1810.05657, §10, are answered as posed.

**Repairs of exposition (none changes the argument).**
1. Prove ⟨G_(A), G_(B)⟩ = G_(A∩B) in 2.1.
2. In 4.1, get closedness of Y by applying 3.1(b) to S′ ∪ T and then stabilising S′ pointwise.
3. In §4, say why a single map from part of S onto M exists, and which π is kept when an orbit repeats.
4. Say why (ℚ;<,e) is interpretable without parameters.
5. In 3.5(b), justify that there are finitely many types over acl(z).
6. In 3.3, say that the independent conjugate is chosen inside 𝒩.
7. Add the orbit-counting argument, and the two-line proof that stable and finitely homogeneous implies ω-stable (both
   are in the referee's report).

**Correction to the earlier remarks.** Theorem 5.2 of arXiv:2512.21278 does not assume ω-stability throughout: its items
(3) and (4) assume only "stable" or "NSOP", plus interpretability in (ℚ;<).

**Tests (the referee's own code; evidence, not proof).** The factorisation in Theorem B passes with explicit order
embeddings and fibre groups S₂, S₃, S₄. Counts of closed invariant subgroups stop growing as the support of the
generators grows: 12 for Aut(ℚ,<) with S₃^ℚ and 5 and 4 for Sym(ℕ) with F₂ and F₃ on pairs (all equal to hand counts),
8 and 48 for Aut(ℚ,<) with F₂ and S₃ on pairs. Upper bounds for reduct counts match hand counts for the covers
ℕ × {0,1} (4 and 6) and the equivalence relation (2). No counterexample inside the hypotheses; the F₂-space with a
named vector fails exactly at purity.

**Priority.** No earlier proof of the stable case was found; P. Cameron (arXiv, February 2026) and D. Evans (Oberwolfach
Report 58/2025) still treat the general conjecture as open. For abelian fibres Theorem B is close to known
finite-length results for (ℕ;=) and (ℚ;<), which should be cited (see arXiv:2605.21681). **Novelty is not
established:** the referee could not read Lachlan's 1984 and 1987 papers or survey, Cherlin–Harrington–Lachlan 1985,
Cherlin–Lachlan 1986, Macpherson 1991, Hrushovski 1989, the Cherlin–Hrushovski book, or Bodor's thesis. Someone with
access should check the survey and the thesis before any novelty claim.
