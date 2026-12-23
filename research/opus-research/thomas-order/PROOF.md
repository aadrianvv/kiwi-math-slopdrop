# Thomas's conjecture for structures interpretable in (ℚ;<)

*AI-generated research draft (23 December 2026). Not peer reviewed, not formally verified.*

**Verdict: the full target class is proved** (conditional on the cited theorems listed below), with no stability assumption:

> **Theorem T.** Every countable structure with a first-order interpretation (with or without parameters) in $(\mathbb Q;<)$ has only finitely many reducts up to
> first-order interdefinability. Equivalently: if $G=\operatorname{Aut}(\mathbb Q;<)$ acts on a countable set $M$ with open point stabilisers and finitely many orbits on $M$, then only
> finitely many closed subgroups of $\operatorname{Sym}(M)$ contain the image of $G$.

(The two forms are equivalent by §1: every such $M$ is a finite disjoint union of $G$-sets $[\mathbb Q]^{k}$, and conversely $\bigsqcup_i[\mathbb Q]^{k_i}$ is interpretable.)

**Source question.** S. Thomas, *Reducts of the random graph*, J. Symbolic Logic 56 (1991) 176–181: does every countable homogeneous structure in a finite relational language
have only finitely many reducts? **This general conjecture is NOT solved here.** Bodirsky and Bodor
([arXiv:1810.05657](https://arxiv.org/abs/1810.05657), §10) ask: "Let $K_=$ be the class of all structures with a first-order interpretation over $(\mathbb N;=)$ … Do the structures in $K_=$ satisfy
Thomas' conjecture?" That was answered in [`../thomas/PROOF.md`](../thomas/PROOF.md) (stable case). Theorem T is the same statement for $(\mathbb Q;<)$; I did not find it posed in print as a separate question.

**Not claimed.** Nothing about homogeneous structures that are not interpretable in $(\mathbb Q;<)$ (random graph, generic two-order structure, tree-like structures, $(\mathbb Q;<)$ with a dense
co-dense unary predicate, $S(2)$). No list or count of reducts, no bound. No claim that all finitely homogeneous NIP structures of finite rank are covered; they are not. Novelty is not established beyond the search in STATUS.md.

**Known special cases.** Cameron 1976 ($(\mathbb Q;<)$, five closed groups); Junker–Ziegler 2008 ($(\mathbb Q;<,a)$); Bodor [arXiv:2011.08793](https://arxiv.org/abs/2011.08793); the class $\mathcal S$ of
[arXiv:2507.16985](https://arxiv.org/abs/2507.16985); Simon [arXiv:1807.07102](https://arxiv.org/abs/1807.07102) (rank 1 primitive NIP); the stable case in `../thomas/`.

### Cited theorems

| | Statement used | Source | Opened? |
|---|---|---|---|
| (R) | In an ω-categorical structure of finite rank (rank as in Cherlin–Hrushovski = þ-rank): $\operatorname{rk}(a/b)=0$ iff $a\in\operatorname{acl}(b)$; $\operatorname{rk}(ab/c)=\operatorname{rk}(a/bc)+\operatorname{rk}(b/c)$; monotonicity; extension; a non-algebraic class of a definable equivalence relation has smaller rank; symmetry and transitivity of independence; $a\perp_e b\Rightarrow\operatorname{acl}(ae)\cap\operatorname{acl}(be)=\operatorname{acl}(e)$ | Simon, arXiv:1807.07102, Prop. 2.4, Lemmas 2.5, 2.6, 2.8 | yes (2.4 (1)–(5) is quoted there from Cherlin–Hrushovski's book, which was not opened) |
| (S) | A primitive stable ω-categorical structure of rank 1 is strongly minimal, and is a pure set or its acl-geometry is an infinite-dimensional affine or projective geometry over a finite field | ibid., Prop. 2.11, Fact 2.10 (Zilber; Cherlin–Harrington–Lachlan) | yes; CHL not opened |
| (U) | Let $F$ be ω-categorical, primitive, rank 1, NIP, unstable. There are an ∅-interpretable set $W$ with an ∅-definable equivalence relation with finitely many classes, and an ∅-definable $\pi:W\to F$ with finite fibres, mapping each class onto $F$; each class $V$ carries a linear or circular order, definable over the code of $V$ and minimal over it | ibid., §6.3 (Claims 3, 4) and the summary opening §6.4 | yes |
| (D) | If $V$ is a minimal linear (circular) order over $e$, then for every type over $e$ of $n$-tuples increasing (in cyclic order) and all open intervals $I_1<\dots<I_n$ of $V$ there is a realisation in $I_1\times\dots\times I_n$ | ibid., Prop. 3.12 and 4.5 (minimal orders are dense without endpoints by Definitions 3.2, 4.3 and Lemma 3.3 there) | yes |
| (DM) | If $m$ is large, $P\le S_m$ and $[S_m:P]<\min(\binom mr,\frac12\binom m{m/2})$ with $r\le m/2$, then $P\supseteq\operatorname{Alt}(m\setminus\Delta)$ for some $\lvert\Delta\rvert<r$ | Dixon–Mortimer, *Permutation Groups*, Theorem 5.2B | no, quoted from memory |
| | finite product Ramsey theorem; continuous surjections of Polish groups are open; countable-index closed subgroups of Polish groups are open | textbook | |

The rank-1 classification (U) is the only deep input about unstable structures. Coordinatisation (Lemma 6.3) is related to Onshuus–Simon,
[arXiv:2107.02727](https://arxiv.org/abs/2107.02727), Theorem 3.3, which assumes finite homogeneity; reducts need not be finitely homogenisable for all we know, so a separate proof is given.

**What replaces stability.** (1) Every definable dense order has an interval which is a *single* $G_{(A)}$-orbit isomorphic to an interval of $\mathbb Q$ (Lemma 3.1). So definable cuts are realised, and two
orders never interact except through $\operatorname{dcl}$. (2) Polynomial growth of the number of types over $n$ points replaces definability of types by Morley rank. (3) Finite supports replace the rest.

---

## 1. Setting

$G=\operatorname{Aut}(\mathbb Q;<)$; for finite $A\subset\mathbb Q$, $G_{(A)}$ is the pointwise stabiliser. The components of $\mathbb Q\setminus A$ are the *gaps* of $A$.

**1.1.** *(a) $\langle G_{(A)},G_{(B)}\rangle=G_{(A\cap B)}$. (b) Every open subgroup of $G$ is $G_{(A)}$ for a unique finite $A$. (c) $G_{(A)}$ has no proper open subgroup of finite index.*

*Proof.* (a) All three groups contain $G_{(A\cup B)}$ and are products over the gaps of $A\cap B$, so assume $A\cap B=\emptyset$ and induct on $|A|+|B|$; if $A$ or $B$ is empty there is nothing to prove. Let $a=\max(A\cup B)$, say $a\in A$, $A^-=A\setminus a$,
$p=\max A^-$ ($-\infty$ if empty). Let $K$ be the generated group and $K_0=K\cap G_{(A^-)}\supseteq G_{(A)}\cup G_{(A^-\cup B)}$. The $K_0$-orbit of $a$ contains $(\max(p,\max B),\infty)$. If $a'>a$ is in it, a conjugate of $G_{(A)}$ shows $G_{(A^-\cup a')}\le K_0$,
which is transitive on $(p,a')\ni a$. So the orbit is $(p,\infty)$, and since $G_{(A)}\le K_0$, $K_0=G_{(A^-)}$. Apply induction to $A^-,B$. (b) By (a) an open $O$ has a least $A$ with $G_{(A)}\le O$; $O$ preserves $A$ setwise, hence pointwise. (c) follows from (b). $\square$

Let $\mathfrak E$ be the class of closed subgroups $H\le\operatorname{Sym}(M)$, $M$ countable, together with a continuous homomorphism $G\to H$ through which $G$ has finitely many orbits on $M$ (then on every $M^n$, see 1.2).
$H^{eq}$ denotes the canonical structure of $H$ with imaginaries: a *sort* is an $H$-set with open stabilisers that is a finite union of $H$-orbits; each is a quotient of an $H$-invariant subset of some $M^n$ by an $H$-invariant equivalence relation. "Element" means element of a sort; finite tuples are elements.
"Definable over $b$" means $H_b$-invariant, $a\equiv_ba'$ means conjugate under $H_b$. $\operatorname{dcl}(b)$, $\operatorname{acl}(b)$ are the sets of elements with trivial, finite $H_b$-orbit. $H_{(S)}$ is the pointwise stabiliser of $S$, and $H|_S$ the group induced on an invariant $S$.

**1.2. Supports.** By 1.1, for each element $x$ there is a finite $\operatorname{supp}(x)\subset\mathbb Q$ with $G_x=G_{(\operatorname{supp}x)}$, and $\operatorname{supp}(gx)=g\operatorname{supp}(x)$. Each $G$-orbit is $\cong[\mathbb Q]^k$ (increasing $k$-tuples), so $G_{(A)}$ has finitely many orbits on finite products of sorts, each sort is a finite union of $G$-orbits, and
only finitely many elements of a sort have support inside a given finite set. An $H_b$-orbit that is finite is fixed pointwise by $G_{(\operatorname{supp}b)}$, so
$$x\in\operatorname{acl}(b)\ \Rightarrow\ \operatorname{supp}(x)\subseteq\operatorname{supp}(b).\tag{1}$$
If $a\in H^{eq}$ and $Q$ is a finite set of elements with $\ell=|\bigcup_{q\in Q}\operatorname{supp}q|$, then the number of $H_{(Q)}$-orbits on $Ha$ is at most $c(2\ell+1)^d$, where $d=\max_{h}|\operatorname{supp}(ha)|$ and $c$ is the number of $G$-orbits on $Ha$. (2)
Indeed a $G_{(\cup\operatorname{supp}q)}$-orbit is determined by the $G$-orbit and the position of the support relative to $\ell$ points.

**1.3. Interpretations.** If $M$ is interpreted in $(\mathbb Q;<)$ with parameters $e=(e_1<\dots<e_r)$, then $G_{(e)}$ acts on $M$. Identify each of the $r+1$ gaps of $e$ with $\mathbb Q$ and let $G$ act diagonally. This gives $G\to G_{(e)}\to\operatorname{Aut}(M)$, continuous, with finitely many orbits on $M^n$ for all $n$.
So $\operatorname{Aut}(M)\in\mathfrak E$, and *every closed $H$ with $\operatorname{Aut}(M)\le H\le\operatorname{Sym}(M)$ is in $\mathfrak E$.* Nothing else about $M$ is used.

**1.4. Rank.** *Every $H\in\mathfrak E$ has finite rank and is NIP.* Recall (definition 2.1 of arXiv:1807.07102): $\operatorname{rk}(D)\ge1$ iff $D$ is infinite; $\operatorname{rk}(D)\ge n+1$ iff there are definable (with parameters, in $H^{eq}$) $\pi:D_1\to D$ with finite fibres and $f:D_1\to D_2$ with $D_2$ infinite and $\operatorname{rk}f^{-1}(d)\ge n$ for all $d\in D_2$.
Claim: if $D$ is definable over $w$, $\operatorname{rk}(D)\ge n$, and $S\supseteq\operatorname{supp}(w)$ is finite, some $a\in D$ has $|\operatorname{supp}(a)\setminus S|\ge n$. Case $n\le1$: 1.2. Step: let $w'$ be parameters for $D_1,D_2,\pi,f$, $S'=S\cup\operatorname{supp}(w')$, $d\in D_2$ with $\operatorname{supp}(d)\not\subseteq S'$,
and by induction $c\in f^{-1}(d)$ with $|\operatorname{supp}(c)\setminus(S'\cup\operatorname{supp}d)|\ge n$. As $d\in\operatorname{dcl}(w'c)$, (1) gives $\operatorname{supp}(d)\subseteq S'\cup\operatorname{supp}(c)$, so $|\operatorname{supp}(c)\setminus S'|\ge n+1$. For $a=\pi(c)$, $c\in\operatorname{acl}(w'a)$, so $\operatorname{supp}(c)\setminus S'\subseteq\operatorname{supp}(a)$. $\square$
So $\operatorname{rk}(D)\le\max_{a\in D}|\operatorname{supp}a|$. NIP follows from (2): a formula with IP has $2^m$ types over suitable sets of $m$ parameters, for all $m$.

We write $a\perp_eb$ for independence and use (R) freely. In particular: given $a,e$ and finite $b$ there is $a'\equiv_ea$ with $a'\perp_eb$.

---

## 2. Reduction to isolation; Theorem B

Let $M$ be infinite as in Theorem T, and let $X$ be the set of closed groups $H$ between $\operatorname{Aut}(M)$ and $\operatorname{Sym}(M)$. Let $E_n(H)$ be the orbit equivalence relation of $H$ on $M^n$; for each $n$ it takes finitely many values, and $H$ is determined by $(E_n(H))_n$. Write $K_i\to H$ if for each $n$, $E_n(K_i)=E_n(H)$ for large $i$.

**2.1.** *Every sequence in $X$ has a convergent subsequence.* By a diagonal argument pass to a subsequence with $E_n(K_i)$ eventually constant, $=E_n$. The system $(E_n)$ is compatible with restriction and permutation of coordinates and has the extension property (if $tE_nt'$ and $s\in M$ there is $s'$ with $ts\,E_{n+1}\,t's'$), as these hold for $K_i$, $i$ large. By back-and-forth the closed group preserving all classes has orbit relations $E_n$.

So if $X$ is infinite there are pairwise distinct $K_i\to H$, $K_i\neq H$. Hence Theorem T follows from

> **(Above)** If $K_i\to H$, $K_i\ge H$, then $K_i=H$ for large $i$. **(Below)** If $K_i\to H$, $K_i\le H$, then $K_i=H$ for large $i$.

Given $K_i\to H$ let $L_i$ be the closed group generated by $K_i\cup H$. If $E_n(K_i)=E_n(H)$, then $E_n(L_i)=E_n(H)$. So $L_i\to H$; by (Above) $K_i\le H$ for large $i$, and by (Below) $K_i=H$.

**2.2. Theorem B.** *Let $J$ and $T$ be $G$-sets with open stabilisers, $J$ with finitely many orbits, $T\to J$ a $G$-map onto with finite fibres $F_t$. Let $c\subset\mathbb Q$ be finite. Then $\Pi=\prod_{t\in J}\operatorname{Sym}(F_t)$ has only finitely many closed subgroups normalised by $G_{(c)}$.*

This is Theorem B of `../thomas/PROOF.md`, §2, whose proof uses only $G$ and has been checked by two (AI) referees. For completeness here is the proof.
By 1.1(c) $G_t$ acts trivially on $F_t$. So for some $N$ and finite groups $\Phi_0,\dots,\Phi_N$, $\Pi=\prod_{|A|\le N}\Phi_{|A|}$, $A$ ranging over subsets of $\mathbb Q$ of size at most $N$, with $(gx)(gA)=x(A)$. Let $E\le\Pi$ be closed and $G_{(c)}$-invariant. Call $x$ *canonical over* a finite $C$ if $x(A)$ depends only on $A\cap C$ and the numbers $|A\cap U|$, $U$ a gap of $C$.
*Pull-backs:* if $e:\mathbb Q\to\mathbb Q$ is an order embedding fixing $c$ and $x\in E$, then $x^e(A):=x(eA)$ defines an element of $E$ (on finitely many $A$, $e$ agrees with some $g\in G_{(c)}$; $E$ is closed).
*Canonisation:* for $x\in E$ and finite $C\supseteq c$ there is $y\in E$ canonical over $C$ with $y(A)=x(A)$ for $A\subseteq C$. (Product Ramsey theorem in the gaps of $C$, pull back by elements of $G_{(C)}$, and compactness.) So $E$ is the closure of the set of its elements canonical over some finite $C\supseteq c$.
Let $\Theta$ be the set of $x\in\Pi$ canonical over $c\cup E_0$ for some $E_0$ with $|E_0|\le2N$; it has finitely many $G_{(c)}$-orbits. *Claim:* every $y\in E$ canonical over $C$ is a finite product of elements of $(E\cap\Theta)^{\pm1}$. So $E$ is determined by $E\cap\Theta$, a union of $G_{(c)}$-orbits, and the theorem follows.

*Step 1.* Put $C'=C\setminus c$. Suppose $y(A)=1$ whenever $|A\cap C'|<k$. For $I\subseteq C'$, $|I|=k$, let $e_I$ be an order embedding fixing $c\cup I$, mapping each gap of $C$ into itself and each $p\in C'\setminus I$ into the gap immediately to its right; $y_I:=y^{e_I}\in E$. Then $e_I(A)\cap C'=A\cap I$, so $y_I(A)=1$ unless $I\subseteq A$; $y_I(A)=y(A)$ if $A\cap C'=I$; and $y_I$ is canonical over $C$.
So $y\prod_Iy_I^{-1}$ is trivial at all $A$ with $|A\cap C'|\le k$. Iterate for $k=0,\dots,N$: $y$ is a product of elements $y_I^{\pm1}$.

*Step 2.* Let $z=y_I$, $|I|\le N$. Call *cells* the maximal convex subsets of $\mathbb Q\setminus(c\cup I)$ containing no point of $C'\setminus I$ except possibly as least element. $z(A)$ depends only on $A\cap(c\cup I)$ and the numbers of points of $A$ in the cells; call such elements cellular. The leftmost cell in each gap of $c\cup I$ is its base cell; number the other cells $1,2,\dots$ from left to right; the support $\sigma(A)$ is the set of non-base cells met by $A$. For a set $S$ of at most $N$ non-base cells let $\rho_S$ send each cell to the last cell in $S\cup\{\text{base}\}$
of its gap not to the right of it, and $r_S$ an order embedding fixing $c\cup I$ and mapping each cell $u$ into $\rho_S(u)$. For cellular $x\in E$, $x^{r_S}\in E$ is cellular and canonical over $c\cup I\cup\{\text{least elements of the cells in }S\}$, so it is in $\Theta$. Run through the $S$ by increasing $|S|$, then increasing sum of numbers, replacing $x$ (initially $z$) by $x(x^{r_S})^{-1}$. After step $S$, $x(A)=1$ whenever $\sigma(A)$ is $S$ or was treated earlier:
if $\sigma(A)=S$ then $x^{r_S}(A)=x(A)$. If $\sigma(A)=U$ was treated earlier, $x(A)=1$, and $\sigma(r_SA)=U'\subseteq S$; if $U'\ne S$ it was treated earlier and $x^{r_S}(A)=x(r_SA)=1$; if $U'=S$ then $|U|=|S|$ and $\rho_S:U\to S$ is a bijection not increasing numbers, so by the order of treatment it is the identity and $U=S$, a contradiction. At the end $x=1$. $\square$

---

## 3. Definable dense orders contain intervals of ℚ

**Lemma 3.1.** *Let $A_0\subset\mathbb Q$ be finite and let $(V,<)$ be an infinite dense linear order, $V$ a subset of a sort invariant under $G_{(A_0)}$, which also preserves $<$. Then there are a finite $A\supseteq A_0$, a gap $I$ of $A$, and $u<v$ in $V$ with $\operatorname{supp}(u),\operatorname{supp}(v)\subseteq A$, such that
$(u,v)_V=\{x_q:q\in I\}$, where $gx_q=x_{gq}$ for $g\in G_{(A)}$ and $q\mapsto x_q$ is a monotone bijection. The interval may be found inside any given nonempty open interval of $V$.*

*Proof.* Consider $A\supseteq A_0$ and $u<v$ in the given interval with supports in $A$; let $r$ be the maximum of $|\operatorname{supp}(z)\setminus A|$ for $z\in(u,v)_V$. Choose $(A,u,v)$ with $r$ least. $r\ge1$, since $(u,v)_V$ is infinite.

*$r=1$.* Suppose $r\ge2$. Take $y\in(u,v)_V$ with $\operatorname{supp}(y)\setminus A=\{c_1,\dots,c_r\}$, and disjoint open intervals $N_i\ni c_i$ with $N_i\cap A=\emptyset$. For $q\in\prod N_i$ let $y_q=gy$, where $g\in G_{(A)}$, $gc_i=q_i$; this is well defined, injective in $q$, and $y_q\in(u,v)_V$. By invariance the order of $y_q,y_{q'}$ depends only on the sign vector $\sigma\in\{-,0,+\}^r$ of $q'-q$. Let $P$ be the set of $\sigma\neq0$ with
$y_q<y_{q'}$. For each $\sigma\ne0$ exactly one of $\pm\sigma$ is in $P$, and by transitivity, if $\sigma,\tau\in P$ and $\sigma_i,\tau_i$ are opposite, any sign may be put at $i$ (elsewhere the obvious sum) to give an element of $P$. Reversing some $N_i$ in the notation, assume all unit vectors $\varepsilon_i\in P$. For $i\ne j$ write $i\gg j$ if $\varepsilon_i-\varepsilon_j\in P$. This is a tournament, and transitive, since from $\varepsilon_i-\varepsilon_j,\varepsilon_j-\varepsilon_l\in P$ we get
$\varepsilon_i-\varepsilon_l\in P$. Let $i=1$ be its largest element. Adding vectors $\varepsilon_1-\varepsilon_j$ and $\varepsilon_j$ we see that every $\sigma$ with $\sigma_1=+$ is in $P$. So $y_q<y_{q'}$ whenever $q_1<q_1'$. (`check_sign_lemma.py` checks this for $r\le3$.)

Take $u'=y_q<v'=y_{q'}$ with $q_1=q_1'=:c$ and $q_i\ne q_i'$ for $i\ge2$. Claim: $c\in\operatorname{supp}(z)$ for every $z\in(u',v')_V$. If not, some $g\in G$ fixes $A$, all $q_i,q'_i$ $(i\geq2)$ and $\operatorname{supp}(z)$ and moves $c$ to some $c^+\in N_1$, $c^+>c$. Then $gz=z$ and $gu'=y_{(c^+,q_2,\dots)}>v'$, so $z=gz>gu'>v'$, a contradiction.
Now for $A'=A\cup\operatorname{supp}(u')\cup\operatorname{supp}(v')\ni c$ all $z\in(u',v')_V$ have $|\operatorname{supp}(z)\setminus A'|\le r-1$, contradicting the choice of $r$.

*Conclusion.* Let $r=1$, $y\in(u,v)_V$, $\operatorname{supp}(y)\setminus A=\{c\}$, $N\ni c$ an open interval with $N\cap A=\emptyset$, and $y_q$ $(q\in N)$ as above, say increasing. Fix $p<p'$ in $N$ and let $z\in V$, $y_p<z<y_{p'}$. First, $\operatorname{supp}(z)\setminus A=\{q\}$ with $q\in[p,p']$: otherwise there is $g\in G_{(A)}$ fixing $\operatorname{supp}(z)$ with $g[p,p']\subset N$ disjoint from $[p,p']$ (move $[p,p']$
to the right, or to the left if $q\in N$, $q>p'$), and $z=gz$ would lie in the disjoint interval $(y_{gp},y_{gp'})$. Next, $y_a<z<y_{a'}$ for all $a<q<a'$ in $N$: suppose $z\ge y_{a'}$. As $z<y_{p'}$, $a'<p'$. Some $g\in G_{(A\cup q)}$ moves $a'$ to a point $b\in N$, $b>p'$, so $z=gz\ge y_b>y_{p'}$, a contradiction. The other case is symmetric.
For $q\in[p,p']$ let $Z_q$ be the set of $z\in V$ with $\operatorname{supp}(z)\setminus A=\{q\}$ and $y_a<z<y_{a'}$ for all $a<q<a'$ in $N$. It is finite and contains $y_q$. It is convex: if $w$ is between two of its elements, then $y_a<w<y_{a'}$ for all $a<q<a'$, so by the first statement (for $a,a'$ in place of $p,p'$) $\operatorname{supp}(w)\setminus A=\{q\}$. A finite convex subset of a dense order has at most one element. So $Z_q=\{y_q\}$, and
$(y_p,y_{p'})_V=\{y_q:p<q<p'\}$. Take $A\cup\{p,p'\}$ and $I=(p,p')$. $\square$

*Remark.* So $V$ has no $G_{(A_0)}$-invariant dense co-dense subset. In particular $(\mathbb Q;<)$ with a dense co-dense predicate is not interpretable in $(\mathbb Q;<)$. If $V$ is a dense *circular* order, apply the lemma to $V\setminus\{u_0\}$ with $A_0$ enlarged by $\operatorname{supp}(u_0)$.

**Lemma 3.2.** *Let $L\in\mathfrak E$ (or $L=H_s$ with $H\in\mathfrak E$) act on an infinite subset $F$ of a sort, preserving a dense linear order without endpoints and transitively on pairs $x<y$; or preserving a dense circular order and transitively on pairs $x\neq y$. Then $L|_F$ is dense in $\operatorname{Aut}(F,\text{order})$.*

*Proof.* Let $(u,v)_F=\{x_q\}$ be as in 3.1. Two increasing $m$-tuples lie in intervals (arcs, in the circular case with the first coordinate first) conjugate to $(u,v)_F$. Increasing $m$-tuples of $\{x_q:q\in I\}$ are conjugate under $G_{(A)}$. So $L$ is transitive on (cyclically) increasing $m$-tuples, for each $m$. $\square$

---

## 4. Pure sets

**Definition.** Let $H\in\mathfrak E$, $s\in H^{eq}$, $F$ an infinite $H_s$-orbit. $F$ is *pure over $s$* if the closure $\Lambda$ of $H_s|_F$ in $\operatorname{Sym}(F)$ is $\operatorname{Sym}(F)$ (*type Sym*), or $\operatorname{Aut}(F,<)$ for a dense linear order without endpoints (*linear type*), or $\operatorname{Aut}(F,C)$ for a dense circular order (*circular type*).
For finite $\Phi\subset F$ the finite orbits of $\Lambda_{(\Phi)}$ on $F$ are the points of $\Phi$; there are finitely many others, which we call the *pieces* of $F\setminus\Phi$ (cofinite set; open intervals; open arcs, or $F$ itself if $F$ is circular and $\Phi=\emptyset$). As in 1.1(a), $\langle\Lambda_{(\Phi)},\Lambda_{(\Phi')}\rangle=\Lambda_{(\Phi\cap\Phi')}$ in the linear case.

**Lemma 4.1.** *Let $F$ be pure over $s$, $b$ an element with $s\in\operatorname{dcl}(b)$, $F(b)=\operatorname{acl}(b)\cap F$. Then $F(b)$ is finite and the closure of $H_b|_F$ contains $\Lambda_{(F(b))}$. In the linear case $F(b)\subset\operatorname{dcl}(b)$.*

*Proof.* $F(b)$ is finite since $H_b$ has finitely many orbits on $F$. We show: *every $H_b$-invariant $R\subseteq F^n$ is $\Lambda_{(\Delta)}$-invariant for some finite $\Delta\subseteq F(b)$*. Apply this to the $H_b$-orbits on $F^n$ (all $n$) to get the lemma. Let $d=\max\{|\operatorname{supp}(hb)|:h\in H_s\}$.

*Linear case.* Let $J=(u,v)_F=\{x_q:q\in I\}$ be as in 3.1 for $A_0=\operatorname{supp}(s)$. For $h\in H_s$ the relation $hR$ is $H_{hb}$-invariant, hence invariant under $G_{(A\cup\operatorname{supp}(hb))}$, which induces on $J\cong I$ the group $\operatorname{Aut}(J,<)_{(\Delta)}$ with $\Delta=\{x_q:q\in I\cap\operatorname{supp}(hb)\}$, $|\Delta|\le d$. For all $u'<v'$ in $F$ some $h\in H_s$ maps $(u',v')_F$ onto $J$. So
for every interval $J'=(u',v')_F$, $R\cap J'^n$ is invariant under $\operatorname{Aut}(J',<)_{(\Delta)}$ for some $\Delta\subset J'$, $|\Delta|\le d$. Let $\Delta(J')$ be the least such $\Delta$ (it exists by 1.1(a)). If $J'\subseteq J''$ then $\Delta(J')\subseteq\Delta(J'')\cap J'$, since automorphisms of $J'$ extend to $J''$ by the identity. So for an increasing sequence of intervals with union $F$ the sets $\Delta(J')$ stabilise, with union $\Delta$, $|\Delta|\le d$, and
$R$ is $\operatorname{Aut}(F,<)_{(\Delta)}$-invariant. The least $\Delta$ with this property is $H_b$-invariant, as $H_b$ preserves $R$ and $<$. It is finite, so $H_b$ fixes it pointwise. The last statement is clear.

*Circular case.* Let $P$ be the closure of $H_b|_F$. For $u\in F$ the set $F\setminus u$ is pure of linear type over $(s,u)$, because $\Lambda_u$ is open in $\Lambda$. By the linear case $P\supseteq\Lambda_{(\Phi)}$ for some finite $\Phi\neq\emptyset$. If $P=\Lambda$ we are done. Otherwise let $\mathcal Q\neq\emptyset$ be the set of minimal finite $\Phi$ with $\Lambda_{(\Phi)}\le P$; all are nonempty. Distinct $\Phi,\Phi'\in\mathcal Q$ are disjoint, since for $w\in\Phi\cap\Phi'$ the statement on generated groups in $\Lambda_w$ gives
$\Lambda_{(\Phi\cap\Phi')}\le P$. If $\Phi\ne\Phi'$ and $|\Phi'|\ge2$, some $g\in\Lambda_{(\Phi)}\le P$ moves one point of $\Phi'$ and fixes the others; then $g\Phi'\in\mathcal Q$ meets $\Phi'$ and differs from it, a contradiction. So if $|\mathcal Q|\geq2$ then $P\supseteq\Lambda_w,\Lambda_{w'}$ with $w\ne w'$; so $P$ is transitive on $F$ and contains $\Lambda_w$, so $P=\Lambda$, a contradiction. So $\mathcal Q=\{\Phi\}$, $\Phi$ is $H_b$-invariant and finite, $\Phi\subseteq F(b)$ and $\Lambda_{(F(b))}\le\Lambda_{(\Phi)}\le P$.

*Type Sym.* Let $R\subseteq F^n$ be $H_b$-invariant and $U\subset F$ finite, $|U|=m$. For $\sigma\in\operatorname{Sym}(U)$ there is $h\in H_s$ with $h|_U=\sigma$, and $hR\cap U^n=\sigma(R\cap U^n)$. The set $hR\cap U^n$ depends only on the orbit of $hb$ under the pointwise stabiliser of $U\cup\{s\}$. By (2) the index of $\operatorname{Aut}(U;R\cap U^n)$ in $\operatorname{Sym}(U)$ is at most $c'm^d$, $c'$ independent of $U$. For large $m$, (DM) with $r=d+1$ gives $\Delta_U\subset U$, $|\Delta_U|\le d$, such that $\operatorname{Alt}(U\setminus\Delta_U)$ preserves $R\cap U^n$. As
$m\ge d+n+2$, $\operatorname{Alt}$ and $\operatorname{Sym}$ of $U\setminus\Delta_U$ have the same orbits on the relevant $n$-tuples; so $\operatorname{Sym}(U)_{(\Delta_U)}$ preserves $R\cap U^n$. Write $x\sim_Uy$ if $x=y$ or the transposition $(x\,y)$ preserves $R\cap U^n$. This is an equivalence relation with a class of size $\ge m-d>m/2$; now let $\Delta_U$ be the complement of that class. If $U\subseteq U'$ then $\sim_{U'}$ restricted to $U$ refines $\sim_U$, so $\Delta_U\subseteq\Delta_{U'}$. As $|\Delta_U|\le d$,
$\Delta=\bigcup_U\Delta_U$ is finite. All transpositions of $F\setminus\Delta$ preserve $R$, hence so does $\operatorname{Sym}(F)_{(\Delta)}$. $F\setminus\Delta$ is the unique cofinite class of an $H_b$-invariant equivalence relation, so $\Delta\subseteq F(b)$. $\square$

**4.2. Consequences.** Let $F$ be pure over $s$, $s\in\operatorname{dcl}(b)$.
(a) $F\cap\operatorname{acl}(s)=\emptyset$. For $f\in F\setminus F(b)$ the orbit $H_bf$ contains the piece of $F\setminus F(b)$ containing $f$, and $\operatorname{acl}(bf)\cap F=F(b)\cup\{f\}$ (the closure of $H_{bf}|_F$ is the stabiliser of $f$ in the closure of $H_b|_F$).
(b) *Exchange.* Let also $F'$ be pure over $y\in\operatorname{dcl}(b)$, $f\in F\setminus\operatorname{acl}(b)$, $f'\in F'\setminus\operatorname{acl}(b)$, $f'\in\operatorname{acl}(bf)$. Then $f\in\operatorname{acl}(bf')$.
*Proof.* Suppose not. $F(bf')\subseteq\operatorname{acl}(bf)\cap F=F(b)\cup\{f\}$, so $F(bf')=F(b)$. By (a) for $bf'$, $H_{bf'}f$ contains the piece $\Gamma$ of $F\setminus F(b)$ containing $f$, so $f'\in\operatorname{acl}(bf_1)$ for all $f_1\in\Gamma$. $H_b$ permutes the finitely many pieces, and $H_bf'$ is infinite; so there are infinitely many $f'_i\in H_bf'$ and a piece $\Gamma_1$ with $f'_i\in\operatorname{acl}(bf_1)$ for all $i$ and all $f_1\in\Gamma_1$. This contradicts finiteness of $\operatorname{acl}(bf_1)\cap F'$. $\square$

**Lemma 4.3 (matching).** *Let $F$ be pure over $s$, $F'$ pure over $y$, $s,y\in\operatorname{dcl}(b)$, $f\in F\setminus\operatorname{acl}(b)$, $f'\in F'\cap\operatorname{acl}(bf)$, $f'\notin\operatorname{acl}(b)$. Then $f'\in\operatorname{dcl}(s,y,f)$ and $f\in\operatorname{dcl}(s,y,f')$. Also, $F$ is of type Sym iff $F'$ is.*

*Proof.* If $f''\in F'\cap\operatorname{acl}(bf)\setminus\operatorname{acl}(b)$ then $f''\in\operatorname{acl}(bf')$ by exchange, so $f''=f'$ by 4.2(a). So $f'\in\operatorname{dcl}(bf)$, and symmetrically $f\in\operatorname{dcl}(bf')$; (3) this holds for any $b$ with the stated properties. So there is an $H_b$-equivariant bijection $\beta_b:H_bf\to H_bf'$ with $\beta_b(f)=f'$. Put $Z=(s,y)$. **It suffices to show $f'\in\operatorname{acl}(Zf)$**: then (3) with $b=Z$ gives the claim (note $\operatorname{acl}(Z)\subseteq\operatorname{acl}(b)$).

*Enlarging $b$.* We may add to $b$ the elements of $F(b)\cup F'(b)$, and any $u\in F\setminus\operatorname{acl}(bf)$: $f\notin\operatorname{acl}(bu)$ by 4.2(a), so $f'\notin\operatorname{acl}(bu)$ by exchange ($f\in\operatorname{acl}(bf')$). Similarly for $u'\in F'\setminus\operatorname{acl}(bf)$. So assume $F(b)\cup F'(b)\subseteq\operatorname{dcl}(b)$, and $F(b)\ne\emptyset$ ($F'(b)\neq\emptyset$) if $F$ ($F'$) is circular. Then $\Gamma=H_bf$ and $\Gamma'=H_bf'$ are pieces.
If $F$ is not of type Sym then $\Gamma$ carries an $H_b$-invariant linear order, so $H_b$ is not 2-transitive on $\Gamma\cong\Gamma'$; so $F'$ is not of type Sym. By symmetry this proves the last statement.

*Linear and circular types.* $\Gamma,\Gamma'$ are open intervals. For $x\in\Gamma$, $H_{bx}$ is transitive on $\Gamma_{>x}$, so whether $\beta_b(x)<\beta_b(x_1)$ for $x_1>x$ does not depend on $x_1$, nor on $x$. So $\beta_b$ is monotone, hence a homeomorphism for the order topologies. By 3.1 there is an interval $J=\{x_q:q\in I\}\subseteq\Gamma$, $I$ a gap of $A\supseteq\operatorname{supp}(b)$. As $H_b$ is transitive on $\Gamma$ and fixes $Z$, we may assume $f=x_p$, $p\in I$.
Let $y_q=\beta_b(x_q)$; $\{y_q:q\in I\}$ is an open interval of $F'$ and $gy_q=y_{gq}$ for $g\in G_{(A)}$. As $q\mapsto y_q$ is injective, $q\in\operatorname{supp}(y_q)$. Suppose $f'=y_p\notin\operatorname{acl}(Zf)$. By 4.1, $H_{Zf}$ is transitive on a neighbourhood of $y_p$ in $F'$. So there are $p'\neq p$ in $I$ and $h\in H_{Zf}$ with $hy_p=y_{p'}$. Put $b'=hb$ and $\beta'=h\beta_bh^{-1}:h\Gamma\to h\Gamma'$. This is an $H_{b'}$-equivariant homeomorphism between open intervals of $F$ and $F'$, and
$\beta'(x_p)=y_{p'}$. For $q\in I$ close to $p$, $\beta'(x_q)$ is close to $y_{p'}$, so $\beta'(x_q)=y_{\varphi(q)}$ with $\varphi(q)\in I$. By equivariance $\operatorname{supp}(y_{\varphi(q)})\subseteq A''\cup\{q\}$, $A''=A\cup\operatorname{supp}(b')$. So $\varphi(q)\in A''\cup\{q\}$; as $\varphi$ is injective, $\varphi(q)=q$ for all but finitely many $q$ close to $p$. Letting $q\to p$ through these, continuity of $\beta'$ and $\beta_b$ gives
$y_{p'}=\lim\beta'(x_q)=\lim y_q=y_p$, a contradiction.

*Type Sym.* For $b'\in H_Zb$ let $\beta_{b'}:F\setminus F(b')\to F'\setminus F'(b')$ be the corresponding bijection; $\beta_{b'}(x)$ is the only element of $F'\cap\operatorname{acl}(b'x)$ outside $\operatorname{acl}(b')$. Let $b',b''\in H_Zb$. (i) *If $x\in F\setminus\operatorname{acl}(b'b'')$ then $\beta_{b'}(x)=\beta_{b''}(x)$.* For $x'=\beta_{b'}(x)$ we have $x\in\operatorname{acl}(b'x')$, so $x'\notin\operatorname{acl}(b'b'')$. So $x_2=\beta_{b''}^{-1}(x')$ exists and is in $\operatorname{acl}(b'b''x)\setminus\operatorname{acl}(b'b'')$, so $x_2=x$ by 4.2(a).
(ii) *If $x\notin\operatorname{acl}(b')\cup\operatorname{acl}(b'')$ then $\beta_{b'}(x)=\beta_{b''}(x)$.* Choose $b'''\equiv_Zb$ with $b'''\perp_Zb'b''x$. Then $x\perp_{b'}b'''$ and $x\perp_{b''}b'''$, so $x\notin\operatorname{acl}(b'b''')\cup\operatorname{acl}(b''b''')$, and (i) applies twice. Now if $g\in H_{Zf}$ then $f\notin\operatorname{acl}(gb)$ and $gf'=\beta_{gb}(f)=\beta_b(f)=f'$. So $f'\in\operatorname{dcl}(Zf)$. $\square$

---

## 5. Primitive sets of rank 1

**Lemma 5.1.** *Let $H\in\mathfrak E$, $z\in H^{eq}$, $F$ an infinite $H_z$-orbit of rank 1 on which $H_z$ is primitive. Then the closure $L$ of $H_z|_F$ is one of: $\operatorname{Sym}(F)$; $\operatorname{Aut}(F,<)$ or $\operatorname{Aut}^{\pm}(F,<)$ (automorphisms and anti-automorphisms), $<$ a dense linear order; $\operatorname{Aut}(F,C)$ or $\operatorname{Aut}^{\pm}(F,C)$, $C$ a dense circular order.*

*Proof.* Consider $F$ as a structure with all $L$-invariant relations. It is ω-categorical, primitive, NIP by 1.4, and has rank 1, as its definable families are definable in $H^{eq}$. $G_{(\operatorname{supp}z)}$ acts on it.

*Stable case.* By (S), $F$ is strongly minimal, and a pure set unless its geometry is affine or projective over a finite field. The latter is impossible: let $e_1,\dots,e_n$ be independent; for each $I\subseteq\{1,\dots,n\}$ of odd size there is a point $p_I$ in the closure of $\{e_i:i\in I\}$ but of no proper subset (coefficients $1,-1,1,\dots$). So the $2n$-tuples $(e_1,\dots,e_n,p_{I_1},\dots,p_{I_n})$ lie in at least $2^{(n-1)n}$ orbits of $L$. But $H_z$ has at most $\exp(O(n\log n))$ orbits on $F^{2n}$, by 1.2: such a tuple is described up to $G_{(\operatorname{supp}z)}$ by the $G$-orbits of its entries and the order pattern of $O(n)$ rationals.

*Unstable case.* Take $W,\pi$ as in (U), a class $V$ of $W$ with code $e$, and $L_e\le L$, an open subgroup of finite index. $L_e$ contains the image of $G_{(A_0)}$, $A_0=\operatorname{supp}(z)$, by 1.1(c). $V$ is a dense linear or circular order preserved by $L_e$. Let $J=\{x_q:q\in I\}\subseteq V$ be an interval as in 3.1. Let $X$ be an $L_e$-orbit on (cyclically) increasing $n$-tuples of $V$. By (D), $X$ meets $I_1\times\dots\times I_n$ for intervals $I_1<\dots<I_n$ inside $J$. All increasing $n$-tuples in $J$ are conjugate under $G_{(A)}$. So $X$ is unique, and
$L_e|_V$ is dense in $\operatorname{Aut}(V,\text{order})$. If $\pi(v)=\pi(v')$, $v,v'\in V$, then $v'$ has finitely many conjugates under $L_{e,v}$, so $v'=v$. So $\pi|_V:V\to F$ is an $L_e$-equivariant bijection. Transport the order to $F$: the closed group $L_e$ is dense in, hence equal to, $\operatorname{Aut}(F,\text{order})$. This group has no proper open subgroup of finite index: for the linear order this is 1.1(c), and in the circular case such a subgroup contains all point stabilisers, hence everything. So $L_e$ equals the intersection of its conjugates in $L$ and is normal in $L$. For $l\in L$ the
image of the order under $l$ is invariant under $\operatorname{Aut}(F,\text{order})$, so it is the order or its reverse. $\square$

---

## 6. Coordinatisation

**Lemma 6.1.** *Let $z,e\in H^{eq}$ with $\operatorname{rk}(e/z)=1$. There are $z''\in\operatorname{acl}(z)$ with $z\in\operatorname{dcl}(z'')$ and $\bar e\in\operatorname{dcl}(z'',e)$ such that $\bar e\notin\operatorname{acl}(z)$ and the $H_{z''}$-orbit of $\bar e$ is pure over $z''$.*

*Proof.* Let $P=H_ze$, of rank 1. By (R) the relation $\operatorname{acl}(zx)=\operatorname{acl}(zx')$ is an equivalence relation $\sim$ on $P$ with finite classes, and $x'\in\operatorname{acl}(zx)\cap P$ implies $x\sim x'$. Let $\bar P=P/{\sim}$. An $H_z$-invariant equivalence relation on $\bar P$ with infinitely many classes has non-algebraic classes, which have rank 0 (R), so are finite, so it is equality. There are finitely many invariant equivalence relations on $\bar P$; let $E_0$ be the intersection of those with finitely many classes, $\varepsilon$ the class of $\bar e=e/{\sim}$, and $z'=(z,\varepsilon)$.
An $H_{z'}$-invariant equivalence relation on $\varepsilon$ is transported by $H_z$ to an $H_z$-invariant refinement of $E_0$, which is equality or $E_0$. So $H_{z'}$ is primitive on $\varepsilon\subset\bar P$, and 5.1 applies. If the closure is $\operatorname{Aut}^\pm$ of an order, let $o$ be the one of the two orders, an element of $H^{eq}$ algebraic over $z'$, and $z''=(z',o)$; otherwise $z''=z'$. Then the closure of $H_{z''}|_\varepsilon$ is $\operatorname{Sym}$ or $\operatorname{Aut}$ of an order. $\square$

**Lemma 6.2.** *If $a\notin\operatorname{acl}(z)$ there is $e\in\operatorname{acl}(az)$ with $\operatorname{rk}(e/z)=1$.*

*Proof.* Name $z$, i.e. replace $H$ by $H_z$, which is again in $\mathfrak E$, by the diagonal embedding of $G$ into $G_{(\operatorname{supp}z)}$ as in 1.3. Let $n=\operatorname{rk}(a)$. If $n=1$ take $e=a$. Let $n\ge2$.

*Step 1: there are $w,t$ with $a\perp w$, $t\in\operatorname{acl}(aw)\setminus\operatorname{acl}(w)$, and $F_w:=H_wt$ pure over $w$.* The orbit $D$ of $a$ has rank $n$. Take $D_1\xrightarrow{\pi}D$, $f:D_1\to D_2$ from the definition of $\operatorname{rk}(D)\ge n$, all definable over $w$. Take $\delta\in D_2\setminus\operatorname{acl}(w)$ and $c\in f^{-1}(\delta)$ with $\operatorname{rk}(c/w\delta)\ge n-1$. Conjugating, $\pi(c)=a$. Then $c\in\operatorname{acl}(aw)$, $\delta\in\operatorname{acl}(aw)$, and
$n\ge\operatorname{rk}(a/w)=\operatorname{rk}(a/w\delta)+\operatorname{rk}(\delta/w)\ge(n-1)+1$. So $\operatorname{rk}(a/w)=n$, i.e. $a\perp w$, and $\operatorname{rk}(\delta/w)=1$. Apply 6.1 to $(w,\delta)$: replace $w$ by $w''\in\operatorname{acl}(w)$ and $\delta$ by $t=\bar\delta$.

Let $\mathcal T$ be the $H$-orbit of $(t,w)$. For $(f,u)\in\mathcal T$, $F_u=H_uf$ is pure over $u$. Write $(f,u)\approx(f',u')$ if $f,f'\notin\operatorname{acl}(uu')$ and $f'\in\operatorname{acl}(uu'f)$. By 4.3 then $f'\in\operatorname{dcl}(uu'f)$, $f\in\operatorname{dcl}(uu'f')$, and $\approx$ is symmetric. More generally, (4) *if $f\in F_u\setminus\operatorname{acl}(b)$, $f'\in F_{u'}\setminus\operatorname{acl}(b)$, $u,u'\in\operatorname{dcl}(b)$ and $f'\in\operatorname{acl}(bf)$, then $(f,u)\approx(f',u')$.*

*Step 2: there is $(t',w')\equiv_a(t,w)$ with $w'\perp aw$ and $(t,w)\approx(t',w')$.* Choose $(t_i,w_i)\equiv_a(t,w)$, $i=0,\dots,n$, with $w_i\perp_aw_0\cdots w_{i-1}$. Then $\operatorname{rk}(\bar w/a)=\sum\operatorname{rk}(w_i/a)=\sum\operatorname{rk}(w_i)\ge\operatorname{rk}(\bar w)$ for $\bar w=(w_0,\dots,w_n)$, so $a,w_0,\dots,w_n$ are independent. As $t_i\in\operatorname{acl}(aw_i)$, $\operatorname{rk}(t_i/\bar w)=\operatorname{rk}(t_i/w_i)=1$, while $\operatorname{rk}(t_0\cdots t_n/\bar w)\le\operatorname{rk}(a/\bar w)=n$. So for some $i$, $t_i\in\operatorname{acl}(\bar wt_0\cdots t_{i-1})$. Let $k<i$ be least with
$t_i\in\operatorname{acl}(\bar wt_0\cdots t_k)$ and $b=(\bar w,t_0,\dots,t_{k-1})$. Then $t_i,t_k\notin\operatorname{acl}(b)$, so $(t_k,w_k)\approx(t_i,w_i)$ by (4). Conjugating over $a$ we may take $(t_k,w_k)=(t,w)$; put $(t',w')=(t_i,w_i)$.

*Step 3: an equivalence relation.* Define $(f,u)\,\mathcal R\,(f',u')$ if there is $(f^\circ,u^\circ)\in\mathcal T$ with $u^\circ\perp ff'uu'$, $f^\circ\approx f$, $f^\circ\approx f'$ (parameters $u$ suppressed). Clearly $\mathcal R$ is $H$-invariant and symmetric.
By Step 2 (as $\mathcal T$ is one orbit, and $t'\in \operatorname{acl}(aw')$, $w\perp aw'$) every $(f,u)\in\mathcal T$ has $(f',u')\approx(f,u)$ with $u'\perp fu$, and by extension $(f',u')$ can be chosen with $u'$ independent from any given further finite set as well. So $\mathcal R$ is reflexive.

*Claim.* If $(f,u)\mathcal R(f',u')$, $u^*\perp ff'uu'$ and $f^*\approx f'$, then $f^*\approx f$. Proof: let $(f^\circ,u^\circ)$ witness $\mathcal R$. Replacing $(f^*,u^*)$ by a conjugate over $ff'uu'$ we may assume $u^*\perp ff'uu'f^\circ u^\circ$. We have $f'\notin\operatorname{acl}(u'u^\circ)$ and $u^*\perp f'u'u^\circ$, so $f'\notin\operatorname{acl}(u'u^\circ u^*)$. Over $u'u^\circ u^*$ the elements $f^\circ,f',f^*$ are interalgebraic, so by (4) $f^\circ\approx f^*$. Next $f^\circ\notin\operatorname{acl}(u^\circ u)$ and
$u^*\perp f^\circ u^\circ u$, so $f^\circ\notin\operatorname{acl}(u^\circ uu^*)$; over this set $f,f^\circ,f^*$ are interalgebraic, so $f\approx f^*$ by (4).

*Transitivity.* Let $(f,u)\mathcal R(f',u')\mathcal R(f'',u'')$. Choose $f^*\approx f'$ with $u^*$ independent from $ff'f''uu'u''$. By the claim $f^*\approx f$ and $f^*\approx f''$. So $\mathcal R$ is an equivalence relation.

*Step 4.* If $(f,u)\mathcal R(g,u)$ then $f,g\in\operatorname{dcl}(uu^*f^*)\cap F_u$, both $\approx f^*$, and $f=g$ by 4.2(a) for $b=(u,u^*)$. Let $e$ be the $\mathcal R$-class of $(t,w)$. So $t\in\operatorname{dcl}(w,e)$, and $e\notin\operatorname{acl}(w)$. We have $(t,w)\mathcal R(t',w')$: choose $t^*\approx t'$ with $w^*\perp tt'ww'$; as $t'\notin\operatorname{acl}(ww')$, $t'\notin\operatorname{acl}(ww'w^*)$, over which $t,t',t^*$ are interalgebraic, so $t^*\approx t$ by (4). Hence $e\in\operatorname{dcl}(tw)\cap\operatorname{dcl}(t'w')\subseteq\operatorname{acl}(aw)\cap\operatorname{acl}(aw')=\operatorname{acl}(a)$, since
$w\perp_aw'$. As $a\perp w$, $e\perp w$, so $\operatorname{rk}(e)=\operatorname{rk}(e/w)$, which is $\ge1$ since $e\notin\operatorname{acl}(w)$, and $\le\operatorname{rk}(t/w)=1$ since $e\in\operatorname{dcl}(tw)$. $\square$

**Definition.** $b\in H^{eq}$ is *chained* if there are $*=\zeta_0,\zeta_1,\dots,\zeta_K=b$ ($*$ fixed by $H$) with $\zeta_i\in\operatorname{dcl}(\zeta_{i+1})$ such that $H_{\zeta_i}\zeta_{i+1}$ is finite, or infinite and pure over $\zeta_i$.

**Lemma 6.3.** *For every finite tuple $a$ there is a chained $b$ with $a\in\operatorname{dcl}(b)$.*

*Proof.* Let $z$ be chained and $a\notin\operatorname{acl}(z)$. Take $e$ from 6.2, and $z'',\bar e$ from 6.1. $z''$ is chained (finite step) and so is $(z'',\bar e)$. As $z''\in\operatorname{acl}(z)$, $\bar e\in\operatorname{acl}(az'')$ and $\operatorname{rk}(\bar e/z'')=1$, $\operatorname{rk}(a/z''\bar e)=\operatorname{rk}(a/z)-1$. Starting with $z=*$ we reach a chained $z$ with $a\in\operatorname{acl}(z)$; then $b=(z,a)$ is chained. $\square$

**Lemma 6.4 (triviality).** *Let $F$ be pure over $s$, $B$ a finite set of chained elements and $f\in F\cap\operatorname{acl}(sB)$. Then $f\in\operatorname{dcl}(s,b)$ for some $b\in B$.*

*Proof.* List the members of the chains of the elements of $B$, one chain after the other, as $\zeta_1,\zeta_2,\dots$. $f\notin\operatorname{acl}(s)$. Let $i$ be least with $f\in\operatorname{acl}(s\zeta_1\cdots\zeta_i)$ and $Z=(s,\zeta_1,\dots,\zeta_{i-1})$. Then $\zeta_i\notin\operatorname{acl}(Z)$, so $\zeta_i$ lies in a set pure over its predecessor $y\in\operatorname{dcl}(Z)$. By exchange and 4.3 (with $b=Z$), $f\in\operatorname{dcl}(s,y,\zeta_i)=\operatorname{dcl}(s,\zeta_i)$. $\square$

**Lemma 6.5.** *Let $L=H_z$, $F$ an infinite $L$-orbit on which $L$ is 4-transitive. Then $F$ is pure over $z$ of type Sym.*

*Proof.* Name $z$. Let $a\in F$; $a\notin\operatorname{acl}(\emptyset)$. By 6.2 there is $e\in\operatorname{acl}(a)$, $\operatorname{rk}(e)=1$. Let $Z=Le$ and $Z(x)=\operatorname{acl}(x)\cap Z$, finite and nonempty for $x\in F$. Take $a'\equiv a$, $a'\perp a$; then $a'\ne a$ and $Z(a)\cap Z(a')\subseteq\operatorname{acl}(\emptyset)\cap Z=\emptyset$. By 2-transitivity $Z(x)\cap Z(x')=\emptyset$ for all $x\neq x'$. So $a\in\operatorname{dcl}(e)$ and $\operatorname{rk}(F)=1$. $L$ is primitive on $F$. Of the groups in 5.1 only $\operatorname{Sym}(F)$ is 4-transitive. $\square$

---

## 7. Towers

Let $H\in\mathfrak E$ act on $M$. By 6.3 for representatives of the $H$-orbits on $M$ there are finitely many $H$-orbits $T_0,\dots,T_{l-1}\subset H^{eq}$ such that, with $S_0=\{*\}$, $S_{m+1}=S_m\cup T_m$ (disjoint): there is an $H$-map $\pi$ from $T_m$ onto an $H$-orbit $B_m\subseteq S_m$ whose fibres $F_t$ $(t\in B_m)$ are all finite (*finite type*) or all infinite and pure over $t$ (*infinite type*); every element of $S=S_l$ is chained, by its iterated images under $\pi$; and there is an $H$-map from an invariant part of $S$ onto $M$.
(List the orbits of the members of the chains, omitting repetitions and keeping $\pi$ of the first occurrence. The last chain element for $a$ is $(z,a)$, so different orbits of $M$ use different last orbits.) We call this a *tower* for $H$.

**7.1.** *Suppose $S'$ is an invariant subset of a sort and $H|_{S'}$ is closed in $\operatorname{Sym}(S')$. Then for every finite tuple $a$, $H_a|_{S'}$ is open and closed in $H|_{S'}$. If $C$ is finite and $a,a'$ are finite tuples with $(u,a)\equiv_C(u,a')$ for all finite $u\subset S'$, then some element of $H_{(S'\cup C)}$ maps $a$ to $a'$.*

*Proof.* $H\to H|_{S'}$ is a continuous surjection of Polish groups, so it is open. Let $k\in H_{(C)}$, $ka=a'$, and let $Q$ be the stabiliser of $a'$ in $H_{(C)}$; $Q|_{S'}$ is open, hence closed, in $H|_{S'}$. For finite $u\subset S'$ there is $k_u\in H_{(C)}$ fixing $u$ with $k_ua=a'$. Then $k_uk^{-1}\in Q$ agrees with $k^{-1}$ on $ku$. So $k^{-1}|_{S'}\in Q|_{S'}$; take $q\in Q$ with $q|_{S'}=k^{-1}|_{S'}$. Then $qk$ fixes $S'\cup C$ and maps $a$ to $a'$. $\square$

**Lemma 7.2 (infinite type).** *Let $S'$ be a finite union of orbits of chained elements with $H|_{S'}$ closed, $T$ an orbit disjoint from $S'$, $\pi:T\to B\subseteq S'$ an $H$-map onto an orbit with all $F_t$ infinite and pure over $t$. Let $\bar s$ be a finite set of chained elements and $Y_{\bar s}$ the closure of $H_{(S'\cup\bar s)}|_T$ in $\operatorname{Sym}(T)$. Exactly one of the following holds.*

*(i) For every $f\in T$ there is $b\in S'$ with $f\in\operatorname{dcl}(\pi(f),b)$; then $Y_{\bar s}=1$.*

*(ii) $T\cap\operatorname{acl}(S')=\emptyset$. For $f,f'\in T$ write $f\approx f'$ if $f'\in\operatorname{dcl}(\pi(f),\pi(f'),f)$. This is an equivalence relation. If $f\approx f'$ for some $f\in F_t$, $f'\in F_{t'}$, then $\approx$ is a bijection $F_t\to F_{t'}$, preserving or reversing the orders if the type is linear or circular; $\approx$ is equality on each $F_t$. $T_*=T\cap\operatorname{acl}(S'\cup\bar s)$ is a union of finitely many $\approx$-classes, fixed pointwise by $Y_{\bar s}$. $Y_{\bar s}$ consists of all permutations of $T$ preserving each $F_t$ with its order (if any) and $\approx$, and
fixing $T_*$ pointwise. So topologically $Y_{\bar s}\cong\prod_\lambda\Lambda^\lambda_{(\Phi_\lambda)}$, where $\lambda$ runs over the classes of $t$'s with matched fibres, $\Lambda^\lambda$ is $\operatorname{Sym}(F_t)$ or $\operatorname{Aut}(F_t,\text{order})$ for one $t\in\lambda$, $\Phi_\lambda = T_*\cap F_t$ is finite, and empty if $\bar s=\emptyset$.*

*Proof.* If $f\in T\cap\operatorname{acl}(S')$ then 6.4 gives $f\in\operatorname{dcl}(\pi(f),b)$, $b\in S'$; as $T$ is an orbit, (i) holds. Assume (ii). By 4.3 with $b=(t,t')$, $\approx$ is symmetric. If $f\approx f'\approx f''$ then $f''\in\operatorname{acl}(\pi f,\pi f',\pi f'',f)$ and 4.3 gives $f\approx f''$. If $f\approx f'$ in the same $F_t$ then $f=f'$ by 4.2(a). $F_t\cap\operatorname{acl}(t,t')=\emptyset$, so by 4.1 the closures of $H_{tt'}|_{F_t}$ and $H_{tt'}|_{F_{t'}}$ are the full groups $\Lambda$; so one pair $f\approx f'$ gives an $H_{tt'}$-equivariant bijection $F_t\to F_{t'}$. The order of $F_{t'}$ transported to $F_t$ is
$\operatorname{Aut}(F_t,\text{order})$-invariant, so it is the order of $F_t$ or its reverse.

*$T_*$.* It is clearly $\approx$-saturated, and by 6.4 every $f\in T_*$ is in $\operatorname{dcl}(\pi(f),b)$ with $b\in\bar s$; so $H_{(S'\cup\bar s)}$ fixes $T_*$ pointwise. Fix $b\in\bar s$ with chain $\zeta_0,\dots,\zeta_K=b$. For $f\in T_*\cap\operatorname{dcl}(\pi f,b)$ let $i$ be least with $f\in\operatorname{acl}(\pi f,\zeta_i)$; $i\ge1$. Claim: any two such $f,f'$ with the same $i$ are $\approx$-equivalent; so $T_*$ has at most $\sum_bK_b$ classes. Let $t=\pi f$, $t'=\pi f'$. By minimality $\zeta_i\notin\operatorname{acl}(t,\zeta_{i-1})$, so $\zeta_i$ is in a set pure over $\zeta_{i-1}$ and by exchange $\zeta_i\in\operatorname{acl}(t,\zeta_{i-1},f)$. So
$f'\in\operatorname{acl}(t,t',\zeta_{i-1},f)$. If $f\in\operatorname{acl}(t,t',\zeta_{i-1})$, 6.4 gives $f\in\operatorname{dcl}(t,t')$, contradicting (ii), or $f\in\operatorname{dcl}(t,\zeta_{i-1})$, contradicting minimality; the same for $f'$. So 4.3 with $b=(t,t',\zeta_{i-1})$ gives $f\approx f'$.

*Description of $Y_{\bar s}$.* Let $Y^+$ be the group of permutations described. Clearly $Y_{\bar s}\le Y^+$, and $Y^+$ is closed. Let $y\in Y^+$ and $E\subset T$ finite; we find $h\in H_{(S'\cup\bar s)}$ agreeing with $y$ on $E$. Let $f_1,\dots,f_r$ represent the $\approx$-classes met by $E\setminus T_*$, $f_j'=yf_j$, $t_j=\pi(f_j)$. If $h$ maps each $f_j$ to $f'_j$ then $h=y$ on $E$. Suppose $g\in H_{(S'\cup\bar s)}$ maps $f_i$ to $f_i'$ for $i<j$. Let $\Phi=F_{t_j}\cap\operatorname{acl}(S'\cup\bar s\cup\{f'_i:i<j\})$. By 6.4 (the $f_i'$ are chained) and (ii),
$\Phi$ consists of $T_*\cap F_{t_j}$ and the points of $F_{t_j}$ that are $\approx f_i'$ for some $i<j$; it is finite. Neither $gf_j$ nor $f_j'$ is in $\Phi$. They are in the same piece of $F_{t_j}\setminus\Phi$: $g$ and $y$ preserve the order, fix $T_*$, and if $\varphi\in\Phi$ is $\approx f'_i$, then $\varphi=g\varphi_0=y\varphi_0$ for the $\varphi_0\in F_{t_j}$ with $\varphi_0\approx f_i$; so $gf_j$ and $yf_j$ have the same position relative to $\Phi$. By 4.1, for each finite $C\subset S'\cup\bar s\cup\{f_i':i<j\}$ containing $t_j$, $gf_j$ and $f'_j$ are conjugate under $H_{(C)}$. By 7.1 some element of $H_{(S'\cup\bar s)}$ fixing
$f'_i$ $(i<j)$ maps $gf_j$ to $f_j'$. Induction on $j$. The last statement follows, as an element of $Y^+$ is given by an arbitrary choice of an element of $\Lambda^\lambda_{(\Phi_\lambda)}$ on one fibre for each $\lambda$. $\square$

**7.3.** Which of (i), (ii) holds, and $\approx$, are determined by the $H$-orbits on pairs from $S'\cup T$: $f\in\operatorname{dcl}(t,b)$, $t=\pi f$, iff no $f_1\in F_t\setminus f$ has $(f_1,b)$ in the orbit of $(f,b)$; $f\approx f'$ iff no $f_1'\in F_{\pi f'}\setminus f'$ has $(f,f_1')$ in the orbit of $(f,f')$.

---

## 8. The groups induced on the levels of a tower are closed

This replaces Lemma 3.1 of the stable proof (stable embeddedness).

**Proposition 8.1.** *For a tower of $H\in\mathfrak E$, every $H|_{S_m}$ is closed in $\operatorname{Sym}(S_m)$. The same holds for $H_{(\bar s)}|_{S_m}$, $\bar s$ finite.*

*Proof.* The second statement follows from the first by 7.1. Induction on $m$; $m=0$ is trivial. Let $S'=S_m$, $T=T_m$, $R=H|_{S'}$ closed, $L$ the closure of $H|_{S'\cup T}$. $L$ maps onto $R$ (its image is in the closure of $R$). Let $V$ be the kernel of $L\to R$, viewed as a closed subgroup of $\operatorname{Sym}(T)$. If $v\in V$ and $e$ is a finite tuple in $T$, then $(u,e)\equiv(u,ve)$ for all finite $u\subset S'$, so by 7.1 some element of $H_{(S')}$ maps $e$ to $ve$. So
$$V\text{ is the closure of }H_{(S')}|_T.\tag{5}$$
For a finite tuple $a$ of $H^{eq}$ let $P_a$ be the closure of $H_a|_{S'\cup T}$. **Claim: $P_a$ is open in $L$.** It suffices that $P_a\cap V$ is open in $V$: $P_a|_{S'}\supseteq H_a|_{S'}$ is open in $R$, so $P_aV$ is open in $L$, and $[P_aV:P_a]=[V:P_a\cap V]$ is countable; a closed subgroup of countable index is open.

*Claim for infinite type.* By 6.3, $a\in\operatorname{dcl}(b)$ with $b$ chained, and $P_b\le P_a$; so let $a$ be chained. $P_a\cap V$ contains the group $Y_{\{a\}}$ of 7.2, and $V=Y_\emptyset$ by (5). In case (i) $V=1$. In case (ii) $Y_{\{a\}}$ is the pointwise stabiliser in $V$ of a finite set, one element from each $\approx$-class in $T_*$, so it is open.

*Claim for finite type.* $V$ is a compact subgroup of $\prod_{t\in B_m}\operatorname{Sym}(F_t)$ normalised by $G$. $V^a:=P_a\cap V$ is closed and normalised by $H_a$, so by $G_{(c)}$, $c=\operatorname{supp}(a)$. Suppose $V^a$ is not open in $V$, i.e. $[V:V^a]=\infty$. By Theorem B there are finitely many closed $G_{(c)}$-invariant groups between $V^a$ and $V$, so there are two of them, $E<E'$, with none in between and $[E':E]=\infty$.

There is $y\in E'$ with $E\cdot gyg^{-1}\neq Ey$ for some $g\in G_{(c)}$. Otherwise every open subgroup $O$ of $E'$ containing $E$, being a union of cosets $Ey$, is $G_{(c)}$-invariant and closed, so $O\in\{E,E'\}$; as $E$ is the intersection of such $O$ and $E\neq E'$, $E$ is open in $E'$, a contradiction. The set of $g\in G_{(c)}$ with $E\cdot gyg^{-1}=Ey$ is a closed subgroup of $G_{(c)}$ (which acts on the set of cosets, as it normalises $E$). It is proper. The elements of $G_{(c)}$ whose support is contained in a closed bounded interval inside one gap of $c$ generate a dense subgroup of $G_{(c)}$. So we can take $g$ supported in such an interval $N\subset\Gamma$,
$\Gamma$ a gap of $c$. Let $z=y\cdot gy^{-1}g^{-1}$. Then $z\in V$, $z\notin E$, so $z\notin V^a$; and $z$ is trivial on $F_t$ whenever $\operatorname{supp}(t)\cap N=\emptyset$, because then $g$ fixes $t$ and, by 1.1(c), $F_t$ pointwise.

As $z\notin P_a$ there are a finite $W\subset S'$ and a finite union $U$ of fibres $F_t$ such that (6) *no $h\in H_a$ is the identity on $W$ and agrees with $z$ on $U$.* We may assume $\pi(U)\subseteq W$. Let $X=\bigcup_{x\in W\cup U}\operatorname{supp}(x)$. For $r\ge1$ take disjoint closed bounded intervals $K_1,\dots,K_r\subset\Gamma$ and $g_j\in G_{(c)}$ that are the identity off $\Gamma$ and map $N\cup(X\cap\Gamma)$ into $K_j$. Put $z_j=g_jzg_j^{-1}\in V$, $U_j=g_jU$, $W_j=g_jW$. As $g_j\in H_a$, (6) holds for $(z_j,U_j,W_j)$. If $i\ne j$, $z_i$ is the identity on $U_j$, since supports of points of $\pi(U_j)$ do not meet $g_iN\subset K_i$.
Let $Q=\bigcup_j(U_j\cup W_j)$; $|\bigcup_{x\in Q}\operatorname{supp}(x)|\le r|X|$. For $\epsilon\in\{0,1\}^r$ let $z^\epsilon=\prod_jz_j^{\epsilon_j}\in V$ and, by (5), $k_\epsilon\in H_{(S')}$ agreeing with $z^\epsilon$ on $\bigcup_jU_j$. If $\epsilon\ne\epsilon'$ then $k_\epsilon a$ and $k_{\epsilon'}a$ are not conjugate under $H_{(Q)}$: suppose $qk_\epsilon a=k_{\epsilon'}a$, $q\in H_{(Q)}$, and, say, $\epsilon_j=1$, $\epsilon_j'=0$. Then $h=k_{\epsilon'}^{-1}qk_\epsilon\in H_a$ is the identity on $W_j$, and for $x\in U_j$, $k_\epsilon x=z_jx\in U_j\subseteq Q$, so $hx=k_{\epsilon'}^{-1}z_jx=z_jx$, contradicting (6) for $j$.
So $H_{(Q)}$ has at least $2^r$ orbits on $Ha$, but by (2) at most $c_0(2r|X|+1)^d$ with $c_0,d$ independent of $r$: a contradiction for large $r$. This proves the claim.

*End of the proof.* Let $l\in L$. We find $h\in H$ with $h|_{S'\cup T}=l$ by back-and-forth. Call a pair $(a,a^*)$ of finite tuples of $M$ good if $(u,a)\equiv(lu,a^*)$ for all finite $u\subset S'\cup T$. $(\emptyset,\emptyset)$ is good. Let $(a,a^*)$ be good and $e\in M$. $P_{ae}$ is open in $L$, so it contains $L_{(D)}$ for a finite $D\subset S'\cup T$. Choose $h\in H$ with $h(D,a)=(lD,a^*)$ and put $e^*=he$. Let $u\supseteq D$ be finite, and $k\in H$ with $k(u,a)=(lu,a^*)$. $h^{-1}k$ fixes $D$ and $a$, so its restriction is in $L_{(D)}\le P_{ae}$, and there is $m\in H_{ae}$ with $mu=h^{-1}ku=h^{-1}lu$.
So $(u,a,e)\equiv(h^{-1}lu,a,e)\equiv(lu,a^*,e^*)$, i.e. $(ae,a^*e^*)$ is good. The same argument for $l^{-1}$ gives the back step. We get a permutation $h$ of $M$ whose finite parts are good, so $h\in H$ as $H$ is closed. Each $x\in S'\cup T$ is in the definable closure of a finite tuple $a$ of $M$, and $(x,a)\equiv(lx,ha)$ gives $hx=lx$. $\square$

---

## 9. Few finite-index subgroups

**Lemma 9.1.** *Let $H\in\mathfrak E$ with a tower, $R=H|_{S_j}$, $\bar s\subset S_j$ finite, $W=R_{(\bar s)}$. The intersection $N^*$ of all open normal finite-index subgroups $O$ of $W$ containing the image of $G_{(\bar s)}$ is open in $W$.*

*Proof.* $G_{(\bar s)}=G_{(c)}$, $c=\bigcup\operatorname{supp}$. Let $P=\varprojlim W/O$, profinite; the natural map $W\to P$ has dense image and kernel $N^*$ and kills $G_{(\bar s)}$. We show that $P$ is finite. For $m\le j$ let $W^{(m)}$ be the pointwise stabiliser of $S_m$ in $W$ and $P_m$ the closure of its image; $P_0=P$, $P_j=1$, $P_{m}\trianglelefteq P$. Let $Y_m$ be the group induced by $W^{(m)}$ on $T_m$; it is closed in $\operatorname{Sym}(T_m)$, since it is the pointwise stabiliser of $S_m$ in the closed group $H_{(\bar s)}|_{S_{m+1}}$ (8.1). The kernel of $W^{(m)}\to Y_m$ is $W^{(m+1)}$, and this map is open. So we get a continuous
$\theta:Y_m\to P_m/P_{m+1}$ with dense image.

*Infinite type.* By 7.2 ($Y_m$ is closed, so equal to $Y_{\bar s}$) $Y_m$ is trivial or a product of groups $\Lambda_{(\Phi)}$, $\Phi$ finite, each being $\operatorname{Sym}(\mathbb N)$, a finite power of $\operatorname{Aut}(\mathbb Q;<)$, or the automorphism group of the dense circular order. None of these has a proper open subgroup of finite index (for $\operatorname{Sym}(\mathbb N)$: such a subgroup may be taken normal, and contains a pointwise stabiliser of a finite set, hence all finitary permutations, hence everything as it is closed; for the others see 1.1 and the proof of 5.1). An open normal subgroup of finite index of the product contains all but finitely many factors' product and each factor. So $\theta$ is trivial and $P_m=P_{m+1}$.

*Finite type.* $Y_m$ is compact, so $\theta$ is onto. Let $Y'$ be closed, $\ker\theta\le Y'\le Y_m$. If $g\in G_{(\bar s)}$ and $u\in Y'$ is induced by $w\in W^{(m)}$, then $gwg^{-1}w^{-1}\in W^{(m)}$ maps to 1 in $P$, as $g$ does. So $gug^{-1}\in\ker(\theta)u\subseteq Y'$. So $Y'$ is normalised by $G_{(c)}$; by Theorem B there are finitely many such $Y'$. A profinite group with finitely many closed subgroups is finite, so $P_m/P_{m+1}$ is finite. $\square$

---

## 10. Proof of (Above) and (Below)

Let $K_i\to H$ in $X$, all $K_i\ge H$ or all $K_i\le H$. By 1.3 all these groups are in $\mathfrak E$. Fix a tower for $H$. The orbits $T_m$ are sets of classes of $H$-invariant equivalence relations on invariant sets of tuples of $M$ of bounded length. If $E_n(K_i)=E_n(H)$ for a sufficiently large $n$, these, the maps $\pi$ and the map from a part of $S$ onto $M$ are $K_i$-invariant. So for large $i$, $K_i$ acts on $S$, and for each $n$, for all large $i$, $K_i$ and $H$ have the same orbits on $S^n$. By induction on $j$ we show
$$(\ast)_j\qquad\text{for all large }i:\ K_i|_{S_j}=H|_{S_j},\text{ and }S_0,\dots,S_j\text{ is (the beginning of) a tower for }K_i,\text{ with the same types and orders}.$$
$(\ast)_l$ gives $K_i=H$, as elements of $K_i$ and $H$ are determined by their action on $S$. $(\ast)_0$ is trivial. Assume $(\ast)_j$; let $T=T_j$, $R=H|_{S_j}=K_i|_{S_j}$, $\hat H=H|_{S_{j+1}}$, $\hat K_i=K_i|_{S_{j+1}}$, and $V,V_i$ the kernels of $\hat H\to R$, $\hat K_i\to R$, acting on $T$. As one of $\hat H,\hat K_i$ contains the other, $V_i=V$ implies $\hat K_i=\hat H$.

**10.1. The tower for $K_i$.** For large $i$, $T$ is a $K_i$-orbit and $\pi$ a $K_i$-map. If $T$ is of finite type nothing else is needed. In the infinite type we show that for large $i$, $F_t$ is pure over $t$ for $K_i$, with the same type and order. For large $i$ $K_i$ and $H$ have the same orbits on tuples $(t,f_1,\dots,f_4)$. So $(K_i)_t$ preserves the order of $F_t$, if there is one. If $K_i\ge H$, the closure of $(K_i)_t|_{F_t}$ contains $\Lambda$ and preserves the order, so it is $\Lambda$. If $K_i\le H$: $(K_i)_t$ is transitive on pairs $x<y$ (linear type), on pairs $x\ne y$ (circular), 4-transitive (type Sym). Apply 3.2 or 6.5 to $K_i\in\mathfrak E$.
By 8.1, applied to $H$ and to $K_i$, $\hat H$ and $\hat K_i$ are closed. So $V$ and $V_i$ are closed in $\operatorname{Sym}(T)$, and $V=H_{(S_j)}|_T$, $V_i=(K_i)_{(S_j)}|_T$.

**10.2. Infinite type.** Lemma 7.2 with $\bar s=\emptyset$, $S'=S_j$ applies to $H$ and to $K_i$. For large $i$ they have the same orbits on pairs from $S_{j+1}$; by 7.3 the same alternative holds, with the same $\approx$; the orders on the fibres are the same. So $V_i=V$, and $(\ast)_{j+1}$ holds.

**10.3. Finite type.** $V_i$ is a closed subgroup of $\prod_{t\in B_j}\operatorname{Sym}(F_t)$ normalised by the image of $G$. By Theorem B there are finitely many possibilities. If $(\ast)_{j+1}$ fails, pass to a subsequence with $\hat K_i\neq\hat H$ and $V_i=U$ constant.

*Case $K_i\ge H$.* $\hat K_i=\hat HU$ does not depend on $i$. For each $n$ it has the same orbits on $S_{j+1}^n$ as $\hat H$; both are closed, so they are equal, a contradiction.

*Case $K_i\le H$.* Then $U\le V$. We show $U=V$, a contradiction. As $U$ is closed it suffices that $U$ and $V$ induce the same group on $F_{\bar s}=\bigcup_{t\in\bar s}F_t$ for each finite $\bar s\subset B_j$. Let $D_i$ be the pointwise stabiliser of $\bar s$ in $\hat K_i$; its image in $R$ is $W=R_{(\bar s)}$, with kernel $U$. Let $\Psi_i\le\operatorname{Sym}(F_{\bar s})$ be the group induced by $D_i$; $U|_{F_{\bar s}}\trianglelefteq\Psi_i$. As $D_i\to W$ is open, we get a continuous homomorphism $\bar\psi_i:W\to\Psi_i/(U|_{F_{\bar s}})$. The image of $G_{(\bar s)}$ in $\hat K_i$
is in $D_i$ and acts trivially on $F_{\bar s}$ by 1.1(c). So $\ker\bar\psi_i$ is an open normal finite-index subgroup of $W$ containing the image of $G_{(\bar s)}$, and contains $N^*$ of 9.1, which does not depend on $i$. So there is a finite $\bar s'\subset S_j$, independent of $i$, with $W_{(\bar s')}\le N^*$. Let $v\in V$. For large $i$ some $k\in\hat K_i$ agrees with $v$ on $\bar s\cup\bar s'\cup F_{\bar s}$. Then $k\in D_i$, and its image in $W$ is in $W_{(\bar s')}\le\ker\bar\psi_i$. So $v|_{F_{\bar s}}=k|_{F_{\bar s}}\in U|_{F_{\bar s}}$. This proves $U=V$,
completes the induction, and proves Theorem T. $\square$

---

## 11. Remarks

* **Theorem T contains Theorem A′ of `../thomas/`** (it drops ω-stability), and with Lachlan's interpretability theorem also Theorem A (stable finitely homogeneous structures).
* **Consequence.** If $X$ is finite, there is $n$ such that every reduct of $M$ is interdefinable with a structure whose relations are $n$-ary (each $H$ is the intersection of the decreasing groups preserving $E_n(H)$).
* **Where interpretability in $(\mathbb Q;<)$ is used.** 1.1(c), supports, Theorem B and Lemma 3.1. For finitely homogeneous NIP structures of finite rank, 3.1 fails: a point may define an unrealised cut in another order (dense co-dense predicate). Then 4.1, 4.3 and 7.2 must be reformulated with cuts, and a substitute for Theorem B is needed. This is not done here.
* **Attempted counterexamples.** The known structures with infinitely many reducts (countable atomless Boolean algebra; infinite-dimensional space over a finite field with a named vector; due to Bodor, Cameron and Szabó, quoted from memory) have at least $\exp(cn^2)$ orbits on $n$-tuples and are not in the class.

### Steps most likely to be wrong
1. Proposition 8.1, finite type (the $2^r$ inequivalent conjugates), and its final back-and-forth.
2. Lemma 4.3, linear case (continuity argument), and Lemma 6.2, Step 3 (the relation $\mathcal R$).
3. Lemma 5.1, unstable case: it relies on the exact content of §6.3 of arXiv:1807.07102 (each class of $W$ is minimal over its code and maps onto $F$).

### Computer checks (evidence only)
`check_sign_lemma.py` (seconds): the sign-vector statement in 3.1 for $r\le3$; the orders are exactly the $2^rr!$ signed lexicographic ones. `count_order_reducts.py L LIMIT [case]` (needs python-sat; uses `../thomas-review2/count_reducts.py`): upper bounds for the number of orbit systems of closed supergroups. For $(\mathbb Q;<)$ it gives 2, 4 systems at arity 2, 3 (the true values) and 7 at arity 4 with no higher consistency imposed (true value 5).
For $(\mathbb Q;<,a)$, $\mathbb Q\times\{0,1\}$ and $\operatorname{Aut}(\mathbb Q)\wr\operatorname{Aut}(\mathbb Q)$ the bounds at arity 3 (68 with consistency up to arity 4; at least 3000; 133) are far from converged and test nothing. Run with `L`=4 only for the cases `Q` and `(Q,a)`; the others need more than 2.5 GB.
No computation tests the main argument (sections 4–10).

### Credits
The scheme (convergent sequences, Theorem B, the tower, Lemma 9.1, §10.3) is from `../thomas/PROOF.md`, with the repairs of its two referee reports. The rank-1 classification and the theory of minimal orders are Simon's. Coordinatisation follows ideas of Cherlin–Harrington–Lachlan and Onshuus–Simon.

## Remarks added after the review

An independent AI referee rederived every step of §§1–10 and found **no error**; no repair is needed for validity
([report](../thomas-order-review/REPORT.md)). The verdict is "correct, conditional on the cited published theorems".
This is not human peer review.

1. **The steps flagged above.** Proposition 8.1, finite type: correct (the commutator element z, the 2^r
   inequivalent conjugates against polynomially many types, and the final back-and-forth). Lemma 4.3, linear case,
   and Lemma 6.2, Step 3: correct (the continuity argument works because φ(q) = q for all but finitely many q near
   p; the independence used in the relation 𝓡 is sufficient). Lemma 5.1, unstable case: correct given Simon's
   results; the statement used is the one proved in arXiv:1807.07102 (§6.3 Claims 3 and 4, Theorem 6.5,
   Propositions 3.12 and 4.5), with matching hypotheses.
2. **Reduction and rank.** The space of closed supergroups is compact and every point is isolated, so it is finite,
   not merely discrete. §1.4 proves NIP and finite rank directly for every reduct. No reduct is assumed finitely
   homogeneous.
3. **Dependence on the literature (correction to the text above).** (U) is not "the only deep input": it depends on
   Fact 2.18 of Simon's paper, which is Theorem 6.14 of his *Linear orders in NIP structures*, and (S) depends on
   Zilber / Cherlin–Harrington–Lachlan. The referee compared the statements with Simon's text but did not re-prove
   them. Lemma 5.1 (unstable case) is the weakest point in this sense: it carries the whole dependence. If it failed,
   §§1–4 would survive, and so would §§7–10 for towers with pure or finite fibres.
4. **(DM).** The form used is right: it is Theorem 8.4.2 of L. Babai, arXiv:1512.03547 (Jordan–Liebeck; Dixon–Mortimer
   Theorems 5.2A, B). The report (§5.1) also gives a direct proof of the consequence needed, from Bochert's bound
   (quoted there from memory).
5. **Clarifications suggested (none affects validity; not carried out in the text above).** In 4.1, type Sym, (2) is
   stated for the orbit Ha but used for H_s b over U ∪ {s}; the same count works. In 6.2, Step 1, π need not be onto
   and the conjugation moves w as well; Step 2 uses a ⊥_{w_i} w̄. In 10.1, Proposition 8.1 is applied to K_i when only
   an initial part of its tower is known; that is enough. Known special cases: Junker–Ziegler also settle all
   expansions of (ℚ;<) by finitely many convex predicates (their Theorem 5.1), hence any finite number of constants.
6. **Tests by the referee** (own code; they do not test §§4–10): closed supergroups generated by piecewise monotone
   permutations and closed under joins give exactly 5 for (ℚ;<) and 116 for (ℚ;<,a) at arity 6 (103 at arity 4, 107
   at arity 5), the numbers of Cameron and of Junker–Ziegler; for ℚ×{0,1} only unconverged lower bounds. By hand, no
   infinite chain on ℚ², [ℚ]², ℚ⊔ℚ or wreath products. The coordinating session reran the arity-4 and arity-5 cases.
7. **Proving too much?** No: (ℚ;<) with a dense co-dense predicate and the generic two-order structure are not
   interpretable in (ℚ;<) (Lemma 3.1); the random graph is not NIP; the known structures with infinitely many
   reducts have too many orbits on n-tuples.
8. **Priority.** No source posing or proving this exact statement was found in a short search (author queries for
   Braunfeld, Bodor and Kompatscher returned nothing, so their recent work was not checked separately).
9. **Not checked:** the proofs inside Simon's two papers; Cherlin–Harrington–Lachlan, Cherlin–Hrushovski,
   Dixon–Mortimer, Bochert; Lachlan's survey; Bodor's thesis. A human model theorist should read §§4–8 before any
   public claim.
10. Process note: while working, the author deleted the untracked folder `thomas-review2/__pycache__` (a by-product
    of importing a script; the review's files are intact) and ran one script above the project's memory limit.

## Remarks added after the second review

A second independent AI referee, who did not open the first report, rederived every step of §2 and §§7–10 and
found **no gap**, and found no counterexample to Theorem T ([report](../thomas-order-review2/REPORT.md)). It read
§§1–6 only as a user of them (no error seen there, but not certified by it; the first referee covered them). This is
not human peer review.

1. **Points checked.** The reduction of §2: one compactness argument covers chains and antichains together, and
   replacing K_i by the group generated by K_i and H reduces to (Above) and (Below). 7.2 and 8.1: the growth bound
   c(2ℓ+1)^d holds in every sort, including imaginaries and after naming constants, with d independent of the
   parameter set, so the 2^r inequivalent conjugates do contradict it. 9.1 and 10.3: N* does not depend on i, which
   is the crux of (Below). The Dixon–Mortimer theorem is used only in Lemma 4.1, not in §8.
2. **Permutation modules (Theorem B, 2.2).** The referee gives an independent proof that F_p[[ℚ]^k] has finitely
   many invariant submodules for every prime p and every k. Exact computation gives 3 for k = 1, and 8 (p = 2) and
   9 (p = 3) for k = 2, matching hand counts. For a finite group Φ, the closed invariant subgroups of Φ^ℚ correspond
   to pairs K ⊴ L ≤ Φ (3 for C_p, 12 for S₃).
3. **Search for a counterexample.** Hand counts of closed supergroups: ℚ: 5; ℚ ⊔ pt: 8; ℚ ⊔ ℚ: 53; ℚ×{0,1}: 72;
   (ℚ;<,a): 116; [ℚ]²: 108; ℚ×ℚ: 143. The numbers of orbit systems computed at arity 4 (5, 8, 48, 67, 103, 90, 125)
   equal what the hand lists predict once groups that 4-tuples cannot separate are merged. Limits: the computations
   are lower bounds (they show that the listed groups exist and are distinct, not that the lists are complete); the
   hand counts use Lemma 5.1, so they are not independent of the proof; for five of the seven rows the prediction
   was worked out after first outputs were seen; counts still rise from arity 3 to 4 and nothing higher was run;
   early under-sampled runs were discarded and are recorded in the report. Iterated definable operations, winding
   numbers or covers of the circle, and descending chains of kernels do not give infinitely many groups on one M.
   The coordinating session reran the two submodule counts (8 and 9) and the counts 48 and 8.
4. **Weakest step.** Within §§7–10 it is 8.1 (finite type), and it holds. For the theorem as a whole it is Lemma 5.1,
   unstable case, which rests on the rank-one classification of arXiv:1807.07102 (not opened by this referee).
5. **Suggested repairs (none changes the argument; not carried out).** Replace the Dixon–Mortimer theorem quoted
   from memory by the short argument from Bochert's bound; in 9.1 note that "contains the image of G" is automatic
   by 1.1(c); in 10.1 say that the proof of 8.1 uses only the tower levels built so far; two one-line clarifications
   in 4.1 and 7.2.
6. **Not checked by this referee:** §§1–6 as a referee; all cited sources; the non-abelian case of Theorem B beyond
   following its proof; M = ℚ³; the literature.
