# Countable invariant uniformization separates compact unions from large sections

[Kechris–Wolman, *Invariant uniformization*, arXiv:2405.15111, Conjecture 1.15](https://arxiv.org/pdf/2405.15111#page=8) proposed that for Borel equivalence relations, Borel reducibility to countable is equivalent to each of measure, category, and $K_\sigma$ countable invariant uniformization. We disprove the $K_\sigma$ equivalence. The standard example $E_3=E_0^{\mathbb N}$ satisfies the $K_\sigma$ principle but neither of the other two. We also answer both parts of their [Problem 5.3](https://arxiv.org/pdf/2405.15111#page=47) for $E_1$. We do not decide whether the two large-section principles characterize essential countability in full generality.

Let $E$ on $X$ be Borel, with $X,Y$ Polish. An $E$-invariant Borel $P\subset X\times Y$ means $P_x=P_{x'}$ whenever $xEx'$. A **countable invariant uniformization** is a Borel map $f:X\to Y^{\mathbb N}$ with nonempty range of entries $S(x)=\{f_n(x):n\in\mathbb N\}\subseteq P_x$ and $S(x)=S(x')$ whenever $xEx'$. The $K_\sigma$, measure, and category properties require this conclusion for every such $P$ with, respectively, nonempty $\sigma$-compact sections, positive-measure sections for a fixed Borel probability on $Y$, and nonmeager sections.

## 1. A compact-core theorem

**Theorem.** Suppose a non-Archimedean Polish group $G$ acts Borelly on $X$. Every invariant Borel $P$ with nonempty $K_\sigma$ sections admits a countable invariant uniformization for its orbit relation. In fact there is an invariant countable *family of compact sets* covering each section exactly, enumerated by Borel compact-valued maps.

Use the Arsenin–Kunugui–Saint Raymond theorem in the form of [Kechris–Wolman, Theorem 2.2(3)](https://arxiv.org/pdf/2405.15111#page=11): take Borel compact-valued $K_i$ with $P_x=\bigcup_iK_i(x)$. The individual maps need not be invariant. Take a countable identity-neighborhood basis of open subgroups and let $\mathcal W$ consist of all their right cosets $Uh$. This is a countable basis of nonempty open sets, closed under right translation; countability follows from separability and disjointness for each $U$.

For $i\in\mathbb N$ and $W\in\mathcal W$ set
$$
 C_{i,W}(x)=\{y:\text{ for comeager many } g\in W,\ y\in K_i(gx)\}.
$$
The graph is Borel by the Borel category quantifier. Each section is closed, since limits of sequences of accepted points are accepted by intersecting countably many comeager sets and using closedness. It is also compact: take a countable dense subset of the section, choose one $g\in W$ witnessing all its points simultaneously, and the whole closed section lies in the compact $K_i(gx)$. Empty sections cause no problem. Hence these are Borel compact-valued maps: intersection with any open set can be tested by projecting a Borel set with $K_\sigma$ sections.

Every core lies in $P_x$ by invariance. Conversely, if $y\in P_x$, then the countably many Borel sets $\{g:y\in K_i(gx)\}$ cover $G$. One is nonmeager and hence comeager on a basic $W$, so $y\in C_{i,W}(x)$. Finally
$$
 C_{i,W}(hx)=C_{i,Wh}(x),
$$
by right translation of the quantified variable. Thus translating $x$ only permutes the compact family. Apply one fixed Borel selector on the nonempty compact subsets of $Y$ to every nonempty core (replace any empty slots by repetition of the first nonempty selection). This gives the claimed invariant countable range.

In particular this applies to $E_3$ on $X=(2^{\mathbb N})^{\mathbb N}$, where $x E_3 x'$ means that each row $x_n$ differs from $x'_n$ in only finitely many bits. The acting group is $G=H^{\mathbb N}$, $H=\bigoplus_{\mathbb N}\mathbb Z/2$ discrete, acting by rowwise addition. It has a basis of open tail subgroups. By [Kechris–Wolman, §5, examples after Lemma 5.1](https://arxiv.org/pdf/2405.15111#page=46), $E_3$ is not reducible to countable. Alternatively this also follows from §3 and the implication (a) to (b) proved there by Kechris–Wolman. Thus Conjecture 1.15(d) does not imply (a).

The same compact-union property holds for $E_{\mathrm{ctble}}$, equality of the ranges of sequences of reals, answering the question at the end of [Kechris–Wolman §5](https://arxiv.org/html/2405.15111v3#S5). Repeat each term of a sequence infinitely often by setting $r(x)_{\langle i,j\rangle}=x_i$. Two such repeated sequences are in the same orbit under $S_\infty$ permuting coordinates exactly when the original ranges agree. The group $S_\infty$ is non-Archimedean, so pull the compact-union property back by this Borel reduction, using their Lemma 5.1. In fact the same implication holds for any Borel equivalence relation classifiable by countable structures, since its classification is a Borel reduction to isomorphism of countable structures, an $S_\infty$-orbit relation. The measure and category failures for $E_{\mathrm{ctble}}$ are already in Kechris–Wolman.

## 2. The two witnesses in Problem 5.3

Let $Y=2^{\mathbb N}$ with binary coordinatewise addition and product Haar probability $\mu$. As in that problem let $B$ be a dense $G_\delta$ of measure zero. Put
$$
 B_*=\bigcap_{h\in H}(B+h),\quad Q_z=z+B_*,\quad
 P_x=\{y:\exists m\ \forall n\ge m,\ y\notin Q_{x_n}\},\qquad P'_x=Y\setminus P_x.
$$
This is exactly their $Q$ since $zE_0z'$ iff $z'=z+h$ for some $h\in H$. Both sets are Borel, and invariant both for $E_1$ (agreement of all but finitely many entire rows) and $E_3$. Every $P_x$ is conull and meager, and every $P'_x$ is null and comeager.

**Neither has a countable $E_1$-invariant uniformization.** Indeed, if $f$ were one, fix all rows but row $n$. As that row varies, $f_0(x)$ takes only countably many values since $S(x)$ is fixed. For any one value $y$, the set of row values $z$ with $y\in Q_z$ is comeager and null, as it is $y+B_*$. Intersect over the countable set of candidate values for the comeager conclusion, and take their union for the null conclusion. Thus
$$
 D_n=\{x:f_0(x)\in Q_{x_n}\}
$$
is comeager by Kuratowski–Ulam and null by Fubini, using the product measure on rows. On a comeager set $f_0(x)$ hits every $Q_{x_n}$ and so fails membership in $P_x$. Almost everywhere it misses every $Q_{x_n}$ and so fails membership in $P'_x$.

## 3. Large sections fail for $E_3$

Suppose $f$ were a countable invariant uniformization for $E_3$. For $m\in\mathbb N$ write $U_m\le G$ for the subgroup fixing the first $m$ rows, and consider the partial function
$$
 F_m(x)=y\quad\Longleftrightarrow\quad
 f_0(gx)=y\text{ for comeager many }g\in U_m .
$$
Its graph is Borel by the category quantifier and single-valued by Baire, so it has Borel domain and is Borel there. Its domain and values are invariant under $U_m$. Wherever defined $F_m(x)\in S(x)$ by invariance of $S$.

Write $G_{\mathrm{fin}}$ for the countable subgroup having only finitely many nonzero rows. For each fixed $x$, the Borel function $g\mapsto f_0(gx)$ has countable range, hence is constant on a comeager subset of some coset $U_m h$, where $h\in G_{\mathrm{fin}}$. Thus $F_m(hx)$ is defined. The countably many translates of these domains cover $X$. As each translation is a homeomorphism preserving product measure, some domain is nonmeager, and some (possibly different) domain has positive measure.

For a nonmeager domain choose a prefix of $m$ rows where the section of the domain is nonmeager in the tail, by Kuratowski–Ulam. For a positive-measure domain choose a prefix with positive-measure section by Fubini. On a fixed prefix, $U_m$ contains all finite bit flips in the tail. Hence any invariant Borel set of tails is meager or comeager, and has measure zero or one: this is respectively the topological zero-one law for the dense finite-flip subgroup (translate an open set on which the set is comeager), and the independent bit tail zero-one law. Thus $F_m$ is defined and equal to one fixed $y$ on a comeager, respectively conull, set of tails. For constancy, apply the same dichotomy to the inverse images of each output bit.

For fixed $y$, comeager many tails satisfy $y\in Q_{x_n}$ for every $n\ge m$, impossible for a uniformization of $P$. Conull many tails satisfy $y\notin Q_{x_n}$ for every $n\ge m$, impossible for $P'$. This shows that $E_3$ fails both large-section principles even with conull or comeager sections, while satisfying the compact-union principle by §1.
