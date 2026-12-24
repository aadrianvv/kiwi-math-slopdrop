# Removing the facet-only restriction: a high simplicial skeleton suffices

**Theorem.** Suppose $P=-P$ is a $d$-polytope with $n=d+r$ antipodal vertex pairs, $1\le r\le10^{-6}d$. Suppose every **nonsimplex proper face** of $P$ has dimension at least $(1-10^{-6})d$. Then $s(P)>3^d$. There is no Gale general-position assumption. Equivalently, a counterexample in this vertex range must have a nonsimplex face of codimension greater than $10^{-6}d$. This bound is not a characterization of all counterexamples.

This note extends the [grouped argument for quasi-simplicial polytopes](kalai-quasi-simplicial.md). It uses its elementary vector-Walsh lemma (1) but replaces the stellar subdivision step by a direct low-degree calculation on the simplicial subfan. Count nonempty faces including the body.

## 1. Low-degree restriction

Use the usual generalized face-fan polynomials $h_P,g_F$, with the face fan consisting of cones from the origin over the proper faces, and linear forms assigned degree one. Precisely, use
\[
         h_P(t)=\sum_{F\subsetneq P}(t-1)^{d-1-\dim F}g_F(t),
\]
where the sum includes the empty face of dimension $-1$, with $g_\varnothing=1$. All terms are counted individually, including nested nonsimplex faces; there is no disjoint-penalty assumption. At $t=2$ every power of $t-1$ equals one and the number of summands is $s(P)$ (replace the whole body by the empty face). The recursion and antipodal trace therefore give
\[
 s(P)=h_P(2)-\sum_{F\subsetneq P}(g_F(2)-1),\qquad
 \Delta_i=[t^i] (h_P-(1+t)^d)=2\dim IH_i(P)^-\ge0 ,
\]
where proper faces include the empty face with $g=1$, the superscript is the negative eigenspace of central inversion, and $\Delta_i=\Delta_{d-i}$, $\Delta_1=f_0(P)-2d=2r$. See [A'Campo-Neuen, Proposition 4.1 and Theorem 4.2](https://arxiv.org/pdf/math/0301303#page=9), replacing her degree 2 by 1. The cost terms vanish on simplices. For all faces, $g_i(F)$ are nonnegative integers, vanish beyond half the face dimension, obey the upper bound $g_i(F)\le\binom{f_0(F)-\dim F+i-2}{i}$ for $i\ge1$ in range, and once zero remain zero. See [Braden, Theorems 1.2–1.4, including Kalai's no-resurrection theorem](https://arxiv.org/pdf/math/0511488#page=5); these hold for real polytopes, not just rational ones.

Here is the exact simultaneous restriction we need. For each nonsimplex proper face $F$ let $K_F$ be the complex of its **simplicial** proper faces and set
\[
 D_F=\mathbb R[K_F]/(\,\sum_{v\in F}v x_v\,),
\]
where the vector components are imposed and the ring is the real Stanley–Reisner ring. For $i\le .34d$,
\[
      \dim(D_F)_i=g_i(F),\qquad
      \Delta_i\ge 2\operatorname{rank}
       \left(\mathbb R[x_v:v\in V(P)]_i^-
                     \longrightarrow\bigoplus_F (D_F)_i\right).     \tag{1}
\]
The map sets the variables outside each face to zero, then passes to the quotient; negative means changing sign under $x_v\leftrightarrow x_{-v}$, independent of $i$.

To justify (1), use the minimal extension sheaf $\mathcal L$ with origin normalization on the face fan. We recall the exact inputs from [Braden, §§2.5–2.6, especially Theorems 2.4–2.6](https://arxiv.org/pdf/math/0511488#page=10). This sheaf is flabby, restricts on simplicial cones to the sheaf of conewise polynomials, and on each nonzero cone $\tau$ restriction to its boundary is injective in degrees below $\dim(\tau)/2$ by the costalk vanishing theorem. Hence for this fan, or for the fan of the proper subcones of the cone over $F$, restricting further to **only the simplicial cones** is an isomorphism on sections in degrees at most $.34d$. Surjectivity is flabbiness. For injectivity take a minimal cone on which a kernel section does not vanish; it is nonsimplicial and has dimension at least $(1-10^{-6})d$, so this contradicts the costalk bound. The same conclusion holds modulo global linear forms in these degrees, since the isomorphisms also hold one degree earlier and respect multiplication by global forms.

On a simplicial subfan with the original vertex vectors as generators, conewise polynomials are exactly the Stanley–Reisner ring: the coordinate functions dual to the generators on each cone glue by setting the other variables to zero, and compatible polynomials have matching coefficients for each supported monomial. The global linear forms are precisely the components of $\sum v x_v$. The antipodal action on this identification is raw variable permutation: the normalized isomorphism on simplicial cones takes the degree-zero unit to the unit and is linear over conewise polynomials. In detail, the pullback under inversion is identified with the original minimal extension sheaf using the map equal to the identity at the zero cone; uniqueness follows from Braden's Corollary 2.7. By restriction its action on the simplicial subfan is the canonical pullback, and components belonging to $F,-F$ are exchanged. The ideal of global linear forms is stable, as these forms change sign. Thus all restriction and quotient maps commute with the involution. On the whole fan the quotient of sections is $IH(P)$; on the proper subcones of the cone over $F$ the quotient by the ambient linear forms is the reduced stalk at that cone, with Hilbert series $g_F$ by minimal extension and Braden's Theorem 2.4. Therefore the asserted identifications are simultaneous and equivariant; anti-invariant classes can be lifted to anti-invariant polynomials by averaging. This proves (1).

## 2. Projected columns and flat exceptions

Let $A=(a_j)$ have rows a basis of the relations on the $v_j$. For a nonsimplex proper face $F$ write $T$ for its missing indices and $\epsilon_j v_j$ for its other vertices. Set $t=|T|$, $q=r-\operatorname{rank}A_T$. The dimension of its affine relation space is $q$: the relations are exactly $(\epsilon_j w(\alpha_j))_{j\notin T}$ with $\alpha_j$ the images of the columns in $\mathbb R^r/\operatorname{span} A_T$ and $w$ a functional there. This follows by extending a dependence by zero and using a supporting hyperplane taking value one. Thus $1\le q=f_0(F)-\dim F-1\le r$, $t\le 2\cdot10^{-6}d$, and before imposing nonfaces the quotient in (1) is the polynomial ring in $q$ variables, via $x_{\epsilon_j v_j}\mapsto\epsilon_j\alpha_j$.

Put $a=\lfloor2\cdot10^{-6}d\rfloor$ and $L=\sum_{j=0}^a\binom nj$. Then $L\le2^{d/20000}$: use $(en/a)^a$ and monotonicity up to the real endpoint $2\cdot10^{-6}d$. In particular $L$ bounds the number of possible $T$, the dimensions of degree-$i$ forms on $q$ variables for $i\le d/2$, and all $g_i(F)$ by the upper theorem.

**Flat observation with exceptions.** On any proper linear subspace of the projected space, all but at most $a$ of its signed projected columns admit a common strictly positive functional. To prove this, take the set $E$ of indices in this subspace participating in a nonnegative dependence with positive coefficient at that index. Adding the finitely many dependences gives a positive dependence supported exactly on $E$ if nonempty. These coefficients extended by zero are values of an affine function on the vertices of $F$, by the relation description above. The zero set exposes a nonempty proper face, since the projected columns span. That face is nonsimplicial in the sense of **not a simplex**: its vertices have a nonzero dependence obtained from a nonzero $w$ annihilating the proper subspace. Hence at least $(1-10^{-6})d+1$ vertices remain, and $|E|\le a$. The other columns in the subspace have no nonnegative dependence and thus admit strict separation. Zero columns are necessarily among the exceptions.

When $T$ is fixed, on any such block the number of sign patterns is at most $2L^2$. Indeed choose a generic functional and use its sign word, with an arbitrary fixed default sign at any zero column. At most $2L$ such words occur by the central hyperplane arrangement bound; the observed pattern differs in at most $a$ places. The same exception bound applies if there is a weakly positive nonzero functional on a specified set of columns: perturb it on its zero hyperplane using the flat observation, then perturb generically.

## 3. Grouping and rank

For each fixed $T$ repeatedly delete the remaining columns lying in a proper linear subspace whenever their number is at least $u=\lfloor d/40\rfloor$. Use choices independent of signs. There are at most 41 rounds. Group faces by $T$ and all signs on the deleted blocks. The number of groups is at most
\[
                    G=L(2L^2)^{41}\le2^{.005d}.
\]
Let $b$ be the remaining number of columns, and suppose first $b>d/3$. Put $c=b-u$. In any degree $i\le\min(.34d,c+1)$ a collection of $N$ faces in this group with $g_i(F)>0$ gives simultaneous rank at least
\[
                       \frac{N}{2^b L}\binom c{i-1}.             \tag{2}
\]
Indeed choose for each face a nonzero linear functional on $(D_F)_i$ and pull it back to the degree-$i$ forms on $q$ variables. At each successive multiplication a nonzero functional is killed by a proper linear subspace of the possible factors, because products span. That subspace contains fewer than $u$ remaining columns. Hence at least $\binom c{i-1}$ products on distinct remaining coordinates give a nonzero functional on the last factor, by ordered choices and division by $(i-1)!$. Choose a common last factor $\beta$ avoiding the finitely many forbidden hyperplanes. The channels for the vector-Walsh lemma are $\beta\prod_{j\in S}\alpha_j$ with $|S|=i-1$ on the remaining coordinates (discard zero products); words are the remaining signs, distinct for different faces in a group. These channels are realized by the anti-invariant polynomials $\prod_{j\in S}(x_{v_j}+x_{-v_j})$ times a linear combination of differences $x_{v_j}-x_{-v_j}$ realizing $\beta$. The vector-Walsh lemma and (1) give (2). Since the maximum rank over groups is at least the sum of their individual lower bounds divided by $G$, we can allocate to each such face from $2^{d-i}\Delta_i$ the amount
\[
                    \frac{2^{d-b}}{GL}\binom c{i-1}2^{-(i-1)} .  \tag{3}
\]

## 4. Covering all face costs

Use $i_H=\lfloor(c+1)/3\rfloor+1$ and $i_L=\lfloor(c+1)/6\rfloor+1$, distinct and between 2 and $.34d$. For a given group assign each face to at most one of these degrees.

* If $g_{i_H}(F)>0$, (3) there pays its cost $\le2^{d/2+1}L$. Indeed its binomial factor is at least $(3/2)^c/(c+1)$ and $d-b+c\log_2(3/2)>.56d$, since $b\le n$ and $u\le d/40$. Use $GL^2(n+1)\le2^{.01d}$.
* If $g_{i_H}(F)=0$ but $g_{i_L}(F)>0$, the cost is $\le 2^{i_H}L$ by no resurrection. At $i_L$ the binomial factor in (3) is at least $(6/5)^c(5/2)^{i_L-1}/(c+1)$ by the binomial mode with weight $1/5$. The base-two log of its numerator including $2^{d-b}$ is at least $d-b+11c/24-5/4>.44d$, since $6/5>2^{1/4}$, $5/2>2^{5/4}$. This suffices as $i_H\le n/3+2$.
* If $g_{i_L}(F)=0$, (1) forces some nonface $B$ of $K_F$ of size at most $i_L$, since the quotient before imposing nonfaces is a polynomial ring in $q>0$ variables. If all other signed projected columns had a positive dependence using every index outside $B$, the coefficients extended by zero would expose $B$ as a face of $F$. Such a face could not be a nonsimplex by its size, hence would belong to $K_F$, a contradiction. Separation gives a weakly positive nonzero functional, so by §2 the signs differ from a chamber word on at most $i_L+a$ indices, taking all of $B$ as exceptions. Let $J=\lfloor n/6\rfloor+2+a$. Across all groups there are at most $2L^2(6/5)^n5^J$ possibilities by choosing $T$, a chamber, and at most $J$ sign changes. Their total cost is at most $2L^3(6/5)^n10^J$ by no resurrection.
* Finally the groups with $b\le d/3$ have total cost at most $G 2^{d/3}2^{d/2+1}L$.

The sum of the last two bounds is less than $2^d$ using $6/5<2^{4/15}$, $10<2^{10/3}$ and $d\ge10^6$. It is covered by the unused $2^{d-1}\Delta_1=r2^d$. The generalized face identity proves the claim.
