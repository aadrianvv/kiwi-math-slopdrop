# Recognizing monadically NIP amalgamation classes

Research draft; proposed, not externally verified. The positive search uses [MSO](MSO.md), including its stated proof dependencies. The countersearch does not use those dependencies.

## 1. The input is not promised to have amalgamation

**Theorem.** Given a finite relational signature (positive arities, no constants) and a finite list of finite forbidden induced structures, let $\mathcal K$ be the class of all finite structures avoiding them. It is decidable whether the following **conjunction** holds:

* $\mathcal K$ has arbitrarily large members and the amalgamation property, allowing the empty base;
* its homogeneous Fraïssé limit is monadically NIP.

On positive instances one can compute a parameter-free first-order definition of a copy of that limit on a subset of the full binary word tree with prefix and last-bit predicates. Thus the MSO and finite-set MSO decisions in [MSO, §1](MSO.md) for the limit, the age, and its countable completion are uniform on these inputs. Finite universal axioms may instead be supplied: enumerate all violating induced diagrams up to the number of variables, using repetitions.

We use ordinary amalgamation, where the two images may intersect outside the base. In particular one gets an algorithm for monadic NIP on input classes promised to be unbounded amalgamation classes. Equivalently on this promise one tests decidability of MSO theory of the limit or of MSO satisfiability over the age. One also tests at-most-exponential **unlabelled** growth by [EXPONENTIAL](EXPONENTIAL.md), since homogeneity identifies age members up to isomorphism with finite set orbits.

This does **not** decide amalgamation on general inputs, nor imply that a negative answer rules out amalgamation. For perspective compare [Rydval, *Finitely Bounded Homogeneity Turned Inside-Out*, §1, especially Theorems 1.8–1.9](https://arxiv.org/pdf/2108.00452#page=5) on the unrestricted problem. No complexity bound is intended.

## 2. The searches

Run the following three searches in parallel. A finite relational homogeneous structure here means that the **signature** is finite; the limit is infinite.

**(a) Direct obstruction.** Search for a size with no member, or an amalgamation diagram in $\mathcal K$ with no amalgam. The tests at each size are finite. An amalgam can be restricted to the union of the two images, so all identifications and relations that could matter can be tried. This also covers failure of joint embedding via the empty base on unbounded inputs. Finding such an obstruction returns no.

**(b) Positive interpretation.** Enumerate single-word-domain first-order definitions of structures of the given signature in
$$
 \Delta_2=(\{0,1\}^{<\omega},\ \mathrm{prefix},\ \mathrm{ends\ in}\ 0,\ \mathrm{ends\ in}\ 1).
$$
For each use Rabin's decidability theorem to require the domain infinite and the interpreted structure to satisfy the sentence $\Theta_{\mathcal K}$ in [MSO, §5](MSO.md). The finiteness predicate is available on word sets by [MSO, §6](MSO.md). Passing this test gives a countably infinite homogeneous structure with age exactly $\mathcal K$, in particular amalgamation. It is $\omega$-categorical by homogeneity in a finite relational signature. Its decidable MSO theory implies monadic NIP by [MSO, §2](MSO.md). Thus we can return yes and the formulas. Conversely any positive input passes eventually by the positive direction of [MSO](MSO.md), since its homogeneous limit is countably categorical.

**(c) Finite coding obstruction.** Search the following templates. Choose fixed positive row and column tuple lengths, a nonnegative parameter length, and a quantifier-free formula $\phi(\bar x,\bar y,z;\bar d)$ of these lengths with **one** cell variable $z$. Use formal slots for

* the coordinates of $\bar d$;
* the coordinates of each row $\bar a_i$ and each column $\bar b_j$;
* one slot $c_{ij}$ per cell.

Indices for rows and columns range over separate copies of the rationals. Specify a complete atomic table on these slots, including equality, depending only on the ordered list of slot roles (with coordinate numbers) and the separate order and equality patterns of their row indices and their column indices. A slot may carry neither, one or both indices. This is finite data. The desired conditions are:

1. Slot equality is an equivalence relation, and each relation is unchanged by substituting equal slots. We allow coincident slots.
2. The quotient structure has no forbidden finite induced structure.
3. For all indices,
   $$
    \phi(\bar a_i,\bar b_j,c_{kl};\bar d)
       \quad\Longleftrightarrow\quad i=k\ \text{and}\ j=l .
   $$

For $r$ the maximum of $2$ and the arities, and $a$ the maximum forbidden size (zero for an empty list), it suffices to test the table on a square of side $m=\max\{3,r+1,a\}$. Equivalence uses three slots, substitution one coordinate at a time at most $r+1$, and a forbidden copy at most $a$ representatives. Each slot carries at most one index of each kind. The formula test, including its parameters, needs just two indices of each kind even when the tuples are long. Every possible failure therefore has the order pattern of one in that square. All finite choices can be enumerated.

Finding such a table returns no. Indeed, were there a positive limit, the quotient would embed in it, since each finite piece is in $\mathcal K$ and one may extend finite embeddings one point at a time. Colouring the cells by one unary predicate $P$ would give IP for
$$
 \exists z\ (P(z)\wedge\phi(\bar x,\bar y,z;\bar d)).
$$
The test forces distinct cells, and $P$ can mark on infinitely many columns every finite adjacency pattern to initial rows, using only cells. The parameters can be absorbed as variables. No indiscernibility assumption on a successful template is necessary.

## 3. Completeness of the obstruction search

Only unbounded amalgamation classes with non-monadically-NIP limit remain. By [Braunfeld–Laskowski, corrected *Characterizations of monadic NIP*, Theorem 1.1(3), Definition 3.9](https://www.math.umd.edu/~laskow/Pubs/CharNIPCorr.pdf#page=14), there is tuple coding precisely of the indicated form with a formula of the **original** language and parameters, in a model of the limit theory. By countable categoricity we may take the countable grid in the limit. Quantifier elimination there follows from homogeneity and finiteness of the relational signature: each tuple orbit is an atomic diagram and in each fixed arity there are only finitely many. Thus one can take the formula quantifier-free, treating the parameters as variables.

For $0\le p,q\le m$, colour each pair of $p$-row and $q$-column index sets by the complete atomic diagram of the corresponding rectangle, including its row tuples, column tuples, parameters and cells, with indices in increasing order. There are finitely many colours. A finite product Ramsey argument gives $m$ rows and $m$ columns on which each such test is constant for fixed $p,q$. For clarity, for one test and target sizes on the two sides, first fix enough columns for the ordinary Ramsey theorem on the column test with the original colours. Choose the rows sufficiently numerous to homogenize the whole vector over all concrete $q$-subsets of these columns. Restrict to those rows, then homogenize the columns for the resulting single test. Zero-length choices are singletons. Iterate this finite bound backwards for all tests before successively thinning.

On the resulting square the value of every atomic test on slots depends only on the stated pattern: use the subrectangle of just the distinct indices involved. All patterns required by the table occur. The square passes all three tests, so it supplies an accepted obstruction. This proves termination and correctness. $\square$
