# The Erdős–Turán obstruction for every context-free radix set

Research draft, 17 December 2026. Independent proof audit passed; final priority checking remains separate. Statement and proof are independent of any algorithmic companion. Literature boundary and review status below.

Fix an integer base \(b\ge2\). For \(A\subseteq\mathbb N_0\) let \(L_b(A)\) consist of its ordinary base-\(b\) expansions, most significant digit first, with no leading zero except the single word \(0\) for zero. Let \(N_A(X)=|A\cap[0,X]|\) and let \(r_{A,h}(n)\) count unordered multisets of \(h\) terms from \(A\) whose sum is \(n\); repetition is allowed.

**Theorem.** Suppose \(L_b(A)\) is context-free. Exactly one of the following holds:

1. \(L_b(A)\) is bounded as a language: it is contained in \(w_1^*\cdots w_D^*\) for finitely many fixed nonempty words. Consequently \(N_A(X)=O((1+\log X)^D)\).
2. There are constants \(C,c,\delta>0\) such that, for every sufficiently large integer \(m\), \(A\) contains a proper Boolean sum cube of dimension \(m\) in \([0,Cb^{Dm}]\), for some fixed positive integer \(D\). In particular there are at least \(2^{m-1}\) distinct unordered two-term representations of one sum \(s_m\asymp b^{Dm}\). Equivalently as a maximal-count consequence, for all large \(X\),
   \[
   \max_{0\le n\le X}r_{A,2}(n)\ge cX^\delta .
   \]
   The same conclusion holds for every fixed \(h\ge2\), with an adjusted constant.

In particular, every asymptotic basis of order two whose canonical base-\(b\) numerals are context-free satisfies the Erdős–Turán unboundedness conclusion, with polynomial representation spikes. It is not asserted that the representation function is bounded in case 1. The conclusion about basis order is restricted to fixed finite order.

## 1. The grammar alternative

For nonempty \(L=L_b(A)\), discard from a context-free grammar all productions and variables that are not useful in terminal derivations from the start variable \(S\). Equivalently, one can delete unproductive material first, then unreachable material. Each remaining variable \(B\) has a terminal center \(B\Rightarrow^* z\) and a terminal embedding \(S\Rightarrow^*pBq\): choose one occurrence in a complete derivation, retain that path and terminate the remaining branches. Empty languages already belong to case 1.

Consider the terminal self-contexts
\[
  B\Rightarrow^* u B v,\qquad u,v\text{ terminal words}.
\]
Suppose for every \(B\) that the family of its left words is pairwise commuting under concatenation, and likewise its right words. Each family then consists of powers of some fixed word, or consists only of the empty word. Indeed fix a nonempty member \(x\) when possible. All words \(w\) commuting with \(x\) are prefixes of \(x^\infty\), by \(wx^k=x^kw\) for large \(k\). Let \(u\) be a shortest nonempty word commuting with \(x\). Every such \(w\) with length at least \(|u|\) begins with \(u\); deleting this prefix leaves another word commuting with \(x\), by cancellation. Division shows that each \(w\) is a power of \(u\).

The commuting hypothesis implies boundedness by induction on the number of variables. Fix a start variable \(B\). For any terminal parse rooted at \(B\), descend through proper occurrences of \(B\) until the last \(B\)-rooted subtree has no \(B\) below its root. The terminal material outside that final subtree gives one self-context of \(B\). Both sides are powers of the fixed contextual words. In the final subtree, the first production has no \(B\) among its variables, and its children derive in the grammar obtained by deleting \(B\) and all productions using it. The self-context condition is inherited by this smaller grammar. By induction the possible terminal yields from each child variable lie in bounded languages. There are finitely many choices of first production; literal terminal strings, concatenation and finite union preserve boundedness (for a union concatenate the covering power-products and set all unused exponents to zero). The same holds after adjoining the two fixed self-context power classes. This proves the claimed boundedness for the original start variable. The argument works without any nonempty or reduced assumption within the smaller grammars; empty child languages contribute no parses.

Thus if \(L\) is not bounded there is a useful \(B\) and two self-contexts
\[
 B\Rightarrow^*u B v,\qquad B\Rightarrow^*s B t
\]
with \(us\ne su\) or \(tv\ne vt\). This direction also gives a short self-contained proof of the required part of the classical Ginsburg–Spanier bounded-language criterion.

## 2. Equal-sum cubes from two opposing context compositions

Compose the two contexts in the two opposite orders, using
\[
  (U_0,V_0)=(us,tv),\qquad (U_1,V_1)=(su,vt).
\]
The two left blocks have the same length \(\ell\), the two right blocks have the same length \(r\), and at least one of the two block pairs differs. Put \(D=\ell+r>0\). Fix the terminal embedding \(S\Rightarrow^*pBq\) and the terminal center \(B\Rightarrow^*z\). For every \(\varepsilon=(\varepsilon_1,\ldots,\varepsilon_m)\in\{0,1\}^m\) the word
\[
 p\,U_{\varepsilon_1}\cdots U_{\varepsilon_m}\ z\
      V_{\varepsilon_m}\cdots V_{\varepsilon_1}\,q
\]
is accepted, by nesting the chosen contexts in forward order. It has length \(L_0+Dm\), where \(L_0=|p|+|z|+|q|\). Different bit vectors give different words, as can be read from the side with unequal fixed-length blocks. For large \(m\) all these words have length at least two; canonicity of the grammar language ensures a nonzero first digit and distinct represented integers.

Write \(a_\varepsilon\) for the value of the word. Each of its \(2m\) variable block positions has a place-value weight independent of the bit vector. Expanding its value therefore gives
\[
 a_\varepsilon=a_{\boldsymbol 0}+\sum_{j=1}^m d_j\varepsilon_j
\]
for integer \(d_j\), with all \(2^m\) subset sums distinct. This is a proper cube; negative \(d_j\) can be made positive by complementing the corresponding coordinates and shifting the basepoint. In particular
\(a_\varepsilon+a_{\boldsymbol 1-\varepsilon}=2a_{\boldsymbol 0}+\sum_jd_j=s_m\).
This is an equality of numbers, so it remains exact in the presence of carries. Complementation has \(2^{m-1}\) two-element orbits, each giving a different unordered pair. With \(L=L_0+Dm\), canonicity gives
\[
 2b^{L-1}\le s_m<2b^{L}.
\]
For \(X\) large take the largest \(m\) such that \(2b^{L_0+Dm}\le X\). It proves the inequality with \(\delta=\log_b(2)/D\), after reducing \(c\) to absorb the integer part and fixed words. The spikes themselves have the same power lower bound in their size. To treat \(h>2\), add \(h-2\) copies of one fixed member of \(A\) to every pair. Removing that fixed multiset recovers each original pair, so the representations remain distinct, and the sums move by one constant.

In a bounded language, each exponent in any representation of a word of length \(\le m\) is \(\le m\), giving at most \((1+m)^D\) words. Its counting function hence satisfies conclusion 1. The proper cubes in case 2 contradict this counting bound, so the two cases are exclusive. Finally, if all sufficiently large integers were \(h\)-fold sums from a set in case 1, the number of such sums at most \(X\) would be at most \(N_A(X)^h\), a polylogarithm, a contradiction.

## 3. Prior work and exact scope

- Erdős and Turán, [On a problem of Sidon in additive number theory, and on some related problems](https://doi.org/10.1112/jlms/s1-16.4.212), J. London Math. Soc. 16 (1941), 212–215, is the original unbounded-representations question.
- Ginsburg and Spanier, [Bounded ALGOL-like languages](https://doi.org/10.2307/1994067), Trans. Amer. Math. Soc. 113 (1964), 333–368, Theorem 5.1, supplies the classical context-commutation characterization of boundedness. The parse argument above is self-contained for the direction required. Incitti, [*The growth function of context-free languages*](https://doi.org/10.1016/S0304-3975(00)00152-3), TCS 255 (2001), 601–605, already uses noncommuting self-contexts and equal-length swapped blocks for exponential language growth. The arithmetic cube, equal-sum pairing and representation consequence are the new use of this syntactic mechanism.
- Bell, Hare and Shallit, [When is an automatic set an additive basis?](https://doi.org/10.1090/bproc/37), Proc. Amer. Math. Soc. Ser. B 5 (2018), 50–63, Lemmas 2.3–2.4 already exhibit one-sided equal-length binary choices for exponential regular languages (and bound their lengths by the automaton size). Consequently the regular-language version of the cube argument is directly available from their lemma and is not claimed new. Their §7 (published text mirrored [here](https://www.researchgate.net/publication/320582923_When_is_an_automatic_set_an_additive_basis)) explicitly asks about context-free analogues and gives an example showing that their characterization of being a basis of some finite order does not extend. Here the two blocks are coupled across a recursive center, allowing arbitrary context-free numerals, not merely regular ones.
- Narrow searches for Erdős–Turán / representation multiplicity combined with context-free digit languages, and the above primary references, did not find the claimed arithmetic conclusion for all context-free languages. The underlying growth/commutation theorem is classical. Priority is provisional; this is a full theorem for the context-free subclass, not a solution of unrestricted Erdős–Turán nor a characterization of all context-free additive bases.

## Current overlap and residual scope

Cinna Davis's [multiple-context-free treatment](https://itsdavis.com/solved-conjectures/results/erdos-turan-additive-basis/) establishes a strictly broader spike theorem. The dated exact drafts (our c557b95 on December 17 16:37:59 UTC and the corresponding public-repository commit 394c537 on December 17 23:12:37 UTC) establish a source chronology, not independently verified first public access. We retain the bounded context-free multiplicity exponent and decidability companion as distinct scope; no new standalone Erdős–Turán closure is claimed.
