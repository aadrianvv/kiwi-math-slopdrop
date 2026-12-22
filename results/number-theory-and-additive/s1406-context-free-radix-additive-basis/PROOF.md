# Undecidability of each fixed additive basis order for context-free radix sets

Research draft, 17 December 2026. Independent proof audit passed; final priority checking remains separate.

**Theorem.** Fix any radix \(b\ge2\) and any integer \(h\ge2\). Given a context-free grammar for the canonical base-\(b\) expansions of a set \(A\subseteq\mathbb N_0\), it is undecidable whether \(hA=\mathbb N_0\), and also whether \(hA\) is cofinite in \(\mathbb N_0\). Here \(hA\) is the sum of exactly \(h\) terms, with repetition permitted. Both conclusions hold even under the promises that \(0,1\in A\), that \(A\) contains the fixed positive-density backbone \(3h\mathbb N_0+\{0,1\}\), that \((h-1)A\) is not cofinite, and that \((h+1)A=\mathbb N_0\). Equivalently, determining which of the adjacent values \(h,h+1\) is the least asymptotic basis order is undecidable under these promises. The theorem does not show that being a basis of **some** finite order is undecidable.

## 1. An exact modular gadget

Put \(M=3h\), and for any \(S\subseteq\mathbb N_0\) take
\[
 A=(M\mathbb N_0+\{0,1\})\ \cup\ \{3\}\ \cup\ (MS+2).
\]
Replacing every operand by its indicated representative in \(\{0,1,2,3\}\), the sum of \(h\) representatives is between \(0\) and \(M\). To reach \(M-1\) modulo \(M\), the literal representative sum must be exactly \(M-1\). Relative to taking \(h\) threes, the deficit is one. Thus exactly one operand has type 2 and the others have type 3; since type 3 is the literal singleton, these sums are exactly \(MS+(M-1)\).

All other residues have full sets of lifts, without any encoded operand. In fact with \(k\) copies of 3 and the remaining operands 0 or 1, the possible literal sums form \([3k,h+2k]\cap\mathbb Z\). Their union over \(0\le k\le h-1\) is every integer from \(0\) through \(3h-2\): the next start \(3(k+1)\) exceeds the preceding end by \(k+3-h\le1\) when \(k\le h-2\). Each such representation uses at least one 0 or 1, which can be increased by any nonnegative multiple of \(M\) inside the backbone. The remaining all-3 sum \(M\) is already a lift of residue 0. Hence exactly
\[
 hA=(M\mathbb N_0+\{0,\dots,M-2\})\ \cup\ (MS+M-1).                 \tag{1}
\]
The lower-order failure follows because the \((h-1)\)-term representative sum is at most \(3h-3=M-3\), omitting all instances of residues \(M-2,M-1\). The \((h+1)\)-term exact basis property follows from (1): for a nonexceptional residue append a zero to its \(h\)-term representation; for \(n\equiv M-1\pmod M\), use \(1\in A\) and the \(h\)-term representation of \(n-1\).

The transformation on grammars is effective in any fixed base. The backbone has a regular digit language (track the remainder modulo \(M\)), and \(\{3\}\) does as well. If the language of \(S\) is context-free, that of \(MS+2\) is context-free by a finite digit transduction. Read the reversed canonical input, start carry at 2, and for each input digit \(x\) emit the remainder of \(Mx+c\) modulo \(b\) and replace \(c\) by \(\lfloor(Mx+c)/b\rfloor\). Carry remains between 0 and \(M\); after input ends emit the digits of its remaining carry, if any. This produces the reversed canonical output, including for input \(0\). A finite transduction preserves context-freeness effectively: intersect the inverse homomorphic image of the input language with the regular path language of the transducer, then take the output homomorphism. Reverse again at the end. Finite union now constructs the digit grammar for \(A\).

## 2. The reduction

Universality of context-free grammars over \(\{0,1\}\) is undecidable. Given such a language \(L\), replace its letters \(0,1\) by \(00,01\), respectively, writing \(\operatorname{enc}(L)\) for the resulting context-free language. Let the digit language of \(S\) comprise all canonical \(b\)-ary numerals outside the regular skeleton
\[
        1(00\mid01)^*11\,0^*
\]
and, within that skeleton, exactly \(1\,\operatorname{enc}(L)\,11\,0^*\). These words are canonical, and their parse is unique: after the leading 1, the encoding pairs each start with 0 and the delimiter is the first aligned pair that starts with 1. The complement of the skeleton relative to canonical words is regular, so this is an effective context-free language.

If \(L\) is universal then \(S=\mathbb N_0\), and (1) gives \(hA=\mathbb N_0\). If a word \(w\) is missing from \(L\), then the distinct canonical words \(1\operatorname{enc}(w)11\,0^j\), \(j\ge0\), are all missing from \(S\), so (1) omits infinitely many integers. This proves both reductions, with all the claimed promises and without making any context-free complementation step on \(L\).

## Prior and scope

- The undecidability input is classical; see Bar-Hillel, Perles and Shamir, [On formal properties of simple phrase structure grammars](https://doi.org/10.1524/stuf.1961.14.14.143), 1961, and the explicit universality statement in Barak, [Introduction to Theoretical Computer Science](https://introtcs.org/public/lec_08a_restricted_models.html), Thm 10.10 (including the reduction to a binary alphabet).
- Bell, Hare and Shallit, [When is an automatic set an additive basis?](https://doi.org/10.1090/bproc/37), 2018, give algorithms for regular digit sets. Their §7 (including the published Example 7.1) shows that a criterion for some finite basis order is no longer true for context-free inputs. The present conclusion instead concerns the decision problem at *any specified fixed order*, even when the next order is guaranteed and the lower orders ruled out.
- Searches for the exact decision problem for context-free sets did not reveal the modular construction or this fixed-order negative result. Do not treat this as a certified priority result without a wider computability/radix search. This theorem and the separate decidability of boundedness of the representation count address different questions.

## Reviewed companion from the December campaign

# K0711 PASS algorithmic companion to K0710; overlapping context-free spike theorem  Source: pinned additive/context-free-radix-multiplicity.md. Bounded grammar language can be found by dovetailing regular-cover inclusion with noncommuting self-contexts. Terminal useful-context proof yields bounded if all commute via innermost variable and induction; otherwise swapped equal-length context blocks give proper powers-of-two cube and power-law representation spikes. Effective semilinearity of bounded-language exponent tuples via inverse homomorphism, Parikh, least lex representative; sum equality finite synchronous reverse block transducer with bounded signed carry; semilinear rank of kernel of anchor projection gives exact log-power upper and lower (anchor coefficients O(log X), independent integer kernel lifts and box around m). Thus boundedness of representation counts decidable, sparse exponent computable.  Primary Bell–Hare–Shallit 2018 §7 (context-free criterion failure), Incitti 2001 and Ginsburg–Spanier bounded grammar growth prior. Later Cinna Davis 394c537 Dec17 23:12:37 UTC has broader multiple-context-free power spike theorem, [GRAMMARS.md](https://github.com/1337isnot1337/solved-conjectures/blob/394c5374087e9a33b3a3d2524955c0327978faab/results/erdos-turan-additive-basis/GRAMMARS.md) vs ours c557b95 Dec17 16:37:59 UTC first commit (public visibility not confirmed). Credit as subsequent independent broader overlap; no exclusive novelty or new signature for standalone context-free obstruction. Exact logarithmic multiplicity exponent and fixed-order undecidability are distinct. Include algorithmic companion with K0710 as requested and context-free-erdos-turan.md as proof dependency, with attribution. See [context-free-radix-multiplicity](context-free-radix-multiplicity.md).
