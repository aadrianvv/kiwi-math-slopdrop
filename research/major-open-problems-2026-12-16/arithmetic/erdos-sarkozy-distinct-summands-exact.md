# The original distinct-summands Erdős–Sárközy problem

Research draft, December 18, 2026. The proof uses Bedert's repeated-summands theorem and the quantitative slack of his case estimates, not a new independent proof of that earlier theorem.

**Theorem.** Let \(f(N)\) be the largest size of \(A\subset[1,N]\cap\mathbb Z\) with no \(a<b<c\) in \(A\) for which \(a\mid b+c\). Then, for every sufficiently large \(N\),
\[
f(N)=\lfloor N/3\rfloor+1.
\]
There exist absolute \(\eta>0,N_0\) such that whenever \(N\ge N_0\) and \(|A|\ge(1/3-\eta)N\), every such \(A\) has minimum \(s>N/2\) and \(s\ge 2|A|-2\). All eventual equality cases are listed in §4.

**Scope and priority.** This is the distinct-terms form of [Erdős–Sárközy 1970, pp. 97–98, (1)](https://www.renyi.hu/~p_erdos/1970-13.pdf#page=1). Their extremizer at \(N=3q\), namely \([2q,3q]\), confirms the distinct reading: \(2q\mid 3q+3q\). [Bedert's 2023 arXiv theorem, Definition 1 and Theorems 1–2](https://arxiv.org/html/2301.07065#S1) proves the sharp eventual \(\lceil N/3\rceil\) with repeated larger summands forbidden as well. The public Formal Conjectures [Erdős #13](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/13.lean) and the existing Lean proof use exactly Bedert's stronger assumption, not the weaker distinct assumption. The [separate variant entry](https://erdosproblems.ai/wiki/problems/integer_sequences/E0013) explicitly points out that gap. Targeted primary, Cinna and Kiwi repository searches located no exact distinct result. This note does not re-solve the already-formalized standard #13, the infinite questions, or the \(r\)-summand variant. The eventual qualifier is essential if (1) is read literally at small \(N\); for example \(N=2\) allows both elements.

## 1. A center reduction that also preserves distinct witnesses

Call Bedert's condition **ordinary P**, and the condition in our theorem **distinct P**. Partition \([1,N]\) into geometric intervals
\[
 I_j=((2/3)^{j+1}N,(2/3)^jN]\cap\mathbb Z,\qquad j\ge0.
\]
From each \(A\cap I_j\), retain exactly the points \(b\) for which there are distinct \(b-h,b+h\) in \(A\cap I_j\). Their union is \(B\subset A\). The discarded points in each \(I_j\) contain no nontrivial three-term progression: its midpoint would not have been discarded. Roth's theorem gives \(|A\setminus B|=o(N)\), uniformly in \(A\). For example, use it on all intervals with upper endpoint at least \(\sqrt N\), whose lengths tend uniformly to infinity, and bound the remaining terminal part by \(\sqrt N\).

Then \(B\) has ordinary P. Any forbidden triple in \(B\) would have to be \(a<b\) with \(a\mid 2b\). Here \(2b\ge3a\), so the lower endpoint of \(I_j\ni b\) is at least \(2b/3\ge a\). The distinct pair certifying \(b\) has both entries above \(a\) and sum \(2b\), contradicting distinct P of \(A\).

Moreover, writing \(B_{\rm top}=B\cap(2N/3,N]\), **every** element of \(B_{\rm top}+B_{\rm top}\) has a distinct representation with both entries in \(A\cap(2N/3,N]\): ordinary sums with different entries are already such representations, and equal entries are replaced by their defining pair in \(I_0\). This stronger witness retention is needed when we return to the minimum of \(A\), not just \(B\).

## 2. The weak stability needed from Bedert's proof

We give the extraction explicitly; one need not assume a quantitative version of the stability asserted in [Bedert's 2025 thesis, §5.4 and footnote 2](https://ora.ox.ac.uk/objects/uuid%3A125b41f8-fba4-4dee-8454-639e65078194/files/dmc87pr189#page=96). All equation numbers in this section refer to [Bedert's arXiv paper](https://arxiv.org/html/2301.07065). This section imports his indicated combinatorial inequalities. The new point is that their apparent exact-size early exits can be run under a deficit \(o(N)\).

**Weak stability lemma.** For every sequence of ordinary-P sets \(B\subset[1,N]\) with \(N\to\infty\) and \(|B|\ge N/3-o(N)\), one has
\[
 \liminf_{N\to\infty} \frac{|B\cap(2N/3,N]|}{N}>\frac29.
\]

Write \(T,M,H\) for the sizes in \((2N/3,N],(N/2,2N/3],(N/2,N]\), respectively, so \(H=T+M\). Set \(E=(N/3-|B|)_++1=o(N)\), and let terms \(o(N)\) absorb fixed multiples of \(E\) and absolute constants. Bedert's Theorem 1 gives \(H\ge N/6-o(N)\) from the prefix up to \(N/2\), as well as his (16) with an absolute \(C\) for all divided prefixes. This substitutes for the uses of the original induction (15) and (16).

**Middle regime (arXiv §6).** Suppose \(N/6+24\le T<2N/9+4/3\). The long progression branch (8)–(12) gives
\[
 |B|\le N/3-(T-N/6)/6+O(1).
\]
The other branch gives \(|O+O|\ge3T/2-3\) in the notation of (13), with an even sumset regardless of which parity was picked. We can avoid his early exit after (7): each right-hand residue set \(B_1^{R,i(4)}\) is at most \((N/3-T)/6+2\) by (7). The four dilated sets below (14) are pairwise disjoint and disjoint from \(O+O\), and their combined size is \(|B_1|-\sum_{i=0,1,3}|B_1^{R,i(4)}|\). There are at most \(N/3+1\) even integers available. Therefore
\[
 N/3+1 \ge 3T/2-3+|B_1|-(N/3-T)/2-6.
\]
Using \(|B_1|=|B|-T\) gives \(|B|\le N/2-T+O(1)\). In particular no near-maximizing sequence can remain in this regime with \(T/N\) bounded above \(1/6\).

**Low regime (arXiv §7).** Suppose \(T<N/6+24\). Here are the precise replacements in the proof that rule out \(|B|\ge N/3-o(N)\) in this regime, including the two most sensitive branches.

* Let \(S=(B\cap(N/2,N]+B\cap(N/2,N])\cap3\mathbb Z\). Equation (18) and \(|B_1|=|B|-T\) give \(|S|\le T+o(N)\). Whenever both nonzero modulo-3 classes in the upper half are nonempty, the sumset lower bound preceding (19) gives \(|S|\ge 2H/3-1\). In Subcase 3.2 the 0-class alone gives the same bound, even if a nonzero class is empty. Consequently the version of (19) needed in both subcases is \(M\le T/2+o(N)\), or \(H\le3T/2+o(N)\). Lemma 5's unconditional counting bounds (23)–(24) give \(|B|-M\le5N/16+17\), so (20) becomes \(M\ge N/48-o(N)\).
* In Subcase 3.1 with an empty nonzero class, Lemma 6 applies: its half-interval density hypothesis follows from \(H\ge N/6-o(N)\), and its actual upper bound is \(14N/45+O(1)\). Thus we may continue the nonempty classes branch. In its small-sumset alternative, the long progression has step \(3,6,\) or \(9\), because it has size at least \(2H/3-1\ge N/9-o(N)\), and the two underlying residue classes lie in the corresponding progressions as in (32). Subcase 3.2's small-sumset alternative uses the same step list, with its 0-class of size at least \(H/3\ge N/18-o(N)\). In (88) the middle displayed half-interval count is \(H\), not \(M\). In the step-9 cases, (34)–(38) give bounds \(5N/18+o(N)\) and \(11N/36+o(N)\): a progression of multiples of 3 in \(S/3\), or one in a nonzero residue class modulo 3, fills its corresponding class in \((N/3,2N/3]\) up to \(o(N)\). The step-9 zero-residue self-sum branch of 3.2.1 is excluded as on pp. 41–42 by dividing the original class by 9 (the divided set would fill \((N/18,N/9]\) up to \(o(N)\)); pairing at its minimum then gives a linear deficit.
* For step 6, the even progression's \(12\bmod 24\) subset still supplies \(>N/100\) covered odd quotients in (42), since \(H\ge N/6-o(N)\). Inserting \(H\le N/4+o(N)\) in the subsequent display gives \(|B|\le N/3-N/100+o(N)\). The odd progression branch (43)–(44) gives \(|B|\le N/3-M+O(1)\), a linear deficit by the exposed \(M\) bound. In Subcase 3.2 only the even branch is needed.
* For step 3, the long progression \(Q\) of multiples of 3 excludes the elements up to \(N/9-o(N)\) and the multiples of 3 up to \(N/3-o(N)\). Hence the initial deletions in 3.1.3 cost \(o(N)\); they touch neither the upper-half sumset nor \(M,T,H\). Use the unconditional estimates (54), (56) and \(|B|\ge N/3-o(N)\) for the remaining set to get (55) and (57) with \(o(N)\) losses. They give \(M\ge\min(N/12,5N/36-T/2)-o(N)\), and combining with \(M\le T/2+o(N)\) gives \(T\ge5N/36-o(N)\), as well as
\[
 H\ge \min(N/12+T,5N/36+T/2)-o(N).
\]
In particular \(H\ge5N/24-o(N)\). The interval \(Q/3\subset (N/3,2N/3]\), disjoint from \(B_1\), has length at least \(2H/3-1\). Its length ensures \(B_1\) has no multiples of 3 below \(5N/12-o(N)\). Also \((B_1\setminus B)\cap(N/2,2N/3]\) is even and nonzero modulo 3, by the initial deletion and the doubled construction of \(B_1\). Thus the three terminal subcases (58)–(61) give, for any fixed small \(\varepsilon>0\), respective bounds \(N/3-\varepsilon N/3+o(N),\,11N/36+o(N),\,(35/108+\varepsilon/3)N+o(N)\). For clarity, the subcases split on whether the left endpoint of \(Q/3\) is above \((7/18+\varepsilon)N\), and then on whether its right endpoint is at most \(N/2\); in the first subcase the prefix density at most \(2/3\) and the interval length yield \(|B_1|\le(17/54-\varepsilon/3)N-2H/3+o(N)\), giving the first bound by the displayed functional lower bound for \(H\), not just its constant corollary. In the second the allowed left capacity minus the interval plus the even nonzero-mod-3 right capacity gives \(|B_1|-M\le 2N/9-2H/3+o(N)\). In the third it gives \(|B_1|-M\le i_{\min}/3-2H/9+o(N)\), where \(i_{\min}\le(7/18+\varepsilon)N\). All three margins are positive, for example with \(\varepsilon=1/1000\). The identical argument applies to the corresponding step-3 progression from Subcase 3.2.
* In Subcase 3.2's large-sumset alternative the display before (88) gives \(|B|\le N/3-M+O(1)\), so it remains only to check Subcase 3.1's large-sumset alternative. Write \(p\ge q>0\) for the two nonzero mod-3 counts in the upper half, and \(D=|Z_B|\) as in (65). The unconditional bounds proved in Corollary 1, (74), give \(M+D\ge N/12-o(N)\) in alternatives (1)–(2) of Lemma 10 and \(M+D\ge N/24-o(N)\) in alternative (3). Equation (77) implies \(p+2q+D\le T+o(N)\) in place of (78). Combining with \(p+q\ge2H/3\) gives \(p\ge H/3+M+D-o(N)\ge7N/72-o(N)\), more than the \((1/12+1/100)N\) used in Lemma 12. Thus (82)–(85), direct residue-class bounds, remain exact. Inserting the relaxed (78) into (86)–(87) incurs only \(o(N)\). The resulting first two bounds are \(14N/45+o(N)\) and \(13N/40+o(N)\), for \(M+D\ge N/12-o(N)\) and for \(T\le N/9+4\), respectively. In the last branch, use (84) instead of (83): the final upper bound is
\[
 (19/60+1/90)N+T/6-(17/30)M-D+o(N)
 \le (239/720)N+o(N).
\]
Here \(p\le N/9+M+O(1)\), and \(T\le N/6+24\), \(M+D\ge N/24-o(N)\). This is a strict margin. The estimates in Corollary 1 use four classes modulo \(4\); the occasional superscript \((3)\) in its long displays is \((4)\), as is clear from Lemma 10.

This exhausts the low regime without using an exact-size early exit. For example, in the source's estimates one can choose the induction slack appearing in the \(H\) lower bound to tend to zero while dominating \(E/N\); all tests against fixed positive margins still hold for sufficiently large \(N\).

**Padding the seam.** If the lemma failed, pass to a subsequence with \(T/N\to t\le2/9\). If \(t\le1/6\), use the same set in an ambient interval \(N'=\max(N,\lceil6T\rceil+1)\). Then \(N'=N+o(N)\), \(|B|\ge N'/3-o(N')\), and \(T'\le T<N'/6+24\), a contradiction to the low regime. If \(1/6<t\le2/9\), use \(N'=\max(N,\lceil9T/2\rceil+1)\); again \(N'=N+o(N)\) and the new top count differs by \(o(N)\), so \(N'/6+24\le T'<2N'/9+4/3\) while \(T'/N'\to t>1/6\). This contradicts the middle-regime bound.

## 3. From the weak stability to the exact distinct result

Consider any sequence of distinct-P sets \(A\subset[1,N]\) with \(N\to\infty\), \(|A|\ge N/3-o(N)\). Its retained sets \(B\) satisfy the same lower bound by §1. Along the sequence, the weak stability lemma yields \(|B_{\rm top}|\ge(2/9+\delta)N\) for some fixed \(\delta>0\) eventually. Bedert's Theorem 4 (the cited Bardaji–Grynkiewicz form of Freiman's theorem) applied to \(B_{\rm top}+B_{\rm top}\) gives an interval of length at least \(2|B_{\rm top}|-1\). Indeed, this sumset is contained in \((4N/3,2N]\), so the alternative \(|B_{\rm top}+B_{\rm top}|\ge3|B_{\rm top}|-3\) is impossible, and the gcd of the differences is 1 because any larger step would allow at most \(N/6+O(1)\) elements.

Every value of this long interval is a distinct sum of two original top elements, by §1. If \(s=\min A\le2N/3\), an interval of length at least \(s\) contains a multiple of \(s\), so \(s> (4/9+\delta)N\) eventually after reducing \(\delta\) if necessary. The same lower bound on \(s\) is automatic when \(s>2N/3\) (choose the smaller \(\delta<1/10\)). For \(s\le N/2\), among the \(s\) distinct residues represented by \((s,2s]\), opposite residues other than fixed points cannot both occur in \(A\). There are \(\lfloor s/2\rfloor+1\) negation orbits including residue zero. Thus
\[
 |A|\le 1+(\lfloor s/2\rfloor+1)+(N-2s)\le N-\tfrac32s+2,
\]
a linear deficit from \(N/3\), contradiction. Therefore \(s>N/2\) eventually. Since residue zero now cannot occur among the other members of \(A\), the same pair count yields
\[
 |A|\le1+\lfloor s/2\rfloor,\qquad |A|\le N-s+1.
\]
These two inequalities give \(|A|\le \lfloor N/3\rfloor+1\): for \(s\le2N/3\) use the first, and for \(s>2N/3\) use the second. They also give \(s\ge 2|A|-2\). Since every sequence with \(|A|\ge N/3-o(N)\) eventually lies in this case, compactness by choosing successive \(\eta\downarrow0\) gives the stated absolute near-extremal assertion.

For the lower bound, \([\lceil 2N/3\rceil,N]\cap\mathbb Z\) has \(\lfloor N/3\rfloor+1\) elements. Any two distinct larger entries have sum strictly between \(2a\) and \(3a\). At large \(N\), even if one demands extendibility to an infinite sequence, one can append arbitrarily large new terms consecutively congruent to 1 modulo the product of all terms so far. For an original divisor \(a\), any original larger \(b\) satisfies \(a<b+1<2a\); an already-appended \(b\) instead gives residue \(1\), and for an appended divisor all later terms give residue \(1\). This extension also works for the eventual extremizers below.

## 4. All eventual extremizers

Write \(N=3q+r\), \(r=0,1,2\). Equality means \(|A|=q+1\), so §3 gives \(2q\le s\le2q+r\). In the following, an interval includes both integer endpoints. For large \(q\), the only multiple possible in a sum of two distinct later entries is \(3a\). Thus it suffices to list pairs with that sum for each possible \(s\).

* \(r=0\): necessarily \(s=2q\) and \(A=[2q,3q]\).
* \(r=1\): either \(A=[2q+1,3q+1]\), or \(A=[2q,3q+1]\) with one of \(3q-1,3q+1\) deleted. Those two entries are the only distinct pair of sum \(3(2q)\); higher divisors cannot produce a sum.
* \(r=2\): either \(A=[2q+2,3q+2]\), or \(A=[2q+1,3q+2]\) with one of \(3q+1,3q+2\) deleted, or \(A=[2q,3q+2]\) with one deletion from each of \(\{3q-2,3q+2\}\) and \(\{3q-1,3q+1\}\), except that the simultaneous deletion of \(3q-2,3q-1\) is not allowed. The two disjoint pairs are exactly those summing to \(3(2q)\). The additional pair \(\{3q+1,3q+2\}\) sums to \(3(2q+1)\), and \(2q+1\) is retained (the four pair endpoints are strictly above it for large \(q\)). All higher divisors are harmless.

The respective numbers of extremizers are \(1,3,6\).
