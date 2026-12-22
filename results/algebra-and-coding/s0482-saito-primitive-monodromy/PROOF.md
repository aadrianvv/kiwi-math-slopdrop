# Exactly the known four-weight exceptions to primitive monodromy

Research draft, 18 December 2026. Proposed proof pending independent checking.

## 1. Exact question and scope

Hertling and Zilke, [*Seven combinatorial problems around isolated quasihomogeneous singularities*](https://link.springer.com/content/pdf/10.1007/s10801-018-0864-9.pdf#page=26), *J. Algebraic Combin.* **50** (2019), 447–482, Problem 5(b) and Examples 5.5, ask whether their explicit \(D_{\rm odd}\oplus D_{\rm odd}\) examples are the only four-variable failures of Saito's primitive-eigenvalue assertion (5.4). The assertion assumes **all normalized weights are strictly below \(1/2\)**. Their positive check through Milnor number 500 is not an assumption in the question. [Hertling–Mase 2022, Remark 6.10(i)](https://link.springer.com/article/10.1007/s10801-022-01138-x) explicitly leave this classification beyond that range unanswered. We answer 5(b) yes, including the broader polynomiality-only branch of their printed Conjecture 5.4. The result is about weight systems, not the analytic equivalence class of every polynomial with those weights.

More precisely let \(w_i=s_i/t_i\in(0,1/2)\) be four rational weights in lowest terms, \(d=\operatorname{lcm}(t_1,\ldots,t_4)\), and \(v_i=dw_i\). Assume
\[
\rho_{v,d}(q)=q^{\sum_i v_i}\prod_i\frac{1-q^{d-v_i}}{1-q^{v_i}}\in\mathbb Z[q].
\tag{1}
\]
The hypotheses of 5(b), either \(\rho_{v,d}\in\mathbb N_0[q]\) or existence of an isolated weighted-homogeneous hypersurface singularity, imply (1). With \(\Lambda_b\) the group-ring sum of all \(b\)-th roots of unity, set \(D_w=\prod_i(\Lambda_{t_i}/s_i-1)\). For an isolated singularity this is its monodromy divisor by the Milnor–Orlik formula (Hertling–Zilke Theorem 3.9); write \(\nu_w(b)\) for the coefficient of any primitive \(b\)-th root. Then \(\nu_w(d)>0\) except precisely the weights, up to permutation,
\[
\left(\frac1{A_1},\frac{A_1-1}{2A_1},\frac1{A_2},\frac{A_2-1}{2A_2}\right),\qquad
A_i=2^k q_i,\quad k\ge1,\quad q_1,q_2\text{ odd},\quad q_1\nmid q_2,\quad q_2\nmid q_1 .
\tag{2}
\]
In (2) it is \(\nu_w(d)=0\) and \(\nu_w(d/2)>0\). These exceptions themselves, and the last spectral facts for them, are due to Hertling–Zilke. The new statement is exhaustiveness without a Milnor-number bound.

## 2. Denominator and inclusion identities

By comparing cyclotomic multiplicities, (1) is equivalent to the following condition, denoted \(\overline{(C2)}\) in [Hertling–Mase Lemma 5.4(c) and Remark 5.2](https://link.springer.com/article/10.1007/s10801-022-01138-x) and equivalent to the barred conditions in Hertling–Zilke §3: for each nonempty set \(I\) of indices, \(\gcd(v_i:i\in I)\) divides at least \(|I|\) of the numerator degrees \(d-v_j\), counted by slots. Indeed the cyclotomic inequalities imply this by using the indicated gcd (gcd 1 is automatic), and conversely apply it to every set of weights divisible by the given integer. In particular for each \(i\) there exist a target \(j\) and integer \(a\ge2\) with
\[
a w_i+w_j=1,\qquad t_j\mid t_i,\qquad t_i/t_j\mid a.
\tag{3}
\]
The lower bound \(a\ge2\) uses both weights below \(1/2\). In reduced fractions the denominator of \(1-a w_i\) is \(t_i/\gcd(t_i,a)\), proving both divisibilities. A target equal to its source forces a Fermat weight \(w_i=1/t_i\).

For \(J\subseteq[4]\) put \(t_J=\operatorname{lcm}_{j\in J}t_j\) (including \(t_\varnothing=1\)) and \(u_i=1/w_i\). The multiplication rule \(\Lambda_b\Lambda_c=\gcd(b,c)\Lambda_{\operatorname{lcm}(b,c)}\) gives
\[
\nu_w(d)=\frac1d\sum_{J:t_J=d}(-1)^{4-|J|}\prod_{i\in J}u_i.
\tag{4}
\]
Equivalently, multiply \(\nu_w(d)\) by \(d/\prod_i u_i\) to obtain \(\sum_{K\,{\rm allowed}}(-1)^{|K|}\prod_{i\in K}w_i\), where \(K\) is a set of **removed** variables. For each \(p\mid d\), set \(S_p=\{i:v_p(t_i)=v_p(d)\}\); then allowed means \(S_p\not\subseteq K\) for all \(p\). Call a variable mandatory when some \(S_p\) is its singleton (so it cannot be removed). No positivity assumption on smaller formal subproducts is used in (4).

## 3. Case of a single maximal denominator

Suppose a denominator equals \(d\), and let \(T\) be the variables with denominator \(d\), \(R\) the rest. Multiplication of the \(T\)-factors and the idempotent \(\Lambda_d/d\) give
\[
\nu_w(d)=\frac{\mu_T-(-1)^{|T|}}{d}\mu_R+(-1)^{|T|}\nu_R(d),\qquad
\mu_L=\prod_{i\in L}(u_i-1).
\tag{5}
\]
Here \(\nu_R(d)\) is a coefficient in the formal subproduct, and \(\Lambda_d/d\) times that subproduct is \(\mu_R\Lambda_d/d\). If \(|T|\ge2\), the first term is positive. For odd \(|T|\ge2\) there is only one remaining variable so \(\nu_R(d)=0\); for even \(|T|\ge2\), at most two variables remain with proper divisors of \(d\), and the only possible primitive contribution is their positive pair term. The argument also covers a block of size at most three having a unique maximal denominator, when it has at least two occurrences of that denominator.

Let now \(T=\{A\}\), with the other three variables \(B,C,E\). If their lcm is less than \(d\), (5) is positive. Otherwise let \(M\) mark those of \(B,C,E\) whose **omitted** pair of denominators has lcm \(d\). By (4), or direct expansion in (5), the sign is the sign of
\[
L=(1-w_B)(1-w_C)(1-w_E)-w_A\Bigl(1-\sum_{i\in M}w_i\Bigr).
\tag{6}
\]
If \(|M|\ge2\), the product of the two corresponding \(1-w_i\) is strictly larger than \(1-\sum_{i\in M}w_i\); the third factor is \(>1/2>w_A\). This proves \(L>0\) whether the parentheses are nonnegative or negative.

If \(M=\varnothing\), each of the three proper denominators supplies a prime power not attained by the other two (otherwise that remaining pair attains \(d\)). In particular they are pairwise incomparable, so each variable can only target itself in (3), hence is a Fermat weight with \(t_i\ge3\). If \(A\) targets one of these variables, \(d/t_i\) has at least two distinct prime factors, so by (3) its multiplier is \(\ge6\); if it targets itself then \(w_A=1/d\le1/6\). Thus \(w_A\le1/6<(2/3)^3\), proving the claim.

If \(M=\{E\}\), the denominators of \(B,C\) are incomparable proper divisors with lcm \(d\), and (6) reduces to checking \((1-w_B)(1-w_C)>w_A\). If \(A\) targets \(B\) or \(C\), this follows from (3) with multiplier at least 2 and the other complementary weight \(>1/2\); if \(A\) targets itself it follows from \(d>4\). It remains to consider \(A\) targeting \(E\). Each of \(B,C\) can target only itself or \(E\). If both target \(E\), their denominator ratios over \(t_E\) are incomparable and their lcm \(d/t_E\) is \(\ge6\); (3) gives \(w_A<1/6\). If at least one is self-targeting and the multiplier of \(A\) is \(\ge3\), the product is \(>(2/3)(1/2)=1/3>w_A\). If that multiplier is 2, then \(t_E=d/2\), since \(t_E<d\) and \(d/t_E\) divides 2. At least one of \(B,C\) then has the full 2-part of \(d\), hence cannot target \(E\): targeting \(E\) would force \(t_E\) to divide its proper divisor \(t_i\mid d\), giving \(t_i=t_E\). This variable therefore has a Fermat weight with even denominator \(\ge4\). The other is either Fermat of denominator \(\ge3\) or targets \(E\) with multiplier \(\ge3\), since multiplier 2 would give \(w_i=w_A\) and the same denominator \(d\). Thus the product is at least \((3/4)(2/3)=1/2>w_A\). This finishes all cases. For a unique-maximal-denominator block of size at most three with only one occurrence of its maximal denominator, (5) gives positivity unless its two other proper denominators have lcm equal to the maximal one; in that case the same inequality for the pair applies and \(A\) can only target itself or one of the pair. Thus each such block with \(1\le |L|\le3\) has positive primitive coefficient.

## 4. Several maximal denominators, with some shared lower denominator

Here maximal means maximal under divisibility in the set of denominators, and a variable is shared if its denominator divides two or more **distinct** maximal denominators. A shared variable is not itself maximal.

If there are exactly two distinct maximal denominators \(D_1,D_2\), each has a prime where its exponent is strictly larger. The shared variables cannot attain either such exclusive maximum. If both nonmaximal variables are shared and the maximal classes are singletons, their two representatives are both mandatory. The sum in (4), in its normalized removal form, is the product of \(1-w_i\) for the shared pair. If there is just one shared variable \(E\) and a fourth variable whose denominator divides only \(D_1\), then the representative for \(D_2\) is mandatory (the \(D_2\)-exclusive prime). The same is true if the fourth shares the maximal denominator \(D_1\). After retaining the \(D_2\) representative, every unfulfilled prime clause involves the \(D_1\) representative, possibly the fourth variable, but never \(E\). The resulting removal polynomial on those two variables is \(1-w_i-w_j\) when both can separately be removed but not both, and \(1-w_j\) when the \(D_1\) representative is forced. There is at least one clause by incomparability (the \(D_1\)-exclusive prime). Both polynomials are positive and are multiplied by \(1-w_E>0\).

The remaining case has three distinct maximal singleton denominators \(D_1,D_2,D_3\) and one shared variable \(E\), of denominator \(e\). The \(E\) weight is \(1/e\), since its only possible target is itself. Let \(I_0\) be the removal polynomial on the three maximal variables with \(E\) retained; let \(I_1\) be that with \(E\) removed, omitting its own monomial weight. The total is \(I_0-w_E I_1\). Since \(e<d\), at least one \(S_p\) does not contain \(E\), so removal of all three maxima is forbidden even with \(E\) retained. Any additional restrictions when \(E\) is removed forbid only pairs (if they forbid anything): an \(S_p\) containing \(E\) also contains all the at least two maxima divisible by \(e\), and the triple was already forbidden. Thus \(I_1\le I_0\), since pair terms have positive coefficient. It suffices to prove \(I_0>0\). It is at least 1 minus the sum of the weights of the nonmandatory maxima. If there is any mandatory one, the other two weights sum to less than 1.

Suppose there is no mandatory maximal variable. For each \(D_i=e k_i\) divisible by \(e\), we have \(k_i\ge2\) and \(w_i\le (1-1/e)/k_i\). Indeed it can target only itself (giving weight \(1/(e k_i)\)) or \(E\), in which case (3) forces its multiplier to be divisible by \(k_i\). When \(e\) divides all three, the \(k_i\) are pairwise incomparable. Their reciprocals sum to at most 1 except for \((2,3,5)\) up to order: if the smallest is \(\ge3\) bound by \(1/3+1/4+1/5\); if smallest is 2, the rest are odd, and when the next is 3 the last is either 5 or at least 7. In the exceptional triple each of the primes 2, 3 and 5 has its extra exponent attained by just one of the maxima, contradicting that none is mandatory. Therefore the three weights sum to less than 1.

When \(e\) divides only \(D_1,D_2\), the remaining variable can only target itself and has weight \(1/D_3\le1/3\). If \(\min(k_1,k_2)\ge3\), bound the sum by \(1/3+1/4+1/3<1\). If the smallest is 2, the other is odd and, when at least 7, \(1/2+1/7+1/3<1\). In the possibilities \((2,3)\) and \((2,5)\), absence of a mandatory maximum forces \(D_3\) to match the larger exponents of both 2 and the other prime, so \(D_3\ge2 k_2\) when \(k_1=2\). Now \((1-1/e)(1/2+1/k_2)+1/(2k_2)<1\). This proves positivity in every shared case.

## 5. Unshared blocks and the exceptional curves

If there are several distinct maximal denominators and no shared variable, partition all indices into blocks according to the unique maximal denominator divisible by their own. Every block has at most three variables. It inherits \(\overline{(C2)}\): for a subset of a block with maximal denominator \(b\), each of its integer weights and hence their gcd is divisible by \(d/b\). A numerator degree divisible by this gcd must come from a variable whose denominator divides \(b\); there are no such variables outside the block. Scaling each block to degree \(b\) preserves the condition. In at most three variables, \(\overline{(C2)}\) implies \((C2)\) (Saito's small-rank result, Hertling–Kurbel Lemma 2.5, explicitly [Hertling–Mase Remark 6.9](https://link.springer.com/article/10.1007/s10801-022-01138-x)); hence each block is a genuine weight system with a nonnegative divisor. The last sentence of §3 and the singleton case give each block a primitive root of its own maximal order.

Use the following elementary observation about products of eigenvalues from rational cyclotomic multisets. If each factor offers all primitive roots of a prescribed order \(b_j\), then their products can realize order \(d'=\operatorname{lcm}(b_j)\) or \(d'/2\) (not a half-order when \(d'\) is odd). For each odd \(p\), modulo \(p^{e_p}\) at the largest exponent \(e_p\), the primitive residues from at least one factor attaining \(e_p\) can be varied among all units independently of choices at the other primes. Choose the sum nonzero modulo \(p\); there are at least two unit residues modulo \(p\). At 2, the parity of the sum at the highest positive exponent \(e\) is the number of factors attaining \(e\) modulo 2. If that count is odd we have full order. If it is even and \(e=1\) we lose exactly that 2; if \(e\ge2\), varying one highest unit by 2 modulo 4 makes the sum \(2\bmod4\), losing exactly one factor of 2. Chinese remaindering produces local units with all prescribed components simultaneously.

Thus if full order \(d\) fails, the number of blocks whose maximal denominator attains the largest positive 2-exponent must be even. If such a block is a singleton it is a Fermat weight of order \(b\ge3\) and offers all nontrivial \(b\)-th roots. In particular it offers the full odd part with lower 2-exponent (order \(b/2\ge2\)); using that order for this one block flips the top parity and gives full \(d\). With four variables and at least two blocks of the top exponent, the only remaining possibility is two blocks of exactly two variables each. For a block of two variables of the same denominator \(b\), its divisor is \(c\Lambda_b+1\) with \(c=((u_1-1)(u_2-1)-1)/b>0\), so it is flexible in the same sense.

Otherwise a two-variable block has denominators \(a\mid b\) with \(a<b\). The variable of denominator \(a\) must target itself and is Fermat. If the other is Fermat too, its full nontrivial root set similarly permits flipping the 2 exponent (use its \(b/2\) order and any first-factor eigenvalue, whose 2 exponent is smaller unless \(a\) already attains it; in the latter case use order \(a/2\) in that first factor as well to lower the block). More explicitly, for the whole two-Fermat block if \(v_2(a)<v_2(b)\) one chooses \(b/2\) and obtains a product that reduces the top 2 exponent; if \(v_2(a)=v_2(b)\) choose primitive orders \(a,b\) and their product already reduces it. The odd part remains full by the CRT argument.

If the other variable targets the first with multiplier \(k\), the block is the weight system of \(x^a+x y^k\), with \(b=ak/g\), \(g=\gcd(a-1,k)\). Direct multiplication gives
\[
D_{\rm block}=g\Lambda_b-\Lambda_a+1.
\tag{7}
\]
If \(g\ge2\), this includes every \(b\)-th root. If \(g=1\), it includes every \(b\)-th root not in the \(a\)-th root subgroup and also 1. The only way it does not contain the full odd part at some reduced 2-exponent is \(b/2\mid a\), hence \(k=2\) and \(a\) even. It is then precisely the \(D_{a+1}\) block, with nontrivial eigenvalues exactly the roots having full 2-exponent in \(b=2a\). If one of the two blocks is flexible, varying just that block flips the top parity and produces full order. If both are of this \(D\) type, their top 2-exponents coincide by the initial parity requirement. If one odd part divides the other, take eigenvalue 1 of the smaller and a primitive eigenvalue of the larger to get full \(d\). Otherwise each block must contribute a nontrivial eigenvalue to obtain the full odd part, since each supplies an odd prime power not furnished by the other. Their top 2-parities cancel. The maximum 2-exponent of the product is then at most one below full, and exactly one below is possible by the CRT choice already proved. This is precisely (2), completing the classification.

## 6. Prior and a separate all-dimensional restricted observation

Hertling–Zilke's already explicit examples and finite verification, their root-of-unity product rules §2 and atomic formulas §4, and Hertling–Mase's 2022 follow-up are antecedents. Searches for their exact Problem 5(b), four-variable primitive monodromy and Saito's stated exceptional \(D\)-pairs located no later exact classification. The polynomiality-only form of the result above is not the assertion that all weight systems satisfying (1) are realizable by isolated singularities.

The same CRT observation also proves the weak primitive-or-half assertion for every Thom–Sebastiani sum of standard Fermat, chain, and loop atoms with exponents at least 2, in arbitrary dimension. In a chain \(w_i=(1-w_{i-1})/a_i\) with \(w_0=0\), the reduced denominators are nested in divisibility, so the index block attaining the maximal denominator is a final interval. In a loop they are all equal by cyclic divisibility. Formula (5) therefore gives a positive top coefficient in each atom, because any earlier chain denominators are strictly smaller and the maximal-weight factor has \(\mu_T>1\). The only possible weight \(1/2\) in such a chain is its initial quadratic, and if it is not the sole variable then the next denominator is \(2a_2>2\), so that quadratic is not in the top block. A sole quadratic has its primitive order-2 eigenvalue. This covers the standard nondegenerate invertible-atom scope; it does not prove the meaningful unrestricted higher-dimensional weak conjecture under a reduced/nontrivial normalization.
