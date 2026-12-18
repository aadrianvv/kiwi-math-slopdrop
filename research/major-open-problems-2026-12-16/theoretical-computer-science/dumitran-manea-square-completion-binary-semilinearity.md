# Semilinearity for binary prefix-suffix square completion

Given a word \(w\), a right square completion appends a nonempty \(x\) when \(w\) ends in \(yxy\); a left completion prepends \(x\) when \(w\) begins in \(yxy\). The word \(y\) may be empty. Let \(L(s)\) consist of the words reachable from a fixed seed \(s\) by finitely many such steps in either direction, including zero steps. We establish:

* If \(s\) has at most two distinct letters, the Parikh image of \(L(s)\) is effectively semilinear.
* For any finite alphabet of letters present in \(s\), the Parikh image contains a computable full coordinate orthant. Also, fixing the counts of all but any one letter always gives an effectively semilinear one-dimensional section.

This gives an affirmative binary answer to the Dumitran–Manea semilinearity question from WORDS 2015, recorded as [Néraud, *Conferences WORDS, years 1997–2017*, Question 1.5.15.3](https://bulletin.eatcs.org/index.php/beatcs/article/download/540/533#page=11). The underlying operation is from [Dumitran–Manea, *Prefix-Suffix Square Completion*, WORDS 2015, pp.147–159](https://link.springer.com/book/10.1007/978-3-319-23660-5); the exact convention \(x\in\Sigma^+,y\in\Sigma^*\) is also explicit in [Dumitran's thesis, printed p.15](https://arxiv.org/pdf/2501.06949#page=16). Linear-time word membership and the existence of non-context-free examples discussed in the thesis do not decide Parikh semilinearity. A targeted search did not find the binary resolution or the orthant result. No semilinearity claim for three or more letters is made.

## 1. Two coprime directional pumps

Take \(s\ne\varnothing\), listing its distinct letters as \(a_1,\ldots,a_d\). Write \(\Psi(s)\) for its Parikh vector. First construct a right-only script with an integer repetition factor \(k\ge2\). The current word \(w\) always begins with \(s\). At stage \(i\), turn \(w\) into \(w^k\) by repeatedly duplicating the suffix \(w\), allowed with the empty \(y\). Append a fixed prefix \(P_i\) of the original seed ending in \(a_i\), which is thus also a prefix of \(w\).

The last extension uses only square completions: if the current suffix is \(q^2\) and \(q=bv\) with first letter \(b\), the suffix \(v b v\) permits appending \(b\). Afterward the suffix is \((v b)^2\), a one-step rotation. Starting from the suffix \(w^2\) of \(w^k\), this lets us append letters of \(w\) from its beginning in order. We need at most \(|s|\le|w|\) of those letters. Having appended \(P_i\), the last letter is \(a_i\); append another \(m_i\) copies of that single letter, with \(m_i\in\mathbb N\) arbitrary, by ordinary one-letter duplication.

After all \(d\) stages the resulting word \(sV\) has Parikh vector
\[
 \mathbf c_k+\sum_{i=1}^{d} k^{d-i}m_i e_{a_i},
\]
where \(\mathbf c_k\) is the fixed vector for \(m_1=\cdots=m_d=0\). Indeed each later stage multiplies all previous counts by \(k\) before adding fixed counts and its own new pump. Apply the construction with \(k=2\), and independently reverse the construction with \(k=3\) on the reversed seed to produce a left-only script yielding \(Us\) and coefficients \(3^{d-i}\). To combine the two scripts, first obtain \(Us\) and then replay the right-only script on its suffix \(s\). Every suffix test in that script still sees a valid suffix of the growing \(sV\); it never needs any letter of \(U\). Therefore \(UsV\) is reachable and the two scripts' pump variables are independent.

The resulting Parikh vectors are
\[
 \mathbf c+\sum_{i=1}^{d}\big(2^{d-i}m_i+3^{d-i}n_i\big)e_{a_i}
 \qquad(m_i,n_i\in\mathbb N)
\]
with a fixed \(\mathbf c\). Each coordinate's two increments are coprime. The elementary two-generator numerical-semigroup bound gives all sufficiently large integers in each coordinate, independently; e.g. for coprime \(u,v\), every integer at least \((u-1)(v-1)\) is in \(u\mathbb N+v\mathbb N\). This proves the full computable orthant assertion. An empty seed generates only itself.

## 2. A bounded derivation description when only one count is free

Fix a free letter \(a\), and fix the counts of every other letter in the desired output. Call all other letters protected, and let \(K\) be their total in the target. If the seed contains too many copies of any one of them, the section is empty. All words in a derivation to this section have at most \(K\) protected letters because no step deletes letters.

Call a step heavy if it adds any protected letter; there are at most \(K\) such steps. Between two successive heavy steps, every extension is a positive run of \(a\)'s. On either end, if the endpoint is not \(a\), keep the first pure-\(a\) extension on that end as a **marked activation step**. Once that extension occurs the end stays equal to \(a\) for the rest of the no-heavy segment, since all later extensions there are pure \(a\) and operations at the opposite end do not change it. Thus each no-heavy segment has at most two activations, and the full derivation has at most \(K+2(K+1)\) marked steps, counting heavy steps and activations.

Between consecutive marked steps, every extension occurs on a side whose endpoint is already \(a\). All such steps can be replaced by a single pair of arbitrary pure-\(a\) additions, one on each active side, with the same intermediate word before the next marked step. In fact each letter in these additions can be duplicated separately using the empty-\(y\) rule; and the original additions have the same total effect since left and right additions commute. The order in which different sides become active is retained among the boundedly many marked steps. Conversely any such bounded script, in which the marked steps are valid square completions and each positive pure pump has the stated active endpoint, is an actual finite derivation.

The existence of a script and its final number of \(a\)'s is a finite existential Presburger condition. Here are the explicit encodings. Each word variable, including the intermediate words and all factors of marked completions, has a protected subsequence of length at most \(K\). Enumerate each such subsequence and write its word uniquely as
\[
 a^{r_0}b_1a^{r_1}\cdots b_j a^{r_j},
 \qquad r_i\in\mathbb N ,
\]
with fixed protected letters \(b_1,\ldots,b_j\). For a fixed choice of the subsequences, equality of words is either impossible or equality of corresponding run lengths. Concatenation concatenates the protected subsequences, adding the adjacent run lengths at each join; this also works for factors with no protected letters. Hence the conditions \(w=u y x y,\ w'=w x\), or \(w=yxyu,\ w'=xw\), are finite linear constraints after choosing the protected subsequences of \(u,x,y,w,w'\). Reuse the same factor variable at both occurrences of \(y\) and of \(x\); require \(x\ne\varnothing\). Requiring at least one protected letter in a heavy addition, or zero in an activation, is a constraint on the chosen subsequence, and requiring the correct old endpoint is an equality or strict inequality on its outer run length. Pure pumps are concatenations with unconstrained powers of \(a\) on each active side and zero on inactive ones. The seed and prescribed output subsequence counts are fixed, and the free output count is the sum of its run-length variables. Taking a finite disjunction over script lengths, types and protected subsequences and projecting yields an effective semilinear section.

Finally in the binary case, outside the orthant from §1 there are only finitely many rows or columns at fixed values of one letter count. The intersection with each is a section from §2, and a finite union with the orthant is semilinear. In the unary case every length at least the nonempty seed's length occurs by one-letter duplication. The binary conclusion therefore includes seeds on smaller alphabets, and no assumption of a bounded number of steps was imposed on the original language.
