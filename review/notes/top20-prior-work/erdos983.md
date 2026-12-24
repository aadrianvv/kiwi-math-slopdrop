# Novelty audit: bundle erdos983 (Erdős problem 983, part (ii))

> **Prior-work read only (12 December 2026).** No proof was read for correctness and no computation was replayed. This file is not a review report and has no row in the ledger. Research drafts were read at public `work-research` commit `20ebe00`; `kiwi-main` in the text means this repository's catalog tree and `solved/` means the comparison collection `1337isnot1337/solved-conjectures`. The verdict words used below (NEW; NEW, CLOSE PRIOR ART; PARTLY KNOWN; KNOWN) are the reader's own scale. The coordinator's mapping to the campaign's `prior_work` classes, and the limits of this pass, are in [README.md](README.md).

Audit date: 12 December 2026. This audit covers novelty only. Proofs were not checked.

## Summary table

| ID | Verdict | Confidence | Closest prior work | One-line reason |
|---|---|---|---|---|
| R015 (LEAD) `research/early/support/PROOF.md`: $f(k,n)=n^{B(\theta)+o(1)}$ for $t=k-\pi(n)=n^{\theta+o(1)}$, $k=o(n)$ | NEW, CLOSE PRIOR ART | medium | Erdős–Straus in Erdős 1970 (endpoints $k=\pi(n)+1$ and $k\sim cn$). Price/GPT-5.5 Pro, forum 30 Apr 2026 (small-$t$ lower bounds). Guillabert–Camelo GitHub draft dated 5 Dec 2026 (threshold at $t\asymp\pi(n^{1/3})$; I could not open it). | I found no published or posted determination of the exponent for $1/3<\theta<1$. The $\theta\le1/3$ piece ($B=1/2$) follows almost directly from Erdős–Straus plus a construction. The cube-root threshold and the small-$t$ sharp constant, which the statement file also cites as companion results, appear to have been claimed independently a week earlier in an unrefereed draft. |
| R147 (secondary) `research/early/support/near-full.md`: asymptotic for $g_r(n)$, the minimum deletion from $[n]$ such that no $r$ primes support more than $r$ integers, plus a divergence criterion for $f(n-g,n)$ | NEW | medium-low (light pass) | Woett, erdosproblems forum post 936 (8 Oct 2025), which only asks the question and gives $g(n)\gtrsim\pi(n)$. Landau's count of integers with $r$ prime factors (classical tool). | The question comes from a forum comment, not from Erdős. I found no later answer. The method is classical counting. |

## Most important findings

1. **Status on erdosproblems.com (OPENED, fetched 12 Dec 2026).** Problem 983 is still listed as **open** in the community database (`teorth/erdosproblems` data/problems.yaml: `status: open`, `last_update: 2025-08-31`). The page was last edited on 18 January 2026. It shows 7 comments and **0 proof claims**, and posting new comments has been suspended. Nothing on the page or in its thread says that part (ii) has been resolved. The only AI result recorded there is Liam Price's GPT-5.5 Pro disproof of **part (i)** (30 Apr 2026). The AI-contributions wiki lists it as "Partial result (solution to first part)", and Formal Conjectures marks part (i) `research solved` and part (ii) `research open`.
2. **Possible concurrent work on part (ii) (UNVERIFIED).** Search snippets describe a GitHub repository, `max-otc/crx-erdos-983` ("Erdős Problem #983, second question: working draft", by Max Guillabert (CRX) and C. Camelo (Warwick), paper dated **5 December 2026**, not refereed). The snippets credit it with the following:
   - $f(\pi(n)+s,n)\sim2\pi(\sqrt n)$ **if and only if** $s=o(\pi(n^{1/3}))$;
   - at $s=\pi(n^{1/3})$, $0.33585\le\liminf f/(2b)\le\limsup f/(2b)\le0.60250$;
   - a refutation of a 2025 claimed equivalent (presumably Woett's).

   This overlaps strongly with the repository's `sharp.md` (the sharp constant for $t=o(n^{1/3}/\log n)$) and in part with `threshold.md`/`crossover.md`. PROOF.md's statement cites both of these. The repository now returns 404 (GitHub, raw, and a session add_repo attempt), so I could not read it. **Neither the repository's PRIORITY.md nor transition-prior.md mentions it.**
3. **Conflicting forum estimate.** Woett's post 936 (8 Oct 2025, OPENED) claims $f(k,n)=(4+o(1))\sqrt n/\log n$ for all $\pi(n)<k<(3/2+o(1))n/\log n$. That would give $B(\theta)=1/2$ for every $\theta<1$, contradicting R015 for $\theta>1/3$. The repository notes give a specific small witness against Woett's modified construction, and the Guillabert–Camelo draft reportedly also refutes "an equivalent claimed in 2025". The forum thread itself contains no correction. Anyone presenting R015 must state and justify this disagreement explicitly, and the repository notes already do so.
4. **No overlap with the competing collection.** A grep for "983" in `repos/solved/` matches only hashes and numeric data. Searches for "Straus" and "prime support" hit unrelated entries: the τ-conjecture "adaptive prime-support obstruction", Straus coprime sumsets (problem 432), and Motzkin–Straus.

---

## Source problem (common to both results)

- **Erdős, P., *Some applications of graph theory to number theory*, Proc. Second Chapel Hill Conf. on Combinatorial Mathematics and its Applications (1970), 136–145.** PDF: https://users.renyi.hu/~p_erdos/1970-20.pdf. OPENED (PDF text extracted).
  - p.138: definition of $f(k,x)$ for $k>\pi(x)$. It is the smallest integer such that "there always are $f(k,x)=r$ primes … for which more than $r$ $a$'s" are composed of them. The text notes that $f$ is non-increasing in $k$.
  - (10): $f(\pi(x)+1,x)=(2+o(1))\pi(x^{1/2})$, joint with Straus.
  - (11): the asymptotic for $k\sim cx$.
  - (14): the upper bound $2\pi(\sqrt x)+1$.
  - (16)–(17): the polygon construction.
  - (18): the Erdős–Straus conjecture $2\pi(x^{1/2})-f(\pi(x)+1,x)\to\infty$, which is part (i).
  - p.144, after (31): "one could study $f(k,x)$ for $k=o(x)$ and $k>\pi(x)+1$, but I have not yet obtained as sharp results as (10) and (11)."

  Part (ii) is therefore an **invitation to study**, not a conjecture. The repository's description ("actual invitation to study") is accurate.
- **erdosproblems.com/983** (OPENED). Exact statement:

  > Let $n\ge2$ and $\pi(n)<k\le n$. Let $f(k,n)$ be the smallest integer $r$ such that in any $A\subseteq\{1,\dots,n\}$ of size $|A|=k$ there exist primes $p_1,\dots,p_r$ such that $>r$ many $a\in A$ are only divisible by primes from $\{p_1,\dots,p_r\}$. Is it true that $2\pi(n^{1/2})-f(\pi(n)+1,n)\to\infty$ as $n\to\infty$? In general, estimate $f(k,n)$, particularly when $\pi(n)+1<k=o(n)$.

  The page lists these results:
  - trivially $f(k,n)\le\pi(n)$;
  - Erdős–Straus [Er70b]: $f(\pi(n)+1,n)=2\pi(n^{1/2})+o_A(n^{1/2}/(\log n)^A)$, and $f(cn,n)=\log\log n+(c_1+o(1))\sqrt{2\log\log n}$ with $c=\Phi(c_1)$.

  The page credits "Additional thanks to: Wouter van Doorn". Revision history: on 2025-10-20 "at least $r$" was corrected to "$>r$", following Woett's post. It shows "Formalised statement? Yes".
- **Forum thread** https://www.erdosproblems.com/forum/thread/983 (OPENED, 7 posts):
  - **post 936, Woett, 8 Oct 2025.**
    - Explains the Erdős–Straus construction.
    - Claims $f(k,n)=(4+o(1))\sqrt n/\log n$ for $\pi(n)<k<(3/2+o(1))n/\log n$.
    - Expects a "phase-shift" between $cn/\log n$ and $cn$.
    - Asks for the slowest $g(n)$ such that $k<n-g(n)$ implies $f\to\infty$, noting $g=o(n)$ and "(I think)" $g(n)>(1-o(1))\pi(n)$.
  - **posts 3279/3281/3286, 16–17 Jan 2026.** CalebDeLeeuw asks about the order of quantifiers. T. Tao confirms that the primes depend on $A$.
  - **post 6104, Liam Price, 30 Apr 2026.** "GPT-5.5 Pro claims a disproof to the first question and gives a bound for the second question" (Overleaf link).
  - **post 6106, Nat Sothanaphan, 30 Apr 2026.** Points to Pomerance (1979) for $p_{N-i}p_{N+i}<p_N^2$.
  - **post 6525, Sothanaphan, 19 May 2026.** Exposition: $f(\pi(n)+1,n)=2\pi(\sqrt n)+1$ infinitely often, via a path construction with $n=p_N^2-1$.

  Nothing in the thread advances part (ii) beyond Woett's estimate and Price's bounds.
- **Formal Conjectures** `FormalConjectures/ErdosProblems/983.lean` (OPENED, raw file):
  - part (i) is `research solved`, crediting Price and GPT-5.5 Pro, Sothanaphan, and Pomerance [Po79, Corollary after Theorem 2.2];
  - part (ii) is `research open` and is formalised as an asymptotic equivalent $f(k(n),n)\sim\text{answer}(k(n),n)$ for every $k$ with $\pi(n)+1<k=o(n)$, which is a stronger reading than "estimate";
  - the upper bound $2\pi(\sqrt n)+1$ carries a `formal_proof` link to palomar-registry (PALOMAR-2026-11-29-000114).

  GitHub issue #1054 (OPENED via WebFetch) was opened on 12 Oct 2025 and closed by PR #7652 on 29 Oct 2026.
- **Pomerance, C., *The prime number graph*, Math. Comp. 33 (1979), 399–408**, DOI 10.1090/S0025-5718-1979-0514836-7. Metadata OPENED via Crossref. It is relevant to part (i) only.

---

## R015 (LEAD): `research/early/support/PROOF.md`

### 1. Claim and scope
Write $t=k-\pi(n)=n^{\theta+o(1)}$ with $k=o(n)$. The file claims $f(k,n)=n^{B(\theta)+o(1)}$, where
- $B=1/2$ for $\theta\le1/3$;
- $B=\max\{(5-9\theta)/4,\,D(\theta)\}$ for $1/3<\theta<1/2$;
- $B=D(\theta)$ for $\theta\ge1/2$;

and $D(\theta)=\sup_{r\ge3}(1-1/r-\theta)/(r-2)$.

Further points of scope:
- The upper bounds use the convention that every set gets a common prescribed number $r$ of primes.
- For $\theta\le1/3$ it adds a constant-factor version, $f\asymp\sqrt n/\log n$ for $1\le t\le c n^{1/3}/\log n$.
- The file explicitly leaves open an asymptotic equivalent throughout part (ii).
- The file also advertises companion results in other files: a sharp constant for small $t$ (`sharp.md`), a threshold at $\pi(n^{1/3})$ (`threshold.md`), the crossover $Sz^{-9/4}$ (`crossover.md`), a quantile result, and a uniform approximation within a factor $O(\log f)$.

### 2. Source
See above. Erdős 1970, p.144, invites the study of this range, and erdosproblems #983 part (ii) asks to "estimate" $f$. Both sources were OPENED.

### 3. Earlier and concurrent results
- **Erdős–Straus 1970 (OPENED).** Gives $f\le2\pi(\sqrt n)+1$ for all $k>\pi(n)$ by monotonicity, and the asymptotic at $k=\pi(n)+1$. Together with monotonicity and a construction, this yields $B=1/2$ for $\theta\le1/3$. The repository says the classical upper bound "suffices" there. The lower bound at $t\approx n^{1/3}$ still needs the repository's chain construction (or Woett's or Price's construction, if valid).
- **Woett, forum post 936, 8 Oct 2025 (OPENED).** Claims $f=(4+o(1))\sqrt n/\log n$ throughout $t\lesssim n/(2\log n)$. If this were correct, R015 would be false for $\theta>1/3$. The repository disputes the construction with an explicit witness: consecutive edges $pq,qs$ together with $2p,2q,2s$ give five integers on four primes. I did not check this witness, per the brief. The forum carries no correction.
- **Price / GPT-5.5 Pro, *A Sharp Hall Obstruction*, Overleaf, linked 30 Apr 2026.** UNVERIFIED: the Overleaf read-only page needs JavaScript and I could not retrieve the text. According to the repository's own description, its §3 gives $2m+1$ as an upper bound, lower bounds $\lfloor(m-1)/t\rfloor+1$ and $\lfloor2m/t\rfloor+1$ for $t\le2m$ (with $m=\pi(\sqrt n)$), and a lower bound by the $k$-th largest value of $\omega$. These lower bounds are of order $\sqrt n/(t\log n)$, i.e. exponent $1/2-\theta$, which is weaker than $B(\theta)$. They do not give R015. A third-party summary in goldbach-proofs issue #7877 (3 Dec 2026, OPENED via WebFetch) describes the same kind of bounds and explicitly does not claim an asymptotic for intermediate $k$.
- **Guillabert & Camelo, `github.com/max-otc/crx-erdos-983`, working draft `paper/erdos983.pdf` dated 5 Dec 2026.** UNVERIFIED: search-engine snippets only, and the repository returns 404 now. Reported content:
  - $f(\pi(n)+s,n)\sim2\pi(n^{1/2})$ iff $s=o(\pi(n^{1/3}))$;
  - constants $0.33585$ and $0.60250$ for $\liminf$ and $\limsup$ of $f/(2b)$ at $s=\pi(n^{1/3})$;
  - upper bounds for $s/m\to C$;
  - a refutation of a 2025 equivalent;
  - a Lean proof for part (i) submitted to a prize.

  This independently covers the content of `sharp.md` (the same range $t=o(n^{1/3}/\log n)$) and the "only if" direction at the cube-root scale. These are companion results cited in PROOF.md, not the exponent $B(\theta)$ itself. Nothing in the snippets indicates that it treats the polynomial range $\theta>1/3$.
- **Other trackers (OPENED).**
  - teorth AI-contributions wiki: 983 recorded as "Partial result (solution to first part)", 30 Apr 2026, literature status "Erdős (1970)", 19 May 2026.
  - erdosproblemaday.com/report/983: skipped, no attempt.
  - grandchallenge/MATH-PROGRAMME issue #2254 (Oct–Nov 2026): catalogue-only; it says the problem is not resolved.
- **arXiv and Crossref.** No paper on problem 983 or on this $f(k,n)$ was found. "Lines in the prime number graph" (Kominers, Mrazović, Pomerance, Solé, arXiv:2605.22752, OPENED abstract) is unrelated: it is about covering $(n,p_n)$ by lines.

### 4. Method
The tools are standard:
- an irregular Moore-bound / non-backtracking entropy argument for short bicycles (Alon–Hoory–Linial, *The Moore bound for irregular graphs*, Combinatorica 2002, DOI 10.1007/s003730200002; metadata OPENED);
- random sparsification with Harris/FKG;
- random $r$-uniform hypergraph lower bounds of the kind used for Hall obstructions and batch codes.

Combining them to get the piecewise exponent $B(\theta)$, including the $(5-9\theta)/4$ branch from chains of prime products, looks like genuine work rather than a routine corollary. The $\theta\le1/3$ case is essentially classical.

### Verdict
**NEW, CLOSE PRIOR ART, medium confidence.** The exponent formula for $1/3<\theta<1$ matched nothing I found. The $\theta\le1/3$ case is near-classical. The repository should do three things:
- treat the companion small-$t$ sharp constant and cube-root threshold as **concurrent with or anticipated by** the 5 Dec 2026 Guillabert–Camelo draft (unread);
- record that the repository's own commits touching these files are all dated 12 Dec 2026;
- handle the conflict with Woett's 2025 forum estimate explicitly, as it already does in PRIORITY.md.

Confidence is not high for two reasons: the Guillabert–Camelo draft and the Price note could not be read, and forum-, GitHub- and Zenodo-hosted work on Erdős problems is poorly indexed.

---

## R147 (secondary): `research/early/support/near-full.md`

### 1. Claim and scope
For fixed $r\ge2$, $g_r(n)$ is the minimum number of deletions from $[n]$ such that every set of $r$ primes supports at most $r$ remaining integers. The file claims
$$g_r(n)\sim\Big(2^{-r}+\sum_p\frac{p^{-r}}{p-1}\Big)\frac{n(\log\log n)^{r-2}}{(r-2)!\log n},$$
and that the same equivalent holds when the condition is required for all smaller sizes at once. As a corollary, for $g=o(n)$, $f(n-g,n)\to\infty$ iff $gL/(nJ^A)\to\infty$ for every fixed $A$, where $L=\log n$ and $J=\log\log n$. The one-prime threshold is stated as $\sim\pi(\sqrt n)$.

### 2. Source
Woett, erdosproblems forum post 936, 8 Oct 2025 (OPENED; the repository's link and date are correct). Woett asks for the slowest $g(n)$ such that $k<n-g(n)$ forces $f(k,n)\to\infty$, and remarks that $g=o(n)$ and "(I think)" $g(n)>(1-o(1))\pi(n)$. This is a forum question, not a problem of Erdős, and it is not part of the official statement of #983.

### 3. Earlier results
Erdős 1970 (11) gives $f(cn,n)\to\infty$ for fixed $c<1$, and this is the source of $g=o(n)$. Woett's examples for $f\le1,2$ near $k=n$ give lower-order thresholds of size $\pi(\sqrt n)$ and $\pi(n/4)$. I found no paper, forum post or draft answering the question. The claimed answer is consistent with Woett's guess $g\gtrsim\pi(n)$, since the threshold is of order $n(\log\log n)^{A}/\log n$ for every $A$. The tools are Landau's asymptotic for integers with exactly $r$ prime factors and block decompositions by the smooth part. These are classical.

### Verdict
**NEW, medium-low confidence (light pass).** It answers a question raised in a 2025 forum comment by classical counting, and I found no competing answer.

---

## Checks on the repository's notes

The notes checked are `PRIORITY.md`, `transition-prior.md`, and the 983-relevant parts of `PRIOR-WORK.md`.

**Accurate:**
- the citation of Erdős 1970: pages, equation numbers (10), (11), (16) and (31), and the p.144 invitation;
- the Formal Conjectures split into parts (i) and (ii), and the observation that part (ii) is formalised as an asymptotic equivalent, which is a stronger reading than "estimate";
- Pomerance's role in part (i);
- the dates and content of Woett post 936 and Price post 6104;
- Alon–Hoory–Linial (2002), whose existence I confirmed.

**Problems:**
- "the catalogue marks [part (i)] solved". This holds for Formal Conjectures. The erdosproblems.com status itself is still **open**: the community database was last updated 2025-08-31, and the site carries no proof claims. The note should say which catalogue it means.
- The notes say that the live site and forum returned HTTP 403. Both were reachable today, and all posts confirm the archived copy that the notes used.
- **Missing:** the Guillabert–Camelo working draft (`max-otc/crx-erdos-983`, dated 5 Dec 2026). It reportedly claims the cube-root threshold and the small-excess equivalent. Its availability is now uncertain because of the 404.
- **Missing:** goldbach-proofs issue #7877 (3 Dec 2026), a low-quality proposal that restates Price-type bounds. It is not substantive.
- Not verified by me: the Lean link `xccElephant/jsp-000816-lean`, the GitHub repositories `alpalbayrak91-boop/erdos-kucuk-degerler` and `VictorLiwentao/fc-palomar-proofs`, and the batch-code papers arXiv:1206.1996 and arXiv:1309.6506. None of them affects the verdicts.

## Searches run
- **erdosproblems.com:** /983, /forum/thread/983, /forum/thread/983/proof-claims, /history/983, /latex/983. All fetched with curl, HTTP 200.
- **Formal Conjectures:** the 983.lean raw file and issue #1054.
- **teorth/erdosproblems:** problems.yaml and the AI-contributions wiki.
- **WebSearch (extended), 5 queries:**
  - "Erdős problem 983 f(k,n) primes supported Erdős Straus";
  - "crx-erdos-983 OR Erdős Problem #983 second question threshold";
  - "Some applications of graph theory to number theory … cited 2025 OR 2026";
  - "Price GPT-5.5 Pro Sharp Hall Obstruction";
  - "arXiv 2026 Erdős problem 983 …";
  - plus a search for the date of the Guillabert draft.
- **arXiv API:** "Erdos problem 983", "prime number graph", Erdos AND Straus AND primes AND supported, Erdos AND 983, semiprimes AND Hall AND Erdos, and others. Only the unrelated arXiv:2605.22752 turned up.
- **Crossref:** a bibliographic query from 2024 onward, with no hits, plus metadata lookups for Pomerance 1979 and Alon–Hoory–Linial 2002.
- **Local:** a grep of `repos/solved/` for 983, Straus, prime support and erdos-983, and a grep of `repos/kiwi-main/`. Neither has overlapping content.

## Limits
- The Price/GPT-5.5 Pro Overleaf note, the ChatGPT share links and the Guillabert–Camelo GitHub draft could not be read. The Overleaf note and the share links need JavaScript. The Guillabert–Camelo draft returns 404, and the session has no access to it.
- zbMATH and Google Scholar citation searches on Er70b were not done. MR 0266845 was seen in a search summary only.
- Semantic Scholar was not used.
- A negative search is not proof of novelty.
