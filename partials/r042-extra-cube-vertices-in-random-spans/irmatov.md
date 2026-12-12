# A check of the span estimate in Irmatov (2024)

This note concerns Anwar A. Irmatov, [*On linear-combinatorial problems associated with subspaces spanned by* $\{\pm1\}$*-vectors*, arXiv:2405.05082v1](https://arxiv.org/abs/2405.05082v1), dated 8 May 2024. The page numbers below refer to that version. Its [Theorem 1.2, p. 3](https://arxiv.org/pdf/2405.05082v1#page=3), claims the leading asymptotic for the probability of an extra sign vector for every sample size up to one less than the ambient dimension. Xie already reports unresolved issues with the proof [on p. 3 of arXiv:2609.29756v1](https://arxiv.org/pdf/2609.29756v1#page=3). Here we give a specific contradiction to an intermediate bound used on p. 12. **The contradiction concerns Theorem 2.4. It does not disprove the asymptotic in Theorem 1.2.**

## What (2.18) counts

We follow Irmatov's indexing in which the ambient dimension is $n+1$.

* On [p. 4, (2.3)](https://arxiv.org/pdf/2405.05082v1#page=4), $\langle H\rangle^{\times s}_{\ne0}$ denotes **ordered** $s$-tuples of distinct projective points from $H$ whose representatives are linearly independent over $\mathbb R$. Here $\langle w\rangle$ is the line spanned by a nonzero vector $w$.
* On [p. 5, (2.9)–(2.12)](https://arxiv.org/pdf/2405.05082v1#page=5), $E_n=\{(1,b_1,\ldots,b_n): b_i\in\{\pm1\}\}$ gives one representative of each antipodal pair. A tuple $W=(w_1,\ldots,w_s)$ satisfies $KSO(s,n+1)$ if its real span contains a sign vector outside $\{\pm w_1,\ldots,\pm w_s\}$. Equation (2.11) imposes no requirement that every coefficient in the representing combination be nonzero. The condition is invariant under separate sign changes of the $w_i$, justifying its use on projective points in (2.12).
* [Theorem 2.4, p. 7, (2.18)](https://arxiv.org/pdf/2405.05082v1#page=7), asserts for sufficiently large $n$ that
$$
 \frac{\left|KSO(n,n+1)\cap\langle E_n\rangle^{\times n}_{\ne0}\right|}
 {2^{n^2}}\le \frac{n^2}{2^{n-1}}.                                    \tag{2.18}
$$

Let $w_1,\ldots,w_n$ be independent uniform sign vectors of length $n+1$. Normalizing the first coordinate of each to $+1$ gives independent uniform samples from $E_n$. The $2^{n^2}$ ordered outcomes are equiprobable. Both rank and the extra-vector condition are unchanged, so the left side of (2.18) is exactly the joint probability of full row rank and at least one extra antipodal pair. In particular there is no factorial normalization. The denominator counts all samples, including dependent ones.

## A lower bound from three rows

Before first-coordinate normalization require $y=w_1+w_2+w_3$ to be a sign vector. This happens with probability $(3/4)^{n+1}$, since at every coordinate the three signs must avoid the two monochromatic patterns. Conditional on the event, the $n+1$ coordinate triples are independent and uniform over the six allowed patterns. Up to sign these are
$$
 (1,1,-1),\qquad (1,-1,1),\qquad (-1,1,1).
$$
Their determinant has absolute value four. With conditional probability at least $1-3(2/3)^{n+1}$, all three types occur, giving row rank three.

Any $i$-dimensional real subspace of $\mathbb R^{n+1}$ contains at most $2^i$ sign vectors, since projection onto some $i$ coordinates is injective there, by a nonsingular minor of a basis matrix. Given the first three independent rows, the conditional probability of a first failure of independence during the remaining exposures is therefore at most
$$
 \sum_{i=3}^{n-1}2^{i-(n+1)}<\tfrac12.
$$
At full row rank $y$ cannot be any $\pm w_i$, by uniqueness of the coefficients in an independent family. Consequently the left side of (2.18) is at least
$$
 \frac12\left(\frac34\right)^{n+1}
 \left(1-3\left(\frac23\right)^{n+1}\right).
$$
The ratio of this bound to $n^2/2^{n-1}$ tends to infinity. Conditioning the sample on independence, or on distinct projective points, would only increase this lower bound.

## The full-support interpretation

A possible alternative reading arises from the use of (2.18) in [Lemma 3.3, pp. 11–12, especially (3.13)](https://arxiv.org/pdf/2405.05082v1#page=12). Under the [definitions on p. 8](https://arxiv.org/pdf/2405.05082v1#page=8), $R_m(p,n)$ is the probability that a random $p\times n$ sign matrix has independent rows and some $m$ of those rows have a sign-vector combination in which all $m$ coefficients are nonzero. Thus $R_m(m,m+1)$ requires a witness using every row. In (3.13) this probability is equated to the left side of (2.18) with $n=m$. The inclusion for a full-support witness gives a $\le$ in that direction for $m\ge2$, but equality fails for $m\ge4$.

To see strictness, take the three independent vectors
$$
 b_1=(1,1,-1,-1),\quad b_2=(1,-1,1,-1),\quad b_3=(1,-1,-1,1).
$$
Write $\mathbf1$ for the all-ones vector of length $m-3$, and $e_j$ for its coordinate unit vectors. Use the $m$ rows
$$
 (b_i,\mathbf1)\quad(1\le i\le3),\qquad
 (b_1,\mathbf1-2e_j)\quad(1\le j\le m-3).
$$
Subtracting the first row from the last $m-3$ rows proves independence. The span contains the extra vector $(b_2,\mathbf1-2e_1)$. Yet every sign vector in the span has its first four entries summing to zero, so that prefix must be one of the six vectors $\pm b_i$. Since the $b_i$ are independent, the coefficients of the second and third rows cannot both be nonzero. No full-support witness exists.

The proof of Theorem 2.4 itself also uses the unrestricted condition. On p. 7 the classes $E_n^m$ are defined using the **total** number of points of $E_n$ in the span, and [pp. 7–8, (2.19)–(2.21)](https://arxiv.org/pdf/2405.05082v1#page=8), count the tuples with extra points. Replacing the condition by full support would change the statement and would require a separate valid bound for that event. Merely weakening the equality in (3.13) to an inclusion does not remedy the contradiction in (2.18).

## Version check

The [arXiv submission history](https://arxiv.org/abs/2405.05082) listed only v1 when checked on 12 December 2026. The [author's TeX source for v1](https://arxiv.org/src/2405.05082v1) agrees with the printed numerator, denominator and bound in (2.18), and with the equality and inequality in (3.13). Searches by title, arXiv identifier and author with related terms in zbMATH, DataCite, Crossref, GitHub and Zenodo did not identify a correction or a revised publication addressing this issue. This search cannot exclude an unindexed correction. The mathematical observations above apply specifically to the cited version.
