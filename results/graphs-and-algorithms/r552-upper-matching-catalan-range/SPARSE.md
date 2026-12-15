# Near-perfect matchings under sparse perturbations of the block union

**Structural lemma.** This treats one class of graphs in the remaining high-size window. It does not establish a stability theorem forcing arbitrary graphs into that class.

Let $H$ be the disjoint union of $q$ labeled copies of $K_{d,d}$, $M=qd$, and let $G$ be any simple $d$-regular graph on the same vertices. Write $R=|E(G)\setminus E(H)|=|E(H)\setminus E(G)|$. The following uses no bipartiteness assumption on $G$, and a new edge can join vertices in the same part of one block.

**Proposition.** Put $k=M-s$, $0\le s\le M/3$, with integral $s$. If
\[
 0< R/d\le\frac{1}{4096(1+s/q)},
 \tag{1}
\]
then $m_k(G)<m_k(H)$.

## 1. A uniform estimate for fixed insertions

Write $m=m_k(H)$, and fix $h$ disjoint prescribed edges, not necessarily in $H$. In block $i$, their endpoints remove $a_i,b_i$ vertices of its two parts; $\sum_i(a_i+b_i)=2h$. The number of completions by $k-h$ edges of $H$ is at most
\[
 (\mathrm e/d)^h m.
 \tag{2}
\]
If $h>k$ there is nothing to prove. Otherwise, for fixed completion sizes $t_i$ in the blocks, $\sum_i t_i=k-h$, their number is
\[
 \prod_i \binom{d-a_i}{t_i}\binom{d-b_i}{t_i}t_i!.
\]
The two total deletion budgets $\sum_i a_i$ and $\sum_i b_i$ need not be $h$. To balance them without changing this product we give a direct interpolation proof below.

For each block put $c_i=(a_i+b_i)/2$, $j_i=d-c_i-t_i$, so $\sum_i j_i=s$. If every $c_i$ is integral, log-concavity of $p\mapsto\binom p{t_i}$ gives the bound by the balanced count with both sides $d-c_i$. For the general case the number of odd $a_i+b_i$ is even. Round half of their $c_i$ up and half down, leaving integers unchanged; let $\ell_i$ denote the rounding and $\ell_i'=2c_i-\ell_i$ its opposite. Then $\sum_i\ell_i=\sum_i\ell_i'=h$. By the same log-concavity,
\[
 \binom{d-a_i}{t_i}\binom{d-b_i}{t_i}
 \le\binom{d-\ell_i}{t_i}\binom{d-\ell'_i}{t_i}.
\]
Cauchy–Schwarz over the vectors $(t_i)$ gives the geometric mean of the two balanced completion counts. For the first of these, writing $j_i'=d-\ell_i-t_i$ and $(d)_a=d(d-1)\cdots(d-a+1)$,
\[
 \sum_{\sum j_i'=s}\prod_i (d-\ell_i)!\frac{\binom{d-\ell_i}{j_i'}}{j_i'!}
 \le m\prod_i (d)_{\ell_i}^{-1}
 \le m(\mathrm e/d)^h.
\]
Here $m=(d!)^q\sum_{\sum j_i=s}\prod_i\binom d{j_i}/j_i!$; $(d)_a\ge(d!)^{a/d}\ge(d/\mathrm e)^a$ by comparing geometric means. The second count satisfies the same bound, proving (2).

## 2. One inserted edge has a uniform loss

Write $u=s/q$. A fixed edge of $H$ occurs in
\[
 A=\frac{k}{qd^2}\,m=\frac{1-u/d}{d}\,m
\]
matchings of size $k$, by edge transitivity. We claim that completions of any fixed edge outside $H$ by $k-1$ edges of $H$ number at most
\[
 A\left(1-\frac{1}{64(1+u)}\right).
 \tag{3}
\]

For a uniform $k$-matching in $H$, let $J_i$ be the number of vacant vertices on either side of block $i$, so $\sum_iJ_i=s$. Its probability mass is proportional to $\prod_i \binom d{J_i}/J_i!$, and $\mathbb E J_i=u$. If we remove one vertex from each side of block 1 and choose $k-1$ completing edges, the corresponding vacancy law on the reduced balanced blocks has density $(d-J_1)/(d-u)$ relative to the original law; this follows from the same factorial formula. Call this reduced law $\nu_1$, and write $\nu_2$ for the analogous reduction at block 2.

If the inserted edge joins two vertices in the same part of block 1, the ratio of completion counts to $A$, at completion size $t_1$ of this block, is
\[
 \frac{\binom{d-2}{t_1}\binom d{t_1}}{\binom{d-1}{t_1}^2}
 =\frac{d}{d-1}\frac{J_1}{J_1+1},\qquad J_1=d-1-t_1.
\]
The average under $\nu_1$ is at most $\frac{d}{d-1}\frac{u}{u+1}$ by concavity and $\mathbb E_{\nu_1}J_1\le u$. For $u\le d/3$, $d\ge3$, this gives a loss at least $1/(2(1+u))$. Condition (1) with $R\ge1$ ensures $d\ge3$.

Otherwise suppose the inserted edge joins blocks 1 and 2. At fixed completion sizes $t_i$ its completion count is exactly the geometric mean of the balanced counts with one internal deletion in block 1 or block 2. Thus the ratio to $A$ is the affinity $\sum_{\mathbf t}\sqrt{p(\mathbf t)p'(\mathbf t)}$ of their completion-size laws $p,p'$, where $p'$ is $p$ with blocks 1 and 2 exchanged. For $W=t_2-t_1$ we have under $p$
\[
 W=1+J_1-J_2,\qquad
 \mathbb E_p W=1-\frac{\mathbb E (J_1-J_2)^2}{2(d-u)}.
\]
The expectation on the right uses the original, symmetric law.

We have $\mathbb E (J_1-J_2)^2\le2u$. Indeed, condition on $J_1+J_2=\ell$. The conditional law of $J_1$ is the symmetric hypergeometric law with weights $\binom di\binom d{\ell-i}$ reweighted by $\binom\ell i$. The reweighting is nonincreasing in $|i-\ell/2|$, so it cannot increase the expected squared distance to $\ell/2$ (by opposite monotonicity, or by comparing two independent copies). The hypergeometric variance is $\ell(2d-\ell)/(4(2d-1))$, giving conditional second moment of $J_1-J_2$ at most $\ell$ (including zero for $\ell=0$). Average over $\ell$.

Hence $\mathbb E_p W\ge1/2$, $\mathbb E_{p'}W\le-1/2$, and
\[
 \mathbb E_p W^2=\mathbb E_{p'}W^2
 \le2+\frac{2d}{d-u}\mathbb E(J_1-J_2)^2\le2+6u.
\]
Cauchy–Schwarz applied to $W(\sqrt p-\sqrt{p'})(\sqrt p+\sqrt{p'})$ yields
\[
 1\le(\mathbb E_p W-\mathbb E_{p'}W)^2
 \le8(2+6u)\left(1-\sum_{\mathbf t}\sqrt{p(\mathbf t)p'(\mathbf t)}\right).
\]
This proves (3).

## 3. Comparison

Deleting the $R$ missing edges from $H$ destroys at least $RA-\binom R2(\mathrm e/d)^2 m$ matchings, by the first two inclusion-exclusion terms and (2). The matchings of $G$ using exactly one new edge number at most $RA(1-1/(64(1+u)))$ by (3), even if all missing edges are restored for their completions. Those using at least two new edges number at most
\[
 m\sum_{h\ge2}\binom Rh(\mathrm e/d)^h
 \le \tfrac12m(\mathrm e R/d)^2\exp(\mathrm e R/d).
\]
For $b=R/d$ this gives
\[
 \frac{m_k(H)-m_k(G)}m
 \ge\frac{b}{96(1+u)}-\frac{\mathrm e^2 b^2}{2}(1+\exp(\mathrm e b))>0
\]
under (1), as claimed.
