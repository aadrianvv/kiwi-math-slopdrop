# Stanley's pure O-sequence conjecture in corank three — STATUS

*AI-generated research draft. It has not been peer reviewed.*

## Source question

Stanley, *Cohen–Macaulay complexes* (1977), §7, p. 59 ([pdf](https://math.mit.edu/~rstan/pubs/pubfiles/34.pdf#page=9)), asks whether the $h$-vector of the independence complex of every matroid is a pure $O$-sequence.
The case assigned here is corank three. For every rank-3 matroid $N$, decide whether $h(N^*)$ is a pure $O$-sequence, for arbitrary line sizes and for non-simple $N$ as well (or reduce non-simple $N$ to simple $N$).

## Verdict: PARTIAL

* **Simple $N$ (finite linear spaces, all line sizes): proved.** A full self-contained proof is in [`SIMPLE-CASE-PROOF.md`](SIMPLE-CASE-PROOF.md).
  **This is not new here.** The argument is "Theorem A" of the public repository <https://github.com/alandaitch/stanley-corank3> (`paper/simple_dual.tex`, v2.0, 28 Nov 2026). That repository is AI-generated, and by its own account no human has refereed it.
  For this report the proof was re-derived line by line, rewritten with the terse steps expanded, and re-implemented from scratch. The implementation was run on 552 linear spaces and on all 140,859 numerical inputs with board area ≤ 140 that satisfy the proof's hypotheses. No error was found.
* **Common class size** (every parallel class of $N$ has the same size $c$): proved, by dilating the simple-case ideal (§6 of the proof file; also in that repository).
* **General non-simple $N$ (parallel classes of different sizes): NOT solved.** No reduction to the simple case exists at the level of $h$-vectors (§3 below). The weighted case is the actual open part of corank three. The repository above also lists it as open.

**Not claimed.** Nothing is claimed for rank-3 matroids $N$ whose parallel classes have different sizes, beyond the known partial results listed in §2.

## 1. Statement proved

**Theorem.** Let $N$ be a loopless rank-3 matroid in which all parallel classes have the same size; in particular, $N$ may be simple. Then the $h$-vector of the independence complex of $M=N^*$ is a pure $O$-sequence.
Explicitly, there is a set $\Gamma$ of monomials in three variables, closed under divisibility, whose maximal elements all have degree $|N|-3$, and which has $h_i(M)$ elements of degree $i$.

Proof outline (details in `SIMPLE-CASE-PROOF.md`). Take a longest line $L_0$ with $K$ points and put $k=n-K$. A family of decreasing "chains" of labels in $[1,k]$ is placed on a board with $K$ rows of length $k$ and one row of each length $1,\dots,k-1$.
Each chain gives a "brick" on each floor $s=1..k$. Floor $s$ is a composition of $n-s$, and consecutive floors have nested 2-D staircases. Stacking the staircases gives a pure order ideal, and its Hilbert function is $h(M)$ exactly when the level sums of the labels are $R_i=\sum_{L\ne L_0}(|L|-1-i)^+$.
The labels are produced by the greedy algorithm D′. A charging argument shows that the board never runs out of rows. It uses de Bruijn–Erdős and two incidence counts. A monotonicity lemma shows that the exit labels decrease.

**Steps most likely to be wrong** (each was checked by hand and by computer, but these are the delicate points):
1. Lemma 4.2(v): the per-reservation accounting, i.e. that the charges to reservation $\ell$ plus its pairs in $X$ total at most $J-\ell$.
2. Lemma 4.3: the counting of the "counted" rounds, in particular that the first round pays $k$ and is not counted.
3. Theorem 2.1: that every new cut equals an old cut or an old cut minus one, which is what nests the staircases.

## 2. Literature check (2026-12-22)

* De Loera–Kemper–Klee ([arXiv:1106.2576](https://arxiv.org/abs/1106.2576)): rank ≤ 3 and corank 2; all matroids on ≤ 9 elements by computer. They note that their method does not extend to corank 3 (the Fano plane is an obstruction). Hà–Stokes–Zanello ([arXiv:1006.0325](https://arxiv.org/abs/1006.0325)): rank 3.
* Constantinescu–Kahle–Varbaro ([arXiv:1212.3426](https://arxiv.org/abs/1212.3426)), Thm 2.18: if $\Delta$ has rank $d$ and at most $d+2$ parallel classes, then $h(\Delta^*)$ is a pure O-sequence. With $\Delta=N$, this covers every rank-3 $N$ with at most 5 parallel classes and arbitrary class sizes. Their Lemma 2.1 is the deletion/link gluing lemma used in all weighted attempts.
* Klee–Samper ([arXiv:1406.1951](https://arxiv.org/abs/1406.1951)): rank ≤ 4. Oh ([arXiv:2609.17446](https://arxiv.org/abs/2609.17446), 2026): corank 2, rank ≤ 4, uniform; corank 3 is not claimed. Also cographic (Merino; this gives $N=M(G)$ for a 4-vertex multigraph $G$), cotransversal (Oh), lattice path, positroids and internally perfect matroids.
* The repository <https://github.com/alandaitch/stanley-corank3> is AI-generated and not refereed. It claims simple $N$ (re-proved above) and many weighted families. Examples: at most 9 parallel classes with arbitrary sizes (computer-assisted); up to three classes of size 2; one heavy point in many geometries; and simplifications that arise from tropical line arrangements. It states explicitly that the general weighted case is open.
* No refereed or arXiv paper settling corank three, with or without simple dual, was found.

## 3. The non-simple case: what remains and the obstructions found

Let the points (parallel classes) of $N$ have sizes $a_p$, let lines have masses $w(L)=\sum_{p\in L}a_p$, let $d_p$ be the number of lines through $p$, and put $n=\sum a_p$. Then (checked by brute force, `code/t1.py`)
$$(1-y)^3\,h_{N^*}(y)=1-\sum_L y^{\,n-w(L)}+\sum_p(d_p-1)\,y^{\,n-a_p}+D\,y^{n},\qquad D=\#\text{lines}-1-\textstyle\sum_p(d_p-1).$$

**(a) No reduction to simple $N$ by $h$-vectors.** For a simple $N'$ on $n$ points, the coefficient of $y^{n-\mu}$ ($3\le\mu\le n-1$) in this numerator is $-\lambda_\mu\le0$. The $h$-vector determines both $n$ (its degree is $n-3$) and the numerator.
So if some class has $a_p\ge3$ and the coefficient $\delta_\mu-\lambda_\mu$ at some $\mu\ge3$ is positive, where $\delta_\mu=\sum_{a_p=\mu}(d_p-1)$, then $h(N^*)$ is not the $h$-vector of any simple rank-3 matroid. For example, take $U_{3,4}$ with sizes $(3,3,3,4)$: $\delta_3=6$ and $\lambda_3=0$.
Even with all sizes ≤ 2 the reduction fails: $U_{3,4}$ with sizes $(1,2,2,2)$ has $h=(1,3,6,7,3)$, which is not the $h$-vector of any 7-point linear space, nor of any numerically admissible line-size multiset (`code/t4.py`).
So a proof for non-simple $N$ must construct ideals that do not come from a simple linear space.

**(b) Thin floors fail; heavy points need thick floors.** In the floor framework of the proof, using only floors of thickness 1 forces the number of parts of size $c$ to equal $B_c=\#\{L\ne L_0:w(L)>c\}-\sum_{a_p>c}(d_p-1)$ for $c\ge2$. This can be negative.
For $U_{3,4}$ with all sizes $a\ge3$, $B_c=5-8$ for $a\le c<2a$. With floors of thickness $\tau$, the count condition becomes equation (N) of the repository's `PROPUESTA.md`, which was re-derived here.
Choosing thicknesses and nested compositions for (N) is the open combinatorial problem. It contains "one heavy point" (a single class of size $>1$), which the repository leaves open in general.

**(c) The natural inductions reduce to an unproved nesting statement.** Adding one element parallel to $p$ gives $H_{N+e}=yH_N+H_{N/p}$, and $H_{N/p}$ does not depend on $a_p$. So an ideal for $N$ whose $z=0$ section has Hilbert function $H_{N/p}$ inflates to every size of $p$ (CKV Lemma 2.1; the repository's Lemma P).
Iterating this over all points is the "nested real stack" problem: order the deletions so that consecutive contraction staircases are nested, with windows of width $a_p$. Existence is conjectured with large computer evidence (repository, Conjecture A), but no general proof exists, **even for simple $N$**. D′ succeeded precisely by giving up this geometric structure.
For the same reason, D′ itself cannot be inflated directly. Its first floor is a "virtual" composition, typically with far more parts than the contraction at any point, so the window condition fails (worked out in §3(c′) below).

**(c′) Why the first floor of D′ cannot be inflated directly.** Inflating a point $p$ along $z$ on top of D′ requires every cut of D′'s floor 1, a composition of $n-1$ made of bricks and loose units, to lie within one unit below a cut of the contraction staircase at $p$. That staircase has only $d_p-1$ cuts, while D′'s floor 1 is a virtual composition (bricks plus loose units) that typically has many more parts than $d_p$; no rule in D′ ties it to a point.
Placing loose units last and reading the $x=0$ section instead gives, when every floor ends in a loose unit, the staircase of the composition $(1,\dots,1,K-1)$. That is the contraction at a point of $L_0$ all of whose other lines have two points, so only such points can be inflated this way.

**(d) Algebraic shortcut closed.** The repository reports (AI-reviewed) that for $U_{3,4}$ with sizes $(1,2,2,2)$ no linear change of coordinates and no term order gives a pure initial ideal of the artinian reduction (characteristic ≠ 2). So Gröbner degeneration of the power ideal or of the zonotopal inverse system does not produce the order ideal directly. This was not re-checked here.

**Suggested next target.** Prove "one heavy point" in general: for a simple linear space $N$ and a point $p$, find a certificate for $N$ whose section along one axis (or along one tropical line) has Hilbert function $H_{N/p}$.
By (c), this gives every size at $p$. It is the first case not covered, and the repository's closed criteria cover only spaces up to 10 points and some families.

## 4. Files

* `SIMPLE-CASE-PROOF.md` — the referee-able proof for simple $N$ and for a common class size.
* `code/` — verification scripts with commands and expected outputs (`code/README.md`):
  `dprime.py` (D′ and the ideal), `brute_h.py`, `spaces.py`, and `t1`–`t5`.
