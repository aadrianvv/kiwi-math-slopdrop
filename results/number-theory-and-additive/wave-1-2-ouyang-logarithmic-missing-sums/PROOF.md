> **ID:** `Wave 1.2` · **Category:** Result on Externally Posed Problem
> **Field:** Number theory and additive combinatorics · **Source Year:** 2025
> **Target / Source:** [Ouyang, Mathematika 71 e70045, Remark 4.2 / §5](https://doi.org/10.1112/mtk.70045)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Supporting Proofs:** [`supporting/02c-Ouyang-cube-root-upper-bound.md`](supporting/02c-Ouyang-cube-root-upper-bound.md), [`supporting/02d-Ouyang-cube-root-all-finite-groups.md`](supporting/02d-Ouyang-cube-root-all-finite-groups.md), [`supporting/02-Ouyang-independent-audit.md`](supporting/02-Ouyang-independent-audit.md)
> **Scope & Prior-Work Credit:** Ouyang §5 asks for improvements; retained scope is the explicit Omega(log p) construction and O(p^(1/3)) upper bound (Sidon/Pollard antecedents credited; exact extremum remains open).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-1-2.md)

---

# A growing number of missing sums under a matching deletion

**Statement.** For a prime $`p`$, sets $`A,B\subseteq\mathbf F_p`$ and a relation $`R\subseteq A\times B`$, the restricted sumset is $`A+_RB=\{a+b:(a,b)\in A\times B\setminus R\}`$ (Lev; Ouyang, Definition 1.1); $`R`$ is a *matching* if every element of $`A`$ and of $`B`$ lies in at most one pair of $`R`$. Let $`F=\mathbf F_p\setminus(A+_RB)`$ be the set of missing sums. Ouyang (*On restricted sumsets with bounded degree relations*, Mathematika 71 (2025) e70045, arXiv:2503.09121, §5) recalls Lev's bound $`|F|<\sqrt p+\tfrac12`$ when $`|A|+|B|>p`$ and $`R`$ is a matching, and writes: "Any construction achieving $`|F|=\omega(1)`$, or any improvement proving $`|F|=o(\sqrt p)`$, would be of interest." This entry proves both:
1. (below) for all large $`p`$ there are $`A=B\subseteq\mathbf F_p`$ with $`|A|>p/2`$ and a symmetric matching $`R`$ with $`|F|\ge2\lfloor\log_9(\sqrt p/10)\rfloor+1=\log_9p-O(1)`$;
2. ([`supporting/02c`](supporting/02c-Ouyang-cube-root-upper-bound.md)) if $`|A|+|B|=p+\delta>p`$, $`R`$ is a matching and $`k=|F|\ge8`$, then $`p\ge k(k(k-1)+2)/4+(k-1)\delta`$, so $`|F|\le(4p)^{1/3}+O(1)`$; [`supporting/02d`](supporting/02d-Ouyang-cube-root-all-finite-groups.md) extends $`|F|\le(360N)^{1/3}`$ to every finite group of order $`N`$.

**Result.** For every sufficiently large prime $`p`$, there is $`A\subseteq\mathbf F_p`$ with $`|A|>p/2`$ and a symmetric matching deletion of pairs from $`A\times A`$ for which at least $`\log_9 p-O(1)`$ sums are missing. This provides the unbounded construction requested in Section 5 of [Minghui Ouyang, *On restricted sumsets with bounded degree relations*](https://arxiv.org/html/2503.09121v3). In addition, for arbitrarily large palettes of fixed size we give the dense periodic private-translate construction suggested in Remark 4.2. The color palette grows by two with each application of the same gadget.

## The 9-adic matching gadget

Let $`m\ge1`$ and let $`P,Q,S\subseteq\mathbf Z_m`$. Assume $`|P|=|Q|=(m+1)/2`$ and that the relation

```math
E(P,Q;S)=\{(x,y)\in P\times Q:x-y\in S\}
```

is a perfect matching. In modulus $`9m`$ put

```math
\begin{aligned}
P' &= (\{0,3,4,6\}+9\mathbf Z_m)\cup(7+9P),\\
Q' &= (\{1,2,5,8\}+9\mathbf Z_m)\cup(7+9Q),\\
S' &= \{1,3\}\cup 9S.
\end{aligned}
```

Here $`9\mathbf Z_m`$ denotes the subgroup of order $`m`$ in $`\mathbf Z_{9m}`$. Among the four bulk residue classes of $`Q'`$ modulo 9, the possible endpoint in $`P'`$ for the two colors 1 and 3 is unique. The owner and color table is

```math
\begin{array}{c|rrrr}
y\pmod9&1&2&5&8\\ \hline
x\pmod9&4&3&6&0\\
x-y\pmod{9m}\text{ (chosen color)}&3&1&1&1
\end{array}
```

To verify this, add 1 and 3 to each column and reduce modulo 9. None of those edges from the bulk has endpoint 7. From residue 7 the two low colors lead to residues 8 and 1, neither present in $`P'`$. For each of the four bulk columns the actual map is $`y\mapsto y+s`$ in $`\mathbf Z_{9m}`$ for the indicated $`s`$, so it is a bijection on its paired fibers, even for the column that carries. Colors divisible by 9 preserve the residue modulo 9. Hence they do not touch the bulk, because the bulk residue lists are disjoint, and the only remaining graph is at residue 7 where they reproduce $`E(P,Q;S)`$. This proves that $`E(P',Q';S')`$ is a perfect matching. The two sets both have size $`4m+(m+1)/2=(9m+1)/2`$.

Now start at $`m=1`$ with $`P=Q=S=\{0\}`$ and iterate $`k`$ times. The modulus is $`m=9^k`$ and the colors may be taken to be the distinct integers

```math
S_k=\{0\}\cup\{9^i,3\cdot9^i:0\le i<k\}.
```

Thus $`|S_k|=2k+1`$ and, for $`k\ge1`$, its maximum is $`M=m/3`$. The article's integer periodic private-translate criterion now follows for every fixed $`k`$: the set $`\{x\in\mathbf Z:x\bmod m\in P\}`$ has density $`(m+1)/(2m)>1/2`$. For every such $`x`$, take the unique matched residue $`y`$ and its unique color $`s\in S_k`$ such that $`x-y=s`$ modulo $`m`$. Put $`\widetilde y=x-s`$ in the integers. The translate $`\widetilde y+S_k`$ meets the periodic set at just $`x`$, by the degree-one condition on $`y`$.

## Lift to a prime modulus

Let $`L=\lfloor(p-M-1)/2\rfloor`$ and take $`A\subseteq\mathbf F_p`$ with representatives

```math
\{x:M+1\le x\le L,\ x\bmod m\in P\}
\ \cup\
\{-y:M+1\le y\le L,\ y\bmod m\in Q\}.
```

Take $`p`$ large enough that the interval is nonempty. The representatives are distinct, and $`[-2L,2L]`$ contains no integer in $`s+p\mathbf Z`$ except $`s`$ itself for $`s\in S_k`$: indeed $`2L\le p-M-1`$, so $`-p+s<-2L`$ and $`p+s>2L`$. Same-sign pairs cannot hit $`S_k`$ since their sums have magnitude $`>M`$. The pairs of opposite sign whose sum belongs to $`S_k`$ are exactly $`x-y=s`$ for the indicated cross colors. The matching in modulus $`m`$ says that for each fixed $`x`$, at most one residue of $`y`$ and at most one $`s\in S_k`$ are possible (the colors are distinct mod $`m`$). The latter then determines $`y`$ exactly. The same holds with the roles reversed. Deleting these pairs in both orientations gives a symmetric matching and removes all $`2k+1`$ colors from the restricted sumset.

Each selected residue occurs at least $`(L-M)/m-1`$ times in $`[M+1,L]`$. Since $`L-M\ge p/2-m-1`$ for $`m=9^k`$ and $`k\ge1`$,

```math
|A|\ \ge\ (m+1)\left(\frac{L-M}{m}-1\right)
\ \ge\ \frac p2+\frac{p}{2m}-(2m+4).
```

Choose $`k=\lfloor\log_9(\sqrt{p}/10)\rfloor`$ for sufficiently large $`p`$. Then $`m\le\sqrt{p}/10`$ and the lower bound is strictly greater than $`p/2`$. Also $`2k+1\ge\log_9 p-O(1)`$, as claimed.

## Scope

This proves unbounded (in fact logarithmically many) missing sums while $`|A|+|A|>p`$, the growing-example alternative asked in Ouyang Section 5. The density excess above one half tends to zero when $`k`$ grows; the proof does not give arbitrarily many missing sums at a fixed positive density excess. It neither claims to saturate the known Sidon upper bound nor asserts absolute priority.

## Prior work and what is new

*Added by the verification campaign (2026-12).*

- The problem and the Sidon bound: Lev, *Restricted set addition in groups II. A generalization of the Erdős–Heilbronn conjecture*, Electron. J. Combin. 7 (2000) R4, Theorem 3 and its proof (the missing set is a Sidon set via the no-rectangle argument, giving $`|F|<\sqrt p+1/2`$); Ouyang 2025, §5 (the question), Lemma 4.1 and Remark 4.2 (periodic private-translate sets with palette $`\{0,1,4\}`$, and the wish for palettes of size at least 4), Theorem 1.14 (a fixed density excess bounds $`|F|`$).
- Ingredients of the upper bound: Lev's rectangle argument (above) and Pollard's inequality $`\sum_x\min(t,r(x))\ge t\min(p,|A|+|B|-t)`$ (Pollard, J. London Math. Soc. (2) 8 (1974) 460–462); 02d uses only the rectangle argument, a Cayley-graph diameter bound and induction on subgroups.
- **What is new here:** the first construction with an unbounded number of missing sums ($`\log_9p-O(1)`$, via the 9-adic matching gadget), and the first power saving over Lev's $`\sqrt p`$ bound ($`(4p)^{1/3}+O(1)`$). A search in December 2026 found no other work on Ouyang's §5 question. The true order of $`\max|F|`$ between $`\log p`$ and $`p^{1/3}`$ remains open.
