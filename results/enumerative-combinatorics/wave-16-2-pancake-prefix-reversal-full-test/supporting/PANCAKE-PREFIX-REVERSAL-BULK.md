# Three prefix reversals: explicit classification for $`m+k\ge n`$

Let $`2\le k<m<n`$, $`a=n-m`$, $`b=n-k`$, and $`t=m+k-n=n-a-b`$.
**Theorem.** For $`t\ge0`$, the three reversals generate $`S_n`$ precisely
when all three conditions hold:
1. $`\gcd(a,b)=1`$;
2. some length is $`2`$ or $`3\bmod4`$;
3. $`n`$ is odd or $`t`$ is odd.

This leaves only $`m+k=n-1`$ for odd $`n`$: the lower region and even
border are excluded by [Lei–Zhao–Zhu–Wu, Thm. 3.1](https://arxiv.org/html/2610.30892v1).
The gcd necessity (their Lemma 3.2) is prior. The sign condition is
immediate. If $`n,t`$ are even, coprime $`a,b`$ must both be odd;
then $`k,m`$ are odd, and the two parity classes are invariant as
a partition under all three reversals. This rules out generation.

## Setup and published tools
Number positions $`0,\ldots,n-1`$. Set $`P=r_nr_m, Q=r_nr_k`$.
For $`P`$, $`P(x)=x+a`$ for $`x<n-a`$ and $`P(x)=n-1-x`$ otherwise;
$`Q`$ replaces $`a`$ by $`b`$. Each $`P`$-orbit containing a position
includes that entire residue class modulo $`a`$. Since $`k=n-b\ge a`$,
$`Q`$ on the least representative of each residue provides translation
by $`b\bmod a`$. Thus $`K=\langle P,Q\rangle`$ is transitive if
$`\gcd(a,b)=1`$.

Write $`s=a+b`$ and $`S=[0,s-1]`$, $`F=[s,n-1]`$.
The commutator in [Lei et al., Lemma 3.3](https://arxiv.org/html/2610.30892v1),
using right-to-left composition, is $`PQP^{-1}Q^{-1}`$:
it adds $`2a\bmod s`$ on $`S`$ and fixes $`F`$.
Hence its powers include $`U`$, the shift by one if $`a,b`$ have opposite
parity and the shift by two if both are odd. Use
[Jones's theorem](https://doi.org/10.1017/S000497271300049X): a primitive
group containing a single cycle with at least three fixed positions
contains $`A_n`$. The source also quotes that a primitive group with a cycle
fixing two points is either inclusive of $`A_n`$ or of projective type.
The proof below supplies cycles that fix at least three positions in the
two-fixed-point case, avoiding that exceptional classification.

### Opposite parity

For $`t\ge1`$, a proper block cannot meet both $`S`$ and $`F`$: it then
contains $`S`$ because $`U`$ fixes a point of the block and cycles $`S`$.
Each of $`P(S),Q(S)`$ intersects $`S`$ (use $`P(0)=a,Q(0)=b`$),
so the block would be invariant under the transitive group $`K`$.
Therefore $`S`$ and $`F`$ are unions of blocks. Set $`h=\min(a,t)`$.
The explicit action gives $`S\setminus P(S)=[0,h-1]`$: the translated
part of $`P(S)`$ starts at $`a`$, and if $`P`$ wraps on $`S`$, the
reflected part starts at $`t`$ and reaches $`a-1`$.
Thus the difference of this interval and its $`U`$-image is the singleton
$`\{0\}`$, itself a union of blocks. Transitivity now implies primitivity.

For $`t\ge3`$, apply Jones to $`U`$. For $`t=1`$, the diagonal proof in
PANCAKE-PREFIX-REVERSAL-DIAGONAL.md applies independently. For $`t=2`$,
$`n`$ is odd and $`(r_nU^{-1}r_n)U^{-1}`$ is a single 5-cycle, as the
two shifts by one on the prefix and suffix of size $`n-2`$ cancel
except across their two shifted endpoints. For $`n\ge9`$ Jones applies.
For $`n<9`$ the admissible pairs are $`(n,m,k)=(5,4,3),(7,6,3),(7,5,4)`$,
covered by Blanco et al.'s $`m=n-1,n-2`$ theorems.

For $`t=0`$, $`n=s`$ is odd, and $`U`$ is the standard full cyclic shift.
[Blanco et al., proof of Thm. 2](https://arxiv.org/html/2511.16959v3)
showed that $`U`$ and $`r_k`$ contain a 3-cycle on $`\{0,k-1,k+1\}`$;
the cyclic translates of this triple connect all positions, since
$`\gcd(n,k-1,k+1)=1`$ for $`n`$ odd. The hypergraph argument in the
diagonal proof now gives $`A_n`$. The generation here is an application
of the published word to the commuting pair product's full cycle.

### Both odd

The only remaining case is odd $`n`$ and odd $`t`$.
At $`t=1`$ the diagonal proof applies. At $`t\ge3`$, if $`a=1`$
use Blanco et al.'s published $`m=n-1`$ family. Otherwise $`a\ge3`$.
Let $`E,O`$ be the even and odd positions of $`S`$. The cycles of $`U`$
on them both have length $`s/2`$.

If a block $`B`$ contains $`E`$, its image $`B'=P(B)`$ contains
$`P(0)=a\in O`$ and $`P(s+1-a)=s+1\in F`$, so $`U`$-invariance
of $`B'`$ gives $`O\subset B'`$. Further $`P^2(0)=2a\in E`$ yields
$`P(B')=B`$. The facts $`Q(0)=b\in O`$ and $`Q(1)=b+1\in E`$
give $`Q(B)=B'`$ and $`Q(B')=B`$. The union is $`K`$-invariant, hence
all positions. Since $`n`$ is odd, it cannot be two disjoint equal-sized
blocks, so $`B`$ is the whole. For a block containing $`O`$, its $`P`$-image
contains $`P(1)=a+1\in E`$ and $`P(s-a)=s\in F`$, and reduces to the
preceding case. A block meeting $`F`$ and $`S`$ contains an entire one
of $`E,O`$ by $`U`$-invariance, so again must be the whole.
In any proper block system $`S`$ is therefore a union of blocks.

As above $`S\setminus P(S)=[0,h-1]`$ for $`h=\min(a,t)`$. Here $`h`$ is
odd and $`3\le h<s/2`$. Its difference with its $`U`$-image is
$`\{0,1\}`$, a union of blocks. The common block size thus divides
both $`2`$ and odd $`n`$, proving primitivity.

There is a shift by two $`V`$ on the interval $`[h,h+s-1]`$:
use $`PUP^{-1}`$ if $`a\le t`$, or $`r_nU^{-1}r_n`$ if $`t<a`$.
On each parity track $`V U^{-1}`$ is the difference of two cyclic
step-one shifts on intervals of length $`s/2`$, with starting positions
offset by $`(h-1)/2`$ on one track and $`(h+1)/2`$ on the other.
For two length-$`L`$ adjacent cyclic shifts on overlapping intervals
$`[0,L-1]`$, $`[d,d+L-1]`$ with $`1\le d<L`$, the second times the inverse
of the first is $`(0,L,L+1,\ldots,L+d-1,d,d-1,\ldots,1)`$ for every $`1\le d<L`$.
Its length is $`2d+1`$; this follows by evaluating the two shifts at
each of these boundary positions, the common interior cancelling.
Hence the product consists of disjoint cycles of lengths $`h,h+2`$.
They are coprime, so its $`h`$-th power is a single $`(h+2)`$-cycle.
It fixes $`n-h-2\ge s-2\ge 6`$ points. Apply Jones.

Every sufficient case contains $`A_n`$; the odd generator condition
therefore upgrades it to $`S_n`$. The proof imports the published
commutator and much of the bulk primitivity proof. Do not count
the bulk method as independent of Lei et al.; the exact formulation
and boundary completions extend the formal scope of their shift theorems.
