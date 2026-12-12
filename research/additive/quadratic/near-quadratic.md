# A proposed near-quadratic lower bound for integer sumset races

Let $\nu(H)$ be the least $N$ such that as $A,B\subseteq[0,N]\cap\mathbb Z$
vary, the signs of $|hA|-|hB|$ for $1\le h\le H$ attain all $2^H$
strict sign patterns.

**Theorem (research draft).** For all sufficiently large $H$,
$$
\nu(H)\gg H^2/\log H.
$$

Together with the [existing quadratic upper bound](../../../partials/audit-b8-sumset-race-diameter-bounds/supporting/QUADRATIC-DIAMETER-SUMSET-RACES.md),
this determines the growth exponent as 2. A logarithmic gap remains in
the order of growth asked for in §4 of Fox, Kravitz and Zhang,
[*Finer Control on Relative Sizes of Iterated Sumsets*](https://arxiv.org/abs/2506.05691).
The theorem strengthens the [earlier draft](../race-diameter.md)
by compressing all frequently repeated generators together. The main
new observation is that many short subwords of canonical shortest
representations must have distinct values, while a single modular
obstruction constrains their union.

## An elementary cyclic growth bound

Suppose $U$ generates a finite cyclic group $G$ and contains zero. Then
$$
kU\ne G\quad\Longrightarrow\quad |kU|\ge k|U|/2 .
$$
This consequence of Kneser's theorem also has a short proof by the
minimal-set method. We may assume $U\ne G$. Among nonempty $X\subset G$
with $X+U\ne G$, minimize $|X+U|-|X|=\lambda$, and among minimizers
take one of smallest cardinality, denoted by $J$. Translate it to contain
zero. Put $Y=-(G\setminus(J+U))$. Since $Y+U$ misses $-J$, we have
$|Y+U|-|Y|\le |G|-|J|-|Y|=\lambda$. Thus $Y$ is also a minimizer,
and $2|J|+\lambda\le |G|$.

For $g\in J$, let $I=J\cap(J+g)$ and $W=J\cup(J+g)$. We have
$g\in I$ and $I+U\ne G$, so $|I+U|\ge |I|+\lambda$. Also
$$
|W+U|+|I+U|\le 2|J+U|.
$$
Thus $|W+U|\le |W|+\lambda<|G|$. Applying the minimum to $W$
forces equality for $I$, and minimal cardinality gives $I=J$. Hence
$J$ is a subgroup. Since $U$ generates $G$, $J+U$ contains at least
two cosets, giving $\lambda=|J+U|-|J|\ge |U|/2$. Apply this growth
bound successively starting at $\{0\}$ to get the assertion.

## A uniform encoding of late size sequences

We prove the stronger counting statement that for $1\le N\le H^2$ the
number of distinct size sequences $(|hA|)_{\lceil H/2\rceil\le h\le H}$
from subsets of $[0,N]\cap\mathbb Z$ is at most
$$
2^{O((1+N/H)\log H)}.
$$
Assume $H$ sufficiently large. Set $L=\lceil1024N/H\rceil$.
If $|A|\le L$ just record the set, using $O((1+N/H)\log H)$ bits.
Otherwise normalize by translation and division by the gcd of differences,
preserving all sizes. Write $0=\min A$ and $D=\max A\le N$.

Put $R=\lceil 2N/L\rceil\le H/512+1$. The image of $A$ modulo $D$
generates, contains zero and has size $|A|-1\ge L$. By the cyclic
growth bound $RA$
covers every residue modulo $D$. Adding copies of $D$ and padding with
zeros gives
$$
[RD,(h-R)D]\cap\mathbb Z\subseteq hA .
$$
It suffices to encode the counts on the lower strip $[0,RD)$ for
$A$ and $D-A$ separately. We work with $A$.

## Canonical words and a single repeated generator

A word means a multiset of nonzero elements of $A$ and its value is
their sum. For each representable integer choose the shortest word,
breaking ties by the lexicographically largest multiplicity vector in a
fixed order. Every subword of this canonical word is canonical for its
own value. Otherwise substituting a better word improves the original.

In particular, for a canonical word with multiplicities $n_i$ and value
$x$,
$$
\prod_i(n_i+1)\le x+1,
$$
because distinct subwords have distinct values in $[0,x]$. For $x<RD$
and length at most $H$, the right side is at most $HD+1=O(H^3)$.
There are $O(\log H)$ letters with positive multiplicity, and at most
three with multiplicity at least $H^{4/5}$. Thus for
$T=\lfloor H/16\rfloor$ each canonical word of length $n\in[H/4,H]$
in the strip has at least $T$ copies of some letter.

Call these words long. If there are none the count on this strip is
constant on the suffix, so record only that count. Otherwise let $m$ be
the largest letter that occurs at least $T$ times in any long word.
The word of $T$ copies of $m$ is canonical. In particular
$$
Tm<RD,\qquad w=|A\bmod m|\le 100D/T .
$$
To see the latter, suppose $w>100D/T$. By the cyclic bound above
$k=\lceil 2m/w\rceil\le 3m/w$ terms of $A$ cover every residue modulo
$m$. We have $kD<3Tm/100$ and $D<Tm/100$. Put
$b=\lfloor(Tm-kD)/D\rfloor$ and take $z\in kA$ congruent to
$Tm-bD$ modulo $m$. Then $0\le Tm-bD-z<(k+1)D$.
Consequently $Tm$ is represented by $b$ copies of $D$, the $k$ terms
of $z$ and fewer than $4T/100$ copies of $m$. This contradicts
minimality, since $b<R<T/8$ and $k<3T/100$.

## Simultaneous compression of all long words

Let $P$ consist of every letter occurring in at least one long word.
We claim
$$
|P|\ll D/T .
$$
At most $3w$ of these letters lie in $[0,2m]$. Group the others into
dyadic blocks $Y\le b<2Y$, $Y=2m,4m,8m,\ldots$ up to $D$, always
requiring $b>2m$. For each such $b\in P$ take a witnessing long word
and choose a letter $t_b\le m$ occurring at least $T$ times in it.
Set
$$
K=\min\{T,\lfloor Y/(2m)\rfloor\},
\qquad Z=\{b+k t_b: b\text{ in this block of }P,\ 1\le k\le K\}.
$$
All displayed values are distinct. Their words are canonical subwords,
and the only letter greater than $2m$ identifies $b$, after which the
length identifies $k$. Furthermore every $z=b+kt_b$ lies in $[Y,3Y]$
and satisfies $z>(k+1)m$ since $k\le Y/(2m)$ and $b>2m$.

If $Y\ge Tm/12$, then $K\gg T$ and $|Z|\le3Y$ already bounds the
number of letters in this block by $O(Y/T)$. Otherwise put
$u=\lfloor Tm/(6Y)\rfloor\ge2$. No sum of between one and $u$ members
of $Z$ is divisible by $m$. Indeed such a sum would be $jm$ for
$1\le j\le T$, and concatenating the corresponding words would
represent $jm$ in strictly fewer than $j$ letters. This contradicts
canonicity of the subword of $j$ copies of $m$.

Let $U=\{0\}\cup(Z\bmod m)$ in the subgroup of $\mathbb Z/m\mathbb Z$
it generates. For a nonempty block, $(u-1)U$ cannot be this subgroup.
Otherwise the inverse of any residue from $Z$ would be represented and
give a forbidden positive sum in at most $u$ terms. Thus
$$
|U|\le 2m/(u-1)\ll Y/T.
$$
Each residue contributes $O(Y/m)$ integers in $[Y,3Y]$, whereas
$K\gg Y/m$. Dividing $|Z|$ by $K$ again gives $O(Y/T)$ letters.
Summing the geometric series of block sizes proves the claim.

## Short words and the count

In each occupied residue modulo $m$ partition the positions in $[0,D]$
into consecutive blocks of $\lfloor T/2\rfloor$ positions of that
residue, with a possible shorter last block. Retain the smallest and
largest elements of $A$ in each nonempty block. Let $A'$ consist of
these endpoints, $P$, and zero. The number of occupied blocks is
$O(w(1+D/(mT)))=O(D/T)$ since $w\le m$, so $|A'|\ll D/T$.

On the suffix, $hA'\cap[0,RD)=hA\cap[0,RD)$. Indeed any long canonical
word uses only $P$. For a canonical word of length $n<H/4$, round each
letter to the retained lower endpoint of its block. Then switch the
rounded letters one at a time to the upper endpoint. The rounding error
passes from nonpositive to nonnegative in steps divisible by $m$ and
at most $Tm/2$. Use the last nonpositive error and add at most $T/2$
copies of $m\in P$ to compensate. The new length is at most $h$,
so padding with zeros finishes the representation. The opposite
inclusion follows from $A'\subseteq A$.

Recording the two retained subsets, or a constant count as appropriate,
and $D$ takes $O((N/H+1)\log H)$ bits. These data determine every suffix
size, proving the uniform counting statement.

Finally take $N=\lfloor cH^2/\log H\rfloor$. For sufficiently small
absolute $c>0$ the encoding uses fewer than $H/8$ bits for large $H$.
There are therefore fewer than $2^{H/2}$ pairs of suffix size sequences,
while the required number of strict suffix sign patterns is at least
$2^{H/2}$. This proves the claimed lower bound.

## Sharp count below the quadratic scale

Write $S(N,H)$ for the number of distinct suffix size sequences above.
For each fixed $0<\varepsilon<1$, uniformly for
$H\le N\le H^{2-\varepsilon}$ and sufficiently large $H$,
$$
\log S(N,H)=\Theta_\varepsilon\big((N/H)\log H\big).
$$
The upper bound was just proved. For the lower bound first take
$N\ge 96(H+1)$ and put $p=\lfloor N/(48(H+1))\rfloor$. For each
$p$-element subset of the suffix prescribe $m_h=1$ there and $m_h=0$
at all other times $1\le h\le H$. The [existing signed-difference construction](../../../partials/audit-b8-sumset-race-diameter-bounds/supporting/QUADRATIC-DIAMETER-SUMSET-RACES.md)
realizes $|hA|-|hB|=m_h$ with both sets in an interval of diameter
at most $24(H+1)(p+1)\le N$. Thus with $n=\lfloor H/2\rfloor+1$,
$$
S(N,H)^2\ge\binom np\ge(n/p)^p .
$$
Here $p\ge N/(96(H+1))$ and $n/p\ge 24H^\varepsilon$, as required.
For $H\le N<96(H+1)$ the intervals $[0,d]\cap\mathbb Z$ for
$0\le d\le N$ already give $N+1$ distinct sequences.
