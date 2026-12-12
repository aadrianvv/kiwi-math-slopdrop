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

## Setup

Fix $N=\lfloor cH^2/\log H\rfloor$ with $c>0$ a sufficiently small
absolute constant. We count size sequences on $\lceil H/2\rceil\le h\le H$.
For $|2A|\le L=\lfloor H/10\rfloor$, the number of possible sets $A$ is
at most $2^{L/2+o(L)}$ by Liu, Mattos and Szabó,
[On the number of sets with small sumset](https://arxiv.org/abs/2407.04492),
Theorem 1.4 with $Y=[0,N]\cap\mathbb Z$ and $G=\mathbb Z$. The only finite
subgroup has order one and $L/(\log(N+1))^2\to\infty$.

For $|2A|>L$ normalize by translation and division by the gcd of differences,
preserving all sizes. Write $0=\min A$ and $D=\max A\le N$. Recall that if
$U$ generates a finite cyclic group and contains zero then
$$
kU\ne G\quad\Longrightarrow\quad |kU|\ge k|U|/2 .
$$
Indeed, the stabilizer $J$ of $kU$ is then proper, and Kneser's theorem
gives $|kU|\ge|J|+k(|U+J|-|J|)$ with $|U+J|\ge 2|J|$.

Put $R=2\lceil6N/L\rceil=o(H)$. The image of $2A$ modulo $D$ generates,
contains zero and has size $>L/3$ since $2A\subseteq[0,2D]$. Hence $RA$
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
minimality, since $b<R=o(T)$ and $k<3T/100$.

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
and $D$ takes $O((N/H+1)\log H)=O(cH)+o(H)$ bits, with absolute
constants. These data determine every suffix size. Take $c$ small
enough that there are at most $2^{H/8}$ such codes. Including the
small-sumset case and squaring gives fewer than $2^{H/2}$ pairs of
suffix size sequences, whereas the required number of strict suffix
patterns is at least $2^{H/2}$. This proves the claimed bound.
