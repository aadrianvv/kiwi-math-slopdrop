# Nested semi-perfect necklaces that fail perfection only at the top

[Hofer and Larcher, Remark 1, p. 3](https://epub.jku.at/obvulioa/content/titleinfo/10338080/full.pdf)
ask whether there are nontrivial nested semi-perfect necklaces that are not
nested perfect. We answer yes in every alphabet with both parameters equal
and arbitrarily large.

Use an alphabet of $b\ge2$ digits. A word of length $m b^h$ is
$(h,m)$-semi-perfect if, read cyclically, every word of length $h$ occurs
exactly $m$ times. It is perfect if these starts are distinct modulo $m$
for each word. Nestedness at order $m$ means that the condition holds
at every order $1\le h\le m$ in every aligned block of length $m b^h$,
starting at a multiple of that length in zero-based indexing. Each block
is read cyclically in its own right.

**Theorem.** For every $b\ge2$ and every power of two $m\ge16$, there is
a primitive $(m,m)$-nested semi-perfect necklace which fails to be
$(m,m)$-perfect, though all proper aligned blocks are perfect at their
respective orders. No rotation is a concatenation of de Bruijn words of
order $m$.

## The starting word

Work in $\mathbb Z/b\mathbb Z$. Use the Pascal matrix modulo two
(with its entries interpreted as the integers zero and one) in the form
$$
 C_{ij}=[i\mathbin{\&}j=0],\qquad 0\le i,j<m ,
$$
where $\&$ is bitwise AND. This is the classical binary Pascal array
$\binom{i+j}{j}\bmod 2$ used in necklace constructions. We verify the
properties needed here directly over the integers.

Every $h$ cyclically consecutive rows on the first $h$ columns have
determinant $\pm1$. Indeed the size-$2q$ matrix has block form
$\left(\begin{smallmatrix}C'&C'\\C'&0\end{smallmatrix}\right)$ with $C'$
the size-$q$ matrix. Induct from size one. For $h\le q$ just reduce
row indices modulo $q$. For $h>q$ all $q$ residues occur, with $h-q$
cyclically consecutive residues doubled. Subtract the paired rows to
get zero on the first $q$ columns and, up to signs, the corresponding
rows of $C'$ on its first $h-q$ columns. Expansion gives the result.

For $0\le n<b^m$, write $n=\sum_j n_j b^j$, put $z_j=n_j+1\pmod b$,
and form the word $X(n)=Cz$. Concatenate in increasing order of $n$.
In an aligned group of $b^h$ words the high digits are fixed and the
first $h$ vary freely. Thus any $h$ consecutive positions within a word
give all possible outputs once. For a read crossing a word boundary,
suppose $r<h$ digits come from the end of the current word. The last
$r$ rows vanish on columns $j\ge r$ because row $m-1-i$ is supported
on submasks of $i$. They therefore recover the first $r$ input digits,
and hence the first $r$ input digits of the cyclic successor. The first
$h-r$ rows of that successor then recover its remaining variable digits,
since the cyclic $h$-row minor just proved invertible is block triangular.
This recovers the original input, proving nested perfection.

## Rotating one child

Split into the $b$ children of order $m-1$. Their last words have the
form $(n_{m-1}+1,0,\ldots,0)$ since the final column of $C$ is supported
only on the first row. In particular every child ends with $m-1$ zeros,
and the last child ends with $m$ zeros.

Rotate the last child one digit to the right, moving its last digit to
its beginning. Every aligned subblock in that child has undergone
exactly its own one-digit cyclic rotation, since the last digit of
every original word is $n_0+1$ and hence every such subblock ended in
zero. Thus all proper aligned blocks retain perfection.

Both before and after the operation, the multiset of cyclic length-$m$
factors of the whole word is the union with multiplicities of the
corresponding multisets of its children. Indeed, group starts by their
**end** position instead. A factor ending near the beginning of a child
uses zeros to its left whether the preceding child or its own end
supplies them. Rotation preserves each child's cyclic multiset. The
whole word is therefore still semi-perfect.

The final aligned word now equals $(-1,0,\ldots,0)$, as the preceding
word ended in $-1$. This repeats the final aligned word of the preceding
child, violating perfection.

## Nontriviality

Put $q=m/2$ and $N=mb^m$. A proper power would have repetition count
dividing $m$, since each length-$m$ word occurs $m$ times. Thus $N/2$
would be a period. For even $b>2$ this compares the first child with
the unrotated child indexed $b/2$, whose first digit differs by $b/2$.
For $b=2$, the last digit of $X(n)$ in the first child is $z_0$,
whereas the corresponding digit in the rotated child was previously
at row $m-2$ and equals $z_0+z_1$. These disagree for $n=0$.
For odd $b$, compare the last digit of $X(n)$ with the digit $N/2$
places later, for $n=0,b^q$. The latter is row $q-1$ of word
$n+\lfloor b^m/2\rfloor+1$ in the unrotated middle child. This row
is the sum of input coordinates $z_0,z_q$, so its value changes by one
between the two tests while the original last digit stays fixed.
This excludes the period.

Finally we exhibit two short, disjoint intervals, each containing two
equal length-$m$ factors, within a single interval shorter than $b^m$.
A cyclic partition into words of length $b^m$ could cut at most one
of them, so the other would contradict the de Bruijn condition.

Use the original word before rotation. Restrict to indices $n$ with
$z_j=0$ for $j\ge q+2$, hence to the last $b^{q+2}$ words, in the final
child. The two halves of $X(n)$ are $(A+B,A)$, where $A,B$ are the
images under $C'$ of the low and high halves of $z$, respectively.
Choose $n_0=n_{q-1}=0$. The length-$m$ factor starting halfway through
$X(n)$ is then $(A,A+B+\mathbf1)$, since incrementing $n$ adds one
to every output digit. This equals $X(n')$ with
$$
 z'_0=z_0+z_q+1,\qquad z'_1=z_1+z_{q+1},\qquad
 z'_q=-z_q-1,\qquad z'_{q+1}=-z_{q+1},
$$
all other $z'_j=z_j$. Indeed this replaces $A,B$ by
$A+B+\mathbf1,-B-\mathbf1$. These are distinct starting positions
because of their offsets, and both factors stay strictly before the
end of the last child since $n_{q-1}=n'_{q-1}=0$.

Make one such choice with $z_{q+1}=0$, and one with $z_{q+1}=1$.
For the former both indices are in the last $b^{q+1}$ words. For the
latter both are earlier, since $1$ and $-1$ are nonzero and the digit
at $q-1$ leaves room for the successor. This gives the two disjoint
intervals. They persist after shifting one digit right, and their
combined span is at most $mb^{q+2}<b^m$. This proves the theorem.

See the [source comparison](supporting/necklaces/semi-prior.md) and [optional finite checks](supporting/necklaces/semi-check.py). The proof above works for all the stated parameters independently of the checks.
