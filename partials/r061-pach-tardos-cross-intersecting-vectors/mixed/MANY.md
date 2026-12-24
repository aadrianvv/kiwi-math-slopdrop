# Many binary coordinates force every larger alphabet to be free

Let $r\ge1$ and let $m$ of the $n$ alphabets be binary, with the others
of arbitrary sizes at least three. **If $m\ge 2r$, then every maximizing
pair of cross-$r$-intersecting word families is unrestricted on all
nonbinary coordinates.** In particular the product equals the binary
optimum times the square of the product of the other alphabet sizes,
settling [Pach and Tardos, Conjecture 3](https://arxiv.org/abs/1405.2805)
in this range by [Matsumoto and Tokushige](https://doi.org/10.1007/BF01788667).

First consider a monotone maximizing pair, as in [the boundary
argument](PROOF.md). If a binary coordinate is unrestricted, every
nonbinary coordinate is unrestricted too. Indeed a simultaneous shift
from the binary to the nonbinary coordinate would strictly improve the
product if any set moved. Any set missing the nonbinary coordinate can
therefore have it adjoined: first remove the binary coordinate if
present, then adjoin it freely, shift to the nonbinary coordinate,
and restore the binary coordinate if necessary.

If some nonbinary coordinate is restricted, delete the unrestricted
nonbinary coordinates, retaining all $m$ binary and $k\ge1$ nonbinary
coordinates. Put $d=m+k-r$ and let $w\ge2$ be the largest remaining
alphabet size minus one. Shift toward this first coordinate. As in
[the boundary argument](PROOF.md), no new unrestricted coordinate can
appear: only a shift between equal nonbinary weights could change a
family and the frequency argument there uses Lemma 9 solely at these
two coordinates. The frequency bound still holds in the presence of
other binary coordinates.

The boundary argument gives $D=A_0\setminus A_1$ supported on a
single layer $a$, and $E=B_0\setminus B_1$ on a layer $b$, where
$a+b=d$. Also $W(D)\ge(w^2-1)W(A_1)$ and similarly on the other
side. Indeed the only extra tie case when some weights equal one is the
one excluded in [the single exception proof](ONE.md): both $A_0,B_0$
would have weight two, $A_1=B_1=\varnothing$, $d=1$, and freeing the
first coordinate alone would improve the product.

Every single deletion from $D$ gives a member of $A_1$. Counting these
deletions with the weight of the original set, we obtain for $a\ge1$
$$
 aW(D)\le [m+(k-1)w-(a-1)]W(A_1).
$$
Indeed an image of size $a-1$ leaves available weight at most the
bracketed quantity. Consequently $w^2 a\le m+1+(k-1)w$, also true for
$a=0$, and the analogous inequality holds for $b$. Thus
$$
 m+k-r\le\frac{2(m+1)}{w^2}+\frac{2(k-1)}w
 \le \frac m2+k-\frac12 ,
$$
a contradiction.

For an arbitrary maximizing pair, apply the simultaneous symbol shifts
of Pach and Tardos, Lemma 10, to obtain a monotone pair. A shift within
a binary coordinate cannot affect the total sizes of the sections at
a fixed nonbinary coordinate. The same holds for a shift in a different
nonbinary coordinate. For a shift in the coordinate itself from a symbol
$j$ to 1, every fiber over the other coordinates preserves its cardinality,
so a fully unrestricted coordinate afterwards was unrestricted before.
For a shift in a different coordinate, if the nonbinary coordinate had
been relevant before the shift, Lemma 9 would have forced some symbol
to occur with frequency at least $1-1/p>1/p$, incompatible with
unrestrictedness afterwards. Thus unrestrictedness on each nonbinary
coordinate passes back through all the shifts. $\square$
