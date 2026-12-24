# Even socle: a unit rise at the center

Research companion, pending external review. This complements the [weighted generator argument](SMALL-RISE.md); the rise here is at a different index from its even case.

**Theorem.** Let $A=S/I$, $S=K[x,y,z]$, be standard graded Artinian Gorenstein of embedding dimension three over a field of characteristic zero, of socle degree $2d$. If $h_d-h_{d-1}=1$, where $h_i=\dim A_i$, then $A$ has the weak Lefschetz property. No bound on $h_{d-1}-h_{d-2}$ is imposed.

The case $h_d=h_{d-1}$ is known by the three-peak criterion (see [Javadekar, Theorem A and first proof](https://arxiv.org/pdf/2608.27232#page=2) and the references there). The conditions [Migliore–Zanello, Theorem 3.6](https://arxiv.org/pdf/0803.3413#page=7) ($h_s\le3s-1$ at some $3\le s\le d-1$) and [small Sperner number](https://arxiv.org/abs/2406.17943) are different. For instance the sequence given by $h_i=\binom{i+2}2$ through $d-1$, $h_d=\binom{d+1}2+1$, then reflection, is a codimension-three Gorenstein Hilbert function by Stanley's SI-sequence theorem: the first-half differences are $1,2,\ldots,d,1$, realized by a quotient in two variables. For $d\ge6$ this has neither of those bounds nor the earlier-rise bound in the even case of SMALL-RISE.

## The shifted bundles

Work over the algebraic closure and descend by minors. Now take the low generator degrees to be $d+1-p_i$, $1\le i\le m$, with $p_i\ge0$, and the high degrees to be $d+2+q_j$, $1\le j\le b$, with $q_j\ge0$. Set $P=\bigoplus_i\mathcal O(p_i)$ and $Q=\bigoplus_j\mathcal O(q_j)$. The pure endpoint shift of the self-dual resolution is $2d+3$. After sheafification and twisting by $d+1$ we have
$$
 0\to\mathcal O(-d-2)\xrightarrow{(f',g')^{\mathsf T}}
 P^*(-1)\oplus Q
 \xrightarrow{\left(\begin{smallmatrix}H&L\\L'&0\end{smallmatrix}\right)}
 P\oplus Q^*(-1)
 \xrightarrow{(f,g)}\mathcal O(d+1)\to0 .
$$
In particular $L'$ viewed after twisting by one maps $P^*\to Q^*$. This is why the same weighted minor argument works. The cumulative coefficient through $d+1$ of $(1-t)^3\sum h_it^i$ gives
$$
 1-m+b=h_{d+1}-2h_d+h_{d-1}=-2;
$$
the first syzygies of degree at most $d+1$ are precisely those dual to high generators. Thus $m-1-b=2$. Comparing first Chern classes in the displayed complex gives
$$
 2(\sum p_i-\sum q_j)=2d+3-m+b=2d .
$$

As in §§1–2 of [SMALL-RISE](SMALL-RISE.md), the base scheme $Z$ of $I_{d+1}$ is finite by [Migliore–Zanello, Lemma 2.12](https://arxiv.org/pdf/0803.3413#page=5). The map $L$ is injective on fibers away from it, and the cokernel of the untwisted block $L':P^*(-1)\to Q^*(-1)$ is $\mathcal O_Z(d+1)$. Thus the maximal minors of the twisted map cut out $Z$. If $b=0$ then $Z$ is empty. Otherwise the column selection of §2 applies verbatim: evaluating the relation $L'f'^{\mathsf T}=0$ at a general point, no column is indispensable, and the nested codimension estimate uses only differences of ordered column weights. The sum $D$ of the chosen $b+1$ weights minus $\sum q_j$ is now at most $d$, since the omitted $p_i$ are nonnegative. The weighted Hilbert–Burch calculation gives
$$
 H^1(\mathcal I_Z(d-1))=0
$$
since $d-1+q_j-D\ge-1$.

## Splitting and the map

As before let $M=\ker(P\to\mathcal I_Z(d+1))$, $U=\operatorname{im}L\simeq Q$ and $B=(M/U)^{**}$. Thus $B$ has rank two and $\det B=\mathcal O(-1)$ by the two numerical identities. Since $p_i\ge0$, $H^2(P(-2))=0$, and duality gives
$$
 H^0(M^*(-1))^*\simeq H^2(M(-2))\simeq H^1(\mathcal I_Z(d-1))=0.
$$
Hence $H^0(B)=0$, because $B\simeq B^*(-1)$ injects into $M^*(-1)$. On a general line $D_0=(\ell=0)$ the splitting of $B$ is therefore $\mathcal O\oplus\mathcal O(-1)$: a splitting $(a,-1-a)$ with $a\ge1$ would yield the zero pencil differential $\mathcal O(-1)\to\mathcal O(-1-2a)$, and a descended positive subline by the argument of §3 of SMALL-RISE, a contradiction.

Consequently $H^0(D_0,B|_{D_0}(-1))=0$. Taking the general line disjoint from $Z$, the sequence $0\to Q|_{D_0}\to M|_{D_0}\to B|_{D_0}\to0$ shows that sections of $M|_{D_0}(-1)$ come from $Q|_{D_0}(-1)$. Every such section lifts from the plane since $\mathcal O(q_j-1)\to\mathcal O_{D_0}(q_j-1)$ is surjective on global sections (if $q_j=0$ both spaces are zero).

Explicitly, if $\ell a\in I_d$ with $a\in S_{d-1}$, write $\ell a=\sum f_i u_i$ where $u_i\in S_{p_i-1}$, taken zero when $p_i=0$. The $u_i$ restrict to a section of $M|_{D_0}(-1)$; subtracting a relation lifted through $Q(-1)$ makes them all divisible by $\ell$. Thus $a\in I_{d-1}$. This proves the required middle injection $A_{d-1}\to A_d$. By perfect pairing the next map is surjective, and generation and duality give maximal rank in every degree.
