# Finite positive lower packing measure with zero Hewitt–Stromberg measure

Research manuscript, 18 December 2026. Independently checked within the project; not externally refereed. This is a separate finite-measure construction from the same project’s nonsemifinite example.

**Theorem.** For every $0<s<1$ there is a compact $X\subset[0,1]$ with
\[
                    \nu^s(X)=0,\qquad
                    0<\underline{\mathcal P}^{\,s}(X)<\infty.
\tag{1}
\]
This answers the finite-positive clause of [Zindulka, *Packing measures and dimensions on cartesian products*, Question 6.2(iii), published p. 417](https://mat.fsv.cvut.cz/zindulka/papers/product.pdf#page=19), Publ. Mat. 57 (2013), 393–420, [DOI](https://doi.org/10.5565/PUBLMAT_57213_06). The measures are exactly Zindulka’s lower Hewitt–Stromberg and lower packing measures, Definitions 2.4–2.8, with weak packings satisfying $|x_i-x_j|>\max(r_i,r_j)$. This does not assert the analogous directed-box vanishing asked in Question 6.6(iii). Targeted exact-question searches did not locate a previous example.

## 1. The padding encoder

Choose $a\in(0,1/2)$ and $\sigma=s\log_2(1/a)\in(0,1)$. Set the nominal number of bits read at time $n$ to $K(n)=\lfloor\sigma n\rfloor$. We map a raw sequence of binary bits to an output sequence as follows: at each integer time $n\ge1$, output either the next raw bit or a padding zero. The decision is deterministic given the already read bits and $n$. We prescribe the schedule so that the number $D(n)$ read along any path is at most $K(n)$. Call a path *on time* at $n$ if $D(n)=K(n)$.

Use a sequence of consecutive finite phases. Phase types are the nonempty binary words $u$, with every such word used in infinitely many phases. At the start and end of every phase all paths are on time. In a phase of type $u$, let $L=|u|$, and write $U$ for the raw cylinder of sequences beginning with $u$. The following schedule obeys the at-most-one-bit read rule.

1. All paths read on the nominal schedule until a decision time $n_0$. Choose it so that the last $L$ bits up to nominal depth $K(n_0)$ have raw indices larger than $L$ and than the nominal depth at the beginning of this phase. This ensures these bit blocks are disjoint between phases and independent of the first $L$ raw bits. If needed, simply wait on the nominal schedule to achieve it.
2. Outside $U$, and inside $U$ for paths on which these fresh $L$ bits are all zero, continue on the nominal schedule throughout. Call the second set the successful paths in $U$. All remaining paths in $U$ pad zeros until the nominal depth has increased by $L$ (let $n_1$ be the first such time). At this witness time their depth is exactly $K(n_1)-L$.
3. Those delayed paths now read every step until catching up with $K(n)$. This occurs in finite time: whenever the nominal clock holds, their deficit falls by one, and it never increases. End this phase on catching up. There can never be overshoot because in the first step when they meet the gap was one.

We can decide each step from the bits already read because all delay choices are made only after the decision-time block has been read. Every raw sequence determines a unique output and different raw sequences have different outputs: until the first difference in raw bits is read, their schedules coincide, and each raw bit is eventually read since all paths are on time at the increasing phase endpoints. Indeed the minimum depth at those common endpoints tends to infinity. If a given output $n$-prefix occurs, its entire preimage is exactly the cylinder specified by the $D(n)$ raw bits already read there. This follows by replaying the deterministic decisions from the common output prefix: padding decisions are determined before emitting their digit, and genuine bits can be read back. No unread bits restrict the prefix.

Embed the output digit sequences by
\[
             y\longmapsto (1-a)\sum_{n\ge1} y_n a^{n-1}.
\]
The image $X$ is compact since each output coordinate depends on finitely many raw coordinates; the map is continuous and injective. An output cylinder of depth $n$ has diameter at most $a^n$, and distinct cylinders of that depth have distance at least $b a^n$, $b=(1-2a)/a>0$. Let $\mu$ be the pushforward of independent fair raw bits. Each nonempty output $n$-cylinder has $\mu$-mass exactly $2^{-D(n)}$, with $D(n)$ constant on the cylinder. In particular its mass is at least $a^{sn}$ always, and at most $2a^{sn}$ when on time.

## 2. Vanishing lower box measure and finite packing upper bound

Fix a raw cylinder $U$ at depth $L$, identified with its compact image. In a phase of its type, use the witness time $n_1$ from step 2. By that time both branches have read the defining initial bits of $U$ and the whole decision-time fresh block. The successful paths have $2^{-L}\mu(U)$ total mass and are partitioned into output $n_1$-cylinders of mass $2^{-K(n_1)}$. The others have mass $(1-2^{-L})\mu(U)$ and are partitioned into cylinders of mass $2^{-(K(n_1)-L)}$. Thus, writing $N_n(U)$ for the number of output $n$-cylinders in $U$ at a level when membership is determined,
\[
 a^{s n_1}N_{n_1}(U)
 \le [\,2^{-L}+(1-2^{-L})2^{-L}\,]\mu(U)
 \le 2^{1-L}\mu(U).
\tag{2}
\]
A strictly $a^{n_1}$-separated family takes at most one point per such cylinder. Infinitely many repeated phases yield $\nu^s_0(U)\le2^{1-L}\mu(U)$. Cover $X$ by its finite partition into raw cylinders of depth $L$ and let $L\to\infty$ to obtain $\nu^s(X)=0$.

For any sufficiently fine weak packing of $X$, assign a radius $r_i$ to the unique $n_i$ with $a^{n_i}\le r_i<a^{n_i-1}$, and take the corresponding depth-$n_i$ cylinder of its center. These cylinders form a pairwise incomparable family: if one contained another, its cylinder would contain both centers at distance at most its diameter, which is at most its own radius. Since each such cylinder has mass at least $a^{s n_i}$, the total packing weight is at most $a^{-s}$ times the sum of the masses of the disjoint cylinders, hence at most $a^{-s}$. This even bounds the usual upper packing premeasure; in particular $\underline{\mathcal P}^{\,s}(X)<\infty$.

## 3. Positive lower packing on every radius scale

Fix an arbitrary scale $\Delta$ accumulating at zero, and choose $0<b'<b$. For a sufficiently small radius $r$ use the corresponding level $n$ determined by
\[
                            b'a^{n+1}<r\le b'a^n .
\]
Take infinitely many such radii from $\Delta$ for which the levels increase and their phases are distinct; this is possible because each phase is finite.

Along a further subsequence, almost every path is on time at infinitely many of these chosen levels. In fact, if their phase-word lengths are unbounded, choose a subsequence with $\sum 2^{-L}<\infty$. The probability of being late is at most $2^{-L}$ in any phase of length parameter $L$, since paths outside its target cylinder are always on time. The first Borel–Cantelli lemma applies. Otherwise one type $u$ recurs along an infinite subsequence. Its fresh blocks are disjoint, so they succeed independently with fixed probability $2^{-|u|}>0$. By the second Borel–Cantelli lemma they succeed infinitely often almost surely. Outside its cylinder paths were always on time, and successful paths are on time throughout their phase, including the preparation time. These arguments only fix one deterministic $\Delta$ at a time, as is sufficient for estimating each scaled premeasure.

Take any $E\subset X$ and any radius cap $\epsilon>0$. Discard the finitely many chosen radii above $\epsilon$. For each point of $E$ belonging to the preceding full-$\mu$ set, take the output cylinder at its *first* remaining on-time chosen level. At each level, on-time status depends only on the output prefix. Thus these first-on-time cylinders are pairwise incomparable, and they cover $E$ except for a $\mu$-null set. For each selected cylinder choose one of the assigned points of $E$ as center, using its selected radius. For incomparable cylinders the first unequal digit occurs no later than the smaller depth, so the center distance is at least $b a^{\min(n_i,n_j)}$ and strictly exceeds both radii. This is a valid packing, using finite subfamilies if desired. Each selected cylinder has mass at most $2a^{s n_i}$; its radius obeys $r_i^s>(b')^s a^{s(n_i+1)}$. Therefore, with $c=(b')^s a^s/2$,
\[
 \mathcal P_{\Delta,\epsilon}^s(E)\ \ge\ c\,\mu^*(E),
\tag{3}
\]
because the sum of their masses is at least the outer $\mu$-measure of $E$. Taking the infimum over the caps and all scales gives (3) also for $\underline{\mathcal P}_0^s(E)$. Finally every countable cover of $X$ has total outer $\mu$-measure at least $\mu(X)=1$, so $\underline{\mathcal P}^{\,s}(X)\ge c>0$. This proves (1).
