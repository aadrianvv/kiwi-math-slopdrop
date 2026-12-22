# Green balls in one-dimensional lamplighter groups are sharply Følner

[Antoine Gournay, relaying Pierre Mathieu, Warwick 2015 Question 6, printed p. 4](https://warwick.ac.uk/fac/sci/maths/research/events/2014-15/nonsymposium/random/Openprobs.pdf#page=4) asks whether balls for the Green metric are Følner, and singles out the Liouville setting as the proposed positive scope. We prove this with sharp boundary order for two natural symmetric Cayley walks on \(F\wr\mathbb Z\), for any fixed finite lamp group \(F\) of order \(q\ge2\). We also determine an explicit nonconstant logarithmically periodic volume profile. This is a scope result, not a resolution for all Liouville Cayley graphs or for all generating sets of the lamplighter group. [Brofferio–Woess (2005), Theorem 4.2(b)](https://arxiv.org/pdf/math/0403267#page=10) already give the leading Green kernel for the first walk, the simple walk on \(DL(q,q)\). We do not claim that leading asymptotic as new. The exact height dependence and level-set analysis below are not consequences merely of pointwise Green asymptotics. Targeted searches did not locate the sharp Følner or volume conclusions in these models.

## 1. Models and theorem

Label the base line by \(\mathbb Z\), and start all lamps in the identity state and the walker at 0. In the **edge-lamp walk**, edge \(j\) between \(j,j+1\) carries one lamp. At each step choose direction uniformly and reset the lamp on the traversed edge uniformly in \(F\), independently. This is simple random walk on the canonical degree-\(2q\) lamplighter Cayley graph \(DL(q,q)\). In the **vertex-lamp walk** choose direction uniformly and reset the departure and arrival lamps by independent uniform elements. This is simple random walk on the associated degree-\(2q^2\) Cayley graph. Indeed each reset can be written as multiplication of the old lamp by an independent uniform group element; the associated step generators are distinct and closed under inverses in each model. Thus both descriptions work for nonabelian \(F\) too.

Let \(G(o,x)\) be the Green function and \(B_t=\{x:G(o,x)\ge t\}\). For small \(t>0\), let \(m=m(t)\) be the largest positive integer satisfying \(t m q^m/A\le1\), where \(A=2(q/(q-1))^2\) in the edge-lamp walk and \(A=2(q/(q-1))^2/q\) in the vertex-lamp walk. Put \(z=t m q^m/A\) and define
\[
  H(v)=\operatorname{area}\{(u,w)\in[0,1]^2:u+w-2uw\ge v\}.
\]
As \(t\downarrow0\), in both models
\[
   \frac{t\,|B_t|}{m}
      =2z\sum_{j\ge0}q^{-j}H(zq^{-j})+o(1),\qquad
   |\partial B_t|\asymp m q^m.                                               \tag{1}
\]
The right-side profile is bounded above and away from zero over the possible phases, and is nonconstant. With \(t=G(o,o)e^{-r}\), \(m\sim r/\log q\) and \(B_t\) is the corresponding radius-\(r\) Green ball. Thus its edge-boundary fraction is \(\Theta(1/r)\). One may instead use strict superlevel/open-ball conventions without changing these conclusions.

Both walks are Liouville. For example, add independent laziness without changing the harmonic functions, and couple two independent base walks until they meet: their difference is a centered irreducible recurrent one-dimensional finite-range walk. Subsequently use the same steps and the same uniform reset *values*, coupling the bases forever. The finite set of remaining different lamps is eventually erased by recurrence of the common base walk. Eventual coupling shows equality of any bounded harmonic function at the two initial states. Transience of the lamplighter walk also follows from the Green calculation below.

## 2. Exact one-dimensional representation and uniform expansion

For a target, let \([-a,b]\) be the smallest integer interval containing 0, the target walker position \(h\), and the positions of all its nonidentity lamps (both endpoints of each such edge in the edge-lamp model). Write \(s=a+b\). Given the whole base walk trajectory through time \(n\), the lamps on all traversed edges, or all visited vertices if \(n\ge1\), are independent uniform, since the latest reset draws are independent. If the base path minimum/maximum are \((-A_0,B_0)\), the target is impossible unless \(A_0\ge a,B_0\ge b\). In the edge model its conditional lamp probability is \(q^{-(A_0+B_0)}\); in the vertex model it is \(q^{-(A_0+B_0+1)}\). Thus for \(s\ge1\)
\[
 G(o,x)=q^{-\iota}\sum_{A_0\ge a,\ B_0\ge b}q^{-A_0-B_0}K_{A_0,B_0}(h),
        \qquad \iota=0\text{ or }1,                                          \tag{2}
\]
where \(K_{i,j}(h)\) is the sum over times of the probability of being at \(h\) with running extrema exactly \((-i,j)\). Even at the origin the sum is finite: the \(K_{i,j}\) are bounded by the Green totals before leaving a finite interval, of order \(i+j+2\), and the possible time-zero correction is finite.

The killed simple-walk Green total at \(h\) in \([-i,j]\) is
\[
        g_{i,j}(h)=\frac{2(i+1+\min(0,h))(j+1-\max(0,h))}{i+j+2},
\]
by the discrete second-difference equation with zero boundary at \(-i-1,j+1\). If the interval fails to contain both 0 and \(h\), set the total to zero. Inclusion–exclusion shows \(K_{i,j}=g_{i,j}-g_{i-1,j}-g_{i,j-1}+g_{i-1,j-1}\). In this difference for \(i\ge a,j\ge b\) the displayed expression holds also at the decremented integer endpoints, because any inadmissibility makes one of its numerator factors zero (for \(s\ge1\) the denominator remains positive). For fixed \(a,b\), on \([-a,b]\) each expression in (2) is affine on \([-a,0]\) and on \([0,b]\); in particular this is true of the exact Green function \(G\) itself, not just of the leading term.

For completeness extend the displayed rational function to real \((i,j)\) inside the unit difference rectangle. With \(S=i+j+2\), \(U=i+1+\min(0,h)\), \(V=j+1-\max(0,h)\), its mixed derivative is
\[
                       2\left(\frac{|h|}{S^2}+\frac{2UV}{S^3}\right).
\]
Integrate over the difference rectangle. At \(i=a+\ell,\ j=b+k\) (before the unit decrements), \(S=s+O(1+\ell+k)\), \(U/s=\min(u,w)+O((1+\ell+k)/s)\), \(V/s=1-\max(u,w)+O((1+\ell+k)/s)\), where \(u=a/s,\ w=(a+h)/s\). Throughout, \(S\ge s,\ U,V\ge0,\ U+V\le S\). It follows uniformly that \(s K_{a+\ell,b+k}(h)=2(u+w-2uw)+O((1+\ell+k)/s)\); the bound for \(\ell+k\ge s\) follows already from boundedness of both sides apart from the error. Sum the geometric weights and their first moments in (2). This yields
\[
            G(o,x)=\frac{A q^{-s}}{s}
                 \left[u+w-2uw+O_q(1/s)\right] .                              \tag{3}
\]

## 3. Level sets: boundary and volume

For fixed \(s\), the integer parameters are \(0\le a\le s,\ -a\le h\le s-a\), with \(b=s-a\). Except for \(O(s+1)\) choices where an endpoint equals 0 or \(h\), both endpoint lamps must be nonidentity and all other lamp values in the hull are unrestricted. Thus each ordinary type represents exactly \(D q^s\) states, where \(D=(1-1/q)^2 q^\iota\); every exceptional type represents at most \(q^{s+\iota}\). In the edge model an endpoint lamp means the edge adjacent to that endpoint inside the interval. The parameter grid \((u,w)=(a/s,(a+h)/s)\) is the full square mesh. Its area distribution for \(f(u,w)=u+w-2uw\) has no atoms. Consequently its mesh superlevel fractions converge uniformly in the level: use fixed-level Riemann sums and the continuity of the limiting distribution function to bracket levels by a fixed fine mesh.

From (3), a shell \(s=m-j\) with fixed \(j\ge0\) contributes \(D s^2 q^s[H(zq^{-j})+o(1)]\) uniformly in phase. Shell \(m+1\) has threshold above one in the square coordinates, and contributes \(o(m^2q^m)\) by the same uniform mesh bound; shells \(s\ge m+2\) are disallowed by (3) for large \(m\). All shells \(s<m-J\) contribute \(O(m^2q^{m-J})\) by total type counts. Therefore \(|B_t|/(m^2q^m)=D\sum_{j\ge0}q^{-j}H(zq^{-j})+o(1)\). Using \(AD=2\) gives (1). Here \(m/[q(m+1)]<z\le1\), and every interior phase in \((1/q,1)\) is achieved along a sequence. The profile is positive uniformly, for instance by the term \(j=2\). It is nonconstant: \(f=(1-(2u-1)(2w-1))/2\), so the density computation for the product of two independent uniform \([-1,1]\) variables gives \(H'(v)=\log|1-2v|\) for \(0<v<1\), \(v\ne1/2\). In the profile the first term has a negatively divergent derivative as \(z\downarrow1/2\) from above, whereas the derivative sum of the terms \(j\ge1\) stays bounded there. The approach is within the phase interval for every \(q\ge2\), including at its left endpoint for \(q=2\).

For the upper boundary count, fix \(s,a,b\). A graph step changing height by one preserves the hull whenever both heights are at least one lattice step from its endpoints: in that case none of the reset lamps can change the hull. The vertices at the endpoint layers or the neighboring layers cost \(O_q(q^s)\) per \(a\), so all edges incident to them can be charged there. For the other steps the membership test as a function of height changes at most once on each of its two affine pieces; thus only \(O_q(q^s)\) more edges per \(a\) can be boundary edges, including any equality convention. Charge each edge at an inside endpoint, and sum \(O_q((s+1)q^s)\) over \(s\le m+1\), to get \(O_q(mq^m)\).

For the lower count, take a fixed large \(J\) and use only shell \(s=m-J\), so the test threshold \(\theta=t s q^s/A\) is in a fixed \([\theta_0,\theta_1]\subset(0,1/4)\) for all large \(m\). There are \(\Omega_q(s)\) offsets with \(u\in[\theta_0/8,\theta_0/4]\). In each such type, the value \(f(u,w)\) is strictly below \(\theta_0\) at \(w=\theta_0/3\), and equals \(1/2\) at \(w=1/2\). Use nearest interior lattice heights with those normalized positions. The uniform error in (3) makes the first outside and the second inside; between them is an adjacent pair of layers of opposite membership. These heights are a fixed positive fraction of \(s\) from both endpoints, so all upward graph edges between them preserve the hull. Each such pair has at least \(D q^s\) distinct boundary edges (each vertex of the lower layer has an upward edge). Different offsets give disjoint counted edges. This proves \(\Omega_q(mq^m)\), completes (1), and gives the asserted sharp Følner order.