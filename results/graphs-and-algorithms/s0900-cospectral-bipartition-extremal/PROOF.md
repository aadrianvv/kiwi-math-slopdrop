# When bipartition size is maximally ambiguous under adjacency cospectrality

For a connected bipartite graph \(G\) with an edge, let \(b(G)\) be the smaller of its two bipartition sizes. The bipartition is unique up to swap.

**Theorem.** For \(N\ge6\), any two connected adjacency-cospectral bipartite graphs on \(N\) vertices satisfy
\[
 |b(G)-b(H)|\le\lfloor N/2\rfloor-2.
\]
Equality can occur exactly for the following orders, with \(s\) a positive integer:
\[
 N=2(s^2+s+2)\quad\hbox{or}\quad N=2s^2+3
\]
(in the odd case, \(s\ge2\) because \(N\ge6\)). When equality occurs, there is just one pair up to isomorphism and exchanging its two graphs. The first graph is the double star whose bipartition is as balanced as possible. The second has two centers joined through a single intermediate vertex, with the remaining vertices leaves at the two centers. The two leaf counts in this second tree are \((s+1)^2,s^2\) in the even case and \(s^2+s,s^2-s\) in the odd case. This is an attainment and equality classification for the universal upper bound, not a determination of the strictly smaller maximum at every other order.

**Priority and scope.** [Zwierzyński, Aveiro 2006, Problem AWGS.2.B, pp. 2–3](https://draganstevanovic.wordpress.com/wp-content/uploads/2012/09/sgtop.pdf#page=2) asked about determining the two part sizes from the adjacency spectrum. That source already records nonuniqueness by one, and [van Dam–Haemers, Discrete Math. 309 (2009), §2.3](https://pure.uvt.nl/ws/files/1051464/VANDAM35_dsupdate.pdf#page=3) ([DOI](https://doi.org/10.1016/j.disc.2008.08.019), preprint 2007) give arbitrarily large differences even with cospectral complements. The result here finds when the largest *possible* ambiguity is actually reached and classifies its extremizers. The starting low-rank types and their spectral formula are known; see [Oboudi, Ars Math. Contemp. 11 (2016), pp. 315–325](https://doi.org/10.26493/1855-3974.749.264). Earlier work also gives particular cospectral double stars, including [Cvetković et al.'s examples recounted in the 2025 DGS paper](https://www.sciencedirect.com/science/article/abs/pii/S0024379525003751), and [Barranca–Barrus (2025)](https://arxiv.org/abs/2506.06934) classify unrestricted mates of the specific one-sided double star \(P_2(1,n)\). [Wang–Wu (2026), Lemma 3.1 and Theorem 1.1](https://arxiv.org/abs/2610.17548) use the same invariants for chain graphs and prove double-star determination by the generalized spectrum including the complement, not adjacency determination alone. None of these is claimed as new here. Targeted searches did not find the extremal attainment statement.

## 1. Reduction to four nonzero eigenvalues

For a bipartite graph with biadjacency matrix \(M\), the nonzero adjacency eigenvalues are the positive and negative singular values of \(M\). If one graph has \(b=1\), connectedness makes it the star. Its rank-one biadjacency forces any connected cospectral mate to be complete bipartite: any two nonzero binary rows proportional over \(\mathbb R\) are identical, and connectedness prohibits zero columns. The mate has the same order and number of edges, so is the same star (its two part sizes have sum \(N\) and product \(N-1\)). Otherwise \(2\le b\le \lfloor N/2\rfloor\), giving the universal bound. Equality therefore requires a graph \(H\) with \(b(H)=2\) and another graph \(G\) with \(b(G)=\lfloor N/2\rfloor\). The rank-one case just considered cannot have different part sizes, so their biadjacency rank is two.

Here is the elementary connected rank-two normal form. Choose two independent binary rows as a basis. If all three nonzero basis patterns \(10,01,11\) occur among columns, any binary linear combination has coefficients \(\alpha,\beta\in\{0,1\}\) and \(\alpha+\beta\in\{0,1\}\); hence the only nonzero rows are the two basis rows themselves. If at most two nonzero patterns occur, columns with the same basis pattern are equal in the full matrix, so rank two gives exactly two types of nonzero column, and we transpose. In either orientation we may take two distinct row types with multiplicities \(p,q\), and columns of multiplicities \(A,B,C\) adjacent respectively to only the first type, only the second type, or both. Connectedness and rank require \(C\ge1,\ A+B\ge1\); all these valid patterns are connected. We may choose \(q\le p\) by switching the two row types.

With rows numbering \(R=p+q\) and columns \(S=A+B+C\), let \(E\) be the sum of the two squared singular values and \(D\) their product. The \(2\times2\) Gram matrix on the normalized row-type indicators is
\[
 \begin{pmatrix}p(A+C)&\sqrt{pq} C\\\sqrt{pq} C&q(B+C)\end{pmatrix},
 \qquad
 E=qS+(R-2q)A+(R-q)C,\quad
 D=pq\,\bigl(AB+C(A+B)\bigr).
 \tag{1}
\]
For \(H\), apply this with its two rows, multiplicities one each, and write the column multiplicities as \(a,b,c\), so
\[
 \ell=a+b=N-2-c,\qquad E=N-2+c,\qquad D=ab+c\ell.
 \tag{2}
\]
These two invariants plus \(N\) characterize the spectrum in rank two. In particular \(c\ge1,\ell\ge1\) and \(E\le2N-5\).

## 2. Rigidity at maximum ambiguity

Write \(m=\lfloor N/2\rfloor,\ R=m+e,\ S=m+f\), with \(e,f\in\{0,1\}\) and \(e+f=N-2m\). From (1), \(E\ge qS+R-q\). If \(q\ge3\), this is at least \(3(S-1)+R>2N-5\) since \(S-R\ge-1\). So \(q\le2\). Put \(L=A+C\) and \(k=q+L\). If \(k\ge5\), then
\[
 E\ge qm+(m-4)(5-q)\ge5m-16>4m-3\ge 2N-5
\]
when \(m\ge14\). Thus \(2\le k\le4,\ 1\le L\le3\), and \(E=km+s_0\) with \(s_0=qf+e(A+C)-q(2A+C)\ge-6\).

Suppose \(k\ge3\), so \(qL\ge2\). From (1), using \(AB+C(A+B)=LS-(A^2+AC+C^2)\ge L(m-L)\),
\[
 D\ge 2(m-2)(m-3).
\]
On the other hand \(\ell=2(N-2)-E\le m+4\), and (2) gives
\[
 D\le \frac{\ell^2}{4}+(N-2-\ell)\ell
 \le (2m-1)\ell-\frac34\ell^2
 \le \frac54m^2+m-16.
\]
The last quadratic in \(\ell\) is nondecreasing on \([0,m+4]\) for \(m\ge14\). The two bounds contradict \(2(m-2)(m-3)>\tfrac54m^2+m-16\) in this range.

Thus \(k=2\), giving \(q=1,A=0,C=1\) and \(B=S-1\). The graph \(G\) is the double star whose two centers have \(R-1,S-1\) leaves, up to swapping the centers. Equations (1)–(2) force \(c=1\), and
\[
 a+b=N-3,\qquad ab=(R-1)(S-1)-(N-3)=(R-2)(S-2).
\]
Therefore the discriminant is \((R-S)^2+2N-7\). In the even case \(N=2m\), it is \(4m-7\), which is an odd square precisely when \(m=s^2+s+2\), yielding the stated two leaf counts. In the odd case \(N=2m+1\), the discriminant is \(4(m-1)\), so \(m=s^2+1\) and the leaf counts are \(s^2+s,s^2-s\). These solutions are positive in the asserted range, and the equal invariants prove actual adjacency cospectrality. The formulas uniquely determine both trees.

## 3. The finite initial range

For \(6\le N\le27\), test (1)–(2) directly. The only accepted orders are \(8,11,16,21\), and all accepted patterns are again \(q=1,A=0,C=1\). In the odd orders there are two orientations of the same graph. For a reproducible finite check, this is the full integer loop; the square test uses only integers of size bounded by \(27^2\).

~~~js
let out = [];
for (let N=6; N<=27; ++N) {
  let m=Math.floor(N/2);
  for (let R=m; R<=N-m; ++R) {
    let S=N-R;
    for (let q=1; q<=R-q; ++q)
    for (let A=0; A<S; ++A)
    for (let C=1; C<=S-A; ++C) {
      let B=S-A-C, p=R-q;
      if (A+B===0) continue;
      let E=p*(A+C)+q*(B+C), D=p*q*(A*B+C*(A+B));
      let c=E-N+2, l=N-2-c, ab=D-c*l;
      if (c<1 || l<1 || ab<0) continue;
      let d=l*l-4*ab, r=Math.floor(Math.sqrt(d));
      if (d<0 || r*r!==d || (l-r)%2!==0) continue;
      out.push([N,R,q,A,C,(l+r)/2,(l-r)/2,c]);
    }
  }
}
console.log(JSON.stringify(out));
// [[8,4,1,0,1,4,1,1],[11,5,1,0,1,6,2,1],[11,6,1,0,1,6,2,1],
//  [16,8,1,0,1,9,4,1],[21,10,1,0,1,12,6,1],[21,11,1,0,1,12,6,1]]
~~~

Indeed the loop covers exactly the normal forms with balanced part sizes, and solves (2) for its only possible \(c\), sum and product of \(a,b\), with the nonnegativity and parity tests shown. This finishes the stated range.