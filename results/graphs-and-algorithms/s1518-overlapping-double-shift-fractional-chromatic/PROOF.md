# The limiting fractional chromatic number of the overlapping double shift graph

**Research draft, 19 December 2026.** [W. T. Trotter, *Partially ordered sets*, Handbook of Combinatorics (1995), §8, manuscript pp.11–12](https://trotter.math.gatech.edu/papers/100.pdf#page=11) proposes that the fractional chromatic number of the overlapping double shift graphs is asymptotically 4. In the exact graph defined there, the vertices are increasing quadruples from \([n]\) and the edge pattern for \(i_1<\cdots<i_6\) is
\[
 (i_1,i_2,i_3,i_5)\ \sim\ (i_2,i_4,i_5,i_6).
\]
We prove \(\lim_{n\to\infty}\chi_f(OS_n)=4\). For each finite \(n\ge4\), \(\chi_f(OS_n)\le n(n-1)/\lfloor n^2/4\rfloor<4\); thus the class supremum, not equality at a finite \(n\), is the interpretation of 4. This is an explicit graph consequence of the Ramsey stabilization technique of [Trotter–Winkler, *Ramsey theory for probability spaces* (1998), Theorem 7.1 proof](https://trotter.math.gatech.edu/papers/105.pdf#page=12). Their stated theorem concerns fractional dimension of interval orders; its concluding comparison is with the ordinary double shift graph. Here it is the literal edges of the overlapping graph that suffice to run that argument, even without linear extensions. Targeted searches did not locate the explicit \(OS_n\) value in later work. No separate novelty is claimed for the Ramsey mechanism.

Interpret the quadruple \((a,c,b,d)\), \(a<c<b<d\), as a directed arc \([a,b]\longrightarrow[c,d]\) between interval labels. Two such arcs \([s,t]\longrightarrow[a,b]\) and \([a,b]\longrightarrow[u,v]\) are adjacent precisely when \(s<a<t<u<b<v\). The standard finite LP interpretation of \(\chi_f(G)\) is the inverse of \(\max_\mu\min_{z\in V(G)}\Pr_\mu(z\in I)\) over laws of random independent sets \(I\).

For the upper bound, color uniformly \(\lfloor n/2\rfloor\) labels from \([n]\) Up and the others Down, assigning an interval the type of its left endpoint. Take exactly the arcs departing Up and arriving Down. Adjacent arcs cannot both be taken, since their common interval would require both types. The two left endpoints of each arc are distinct, so each arc is taken with probability \(\lfloor n^2/4\rfloor/(n(n-1))\), as needed.

For the converse, fix a small \(\delta>0\). Choose \(M\) so large that \(M/(4(M-1))\le1/4+\delta\), and set \(R=2\lfloor1/\delta\rfloor+2\). For any random independent set and event \(E\) put \(p_\delta(E)=\delta\lfloor\Pr(E)/\delta\rfloor\). For an increasing \((4r+2)\)-set \(W\), write its consecutive blocks as
\[
 S,\ a,\ T,\ U,\ b,\ V
\]
where each lettered block has size \(r\); let \(A(W)=[a,b]\). Define \(D(W)\) as the event that at least one arc \([s,t]\to A(W)\), \(s\in S,t\in T\), is selected. Define \(J(W)\) similarly for outgoing arcs \(A(W)\to[u,v]\), \(u\in U,v\in V\). These two events are disjoint by the displayed \(OS\) adjacency.

By finite Ramsey, successively for the finitely many uniformities \(4r+2\) with \(1\le r\le R\), when \(n\) is sufficiently large there is a homogeneous ordered set \(H\) of size at least \((2M+1)(R+1)\): for each \(r\) the pair \((p_\delta(D(W)),p_\delta(J(W)))=(d_r,j_r)\) is constant across the \((4r+2)\)-sets in \(H\). Both sequences are nondecreasing by expanding each of the four blocks by one with \(a,b\) fixed, and each can increase strictly at most \(\lfloor1/\delta\rfloor\) times. Thus there is \(2\le r\le R\) with \(d_{r-1}=d_r\) and \(j_{r-1}=j_r\).

In \(H\) choose distinguished labels \(a_1<\cdots<a_M<b_1<\cdots<b_M\) separated by \(R\) other labels, with \(R\) labels also at the ends. For each \(i\), let \(W_i\) take these endpoints \(a_i,b_i\), and \(r-1\) immediate \(H\)-neighbors on each side of each endpoint as its four blocks. Write \(J_i=J(W_i)\) and \(D_i=D(W_i)\). If \(i<j\), let \(F_{ij}\) be the selection event for the arc \([a_i,b_i]\to[a_j,b_j]\). Add \(a_j\) to \(U(W_i)\) and \(b_j\) to \(V(W_i)\), adding one spare label to each of \(S,T\). The result is a pattern of size \(4r+2\): \(a_j\) lies strictly after \(T(W_i)\) and before \(b_i\), and \(b_j\) is after \(b_i\), and the reserved gaps allow the other additions. Both \(J_i,F_{ij}\) are contained in the expanded outgoing event and its rounded probability equals that of \(J_i\). Hence \(\Pr(F_{ij}\setminus J_i)<\delta\). Dually add \(a_i\) to \(S(W_j)\) and \(b_i\) to \(T(W_j)\), expanding the two other blocks near \(b_j\). This gives \(\Pr(F_{ij}\setminus D_j)<\delta\). Since \(D_j\cap J_j=\varnothing\),
\[
 \Pr(F_{ij})\le\Pr(J_i\setminus J_j)+2\delta.
\]

For each outcome, if exactly \(s\) of the \(M\) events \(J_i\) occur, exactly \(s(M-s)\le M^2/4\) unordered pairs differ. Averaging gives some \(i<j\) with \(\Pr(J_i\triangle J_j)\le M/(2(M-1))\). The two rounded probabilities are identical, so \(\Pr(J_i\setminus J_j)\le M/(4(M-1))+\delta/2\). Thus some vertex has selection probability at most \(1/4+7\delta/2\), for every independent-set law once \(n\) is large. Letting \(\delta\) decrease completes the proof.
