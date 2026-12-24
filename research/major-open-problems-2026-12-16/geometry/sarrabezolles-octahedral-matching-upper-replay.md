# Matching upper construction for the exact octahedral-system bound

Companion to [the all-size lower proof](sarrabezolles-octahedral-systems-exact-all-sizes.md). This is a self-contained check of the **prior** [Sarrabezolles 2015 thesis, Proposition 5.1.1, printed pp.91–94](https://cermics.enpc.fr/cermics-theses/2015/2015/sarrabezolles.pdf#page=95) upper construction in all cases relevant to the minimizing formula, not a separate novelty or ranking. In particular the check removes boundary-condition ambiguity from the printed Case (b).

Let \(m_1\ge\cdots\ge m_N=r\ge2\), \(m_{N+1}=1\), \(P_k=\sum_{i\le k}(m_i-2)\), and
\(C(k)=P_k+rt-(r-2)c\) with \(t=m_{k+1}\), \(c=\min(k,t)\).
Label the vertices of each colour by \([m_i]\), setting a request for label \(a\) larger than \(m_i\) equal to \(m_i\). An umbrella has one free colour and fixed coordinates elsewhere. A symmetric difference of umbrellas is octahedral.

For \(N=1\) use the only class in full. For \(N\ge2\), a minimizing \(k\) is never \(N-1\): at \(k=N-1\), \(t=r\), whence \(C(k)\ge P_k+2r\), whereas \(C(N)=P_k+r\).

If \(k=0\), take \(m_1\) umbrellas with free colour \(N\), fixing every other coordinate at the label \(j\) (clipped as above), for \(1\le j\le m_1\). They are disjoint by colour 1, cover every class, and give \(r m_1=C(0)\).

If \(k=N\), use the following elementary umbrella chain on colours \(1,\ldots,N\): the \(j\)-th umbrella varies colour \(j\), fixes earlier colours at 2 and later colours at 1. Consecutive umbrellas share exactly their one transition point, while nonconsecutive umbrellas do not meet. These transition points are distinct. In the symmetric difference the all-1 and all-2 points survive, and any vertex label \(\ge3\) in a variable colour is untouched by cancellations. Thus all vertices are covered and the edge count is \(\sum_i m_i-2(N-1)=C(N)\).

For the remaining case \(1\le k\le N-2\), put \(s=k-c\), so \(c\ge1\). Take:
- the chain \(P_1,\ldots,P_s\) on those first \(s\) colours, fixing all later labels at 1;
- for each \(1\le j\le c\), an umbrella \(Q_j\) whose free colour is \(s+j\), fixing its earlier labels at 2 and its later labels at \(j\);
- for each \(c+1\le j\le t\), an umbrella \(U_j\) of colour \(N\) with every other label \(j\).

If \(s\ge1\), the subfamily \(P_1,\ldots,P_s,Q_1\) is just the above chain on the first \(s+1\) colours with every other coordinate fixed to 1. Its transition cancellations are exactly \(s\), each removing two edges from the total. The same cancellation count is zero for \(s=0\) and \(Q_1\) alone. Every other umbrella \(Q_j\) and every \(U_j\) is disjoint from that chain and from every other such umbrella, as they have distinct fixed values at colour \(k+1\), which is not their free colour and has size \(t\). All first \(k\) classes are covered by the chain and \(Q_j\)'s (the chain endpoints keep both 1 and 2), and on each later class the clipped labels \(1,\ldots,t\) occur, either in the chain, in \(Q_j\), or in \(U_j\). The last class is also covered this way even if there are no \(U_j\)'s, since then \(c=t\ge r\). Hence the resulting system is full-cover and its cardinality is
\[
 \sum_{i=1}^k m_i-2s+r(t-c)=P_k+2c+r(t-c)=C(k).
\]

Independent diagnostics: exact integer construction and coverage check of all canonical internal prefixes plus all minimizing prefixes for ordered profiles \(2\le N\le10\), \(8\ge m_1\ge\cdots\ge m_N\ge2\), checked 150,723 cases, including 19,440 minimizing profiles and 1,982 minimizing internal prefixes. Exhaustive Gray-code enumeration of anchored parity values in the boxes \((2,2),(3,4),(2,2,3),(2,2,2,2),(3,3,3),(4,3,2),(5,3,2),(4,4,2),(2,2,3,2)\) independently matched the full-cover minima \(2,5,3,2,5,5,6,6,3\), and tested the lower inequality on every nonempty code word for its actual covered set and largest permissible \(r\). To see the enumeration is exhaustive, the values at cells with a distinguished zero coordinate are arbitrary; the value of any all-nonzero cell is their XOR over the other corners of the box pairing each coordinate with zero. The resulting assignments satisfy all two-point box conditions, because conditions on these anchored boxes generate arbitrary box conditions by multilinearity over \(\mathbb F_2\). These diagnostics are not used for the proof.