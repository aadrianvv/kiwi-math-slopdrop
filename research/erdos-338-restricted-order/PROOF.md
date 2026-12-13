# A uniform bound on the restricted order of a basis

> **Priority correction (13 December 2026).** Leo Gao’s [27 November submission](https://erdosproblemaday.com/submission/npeqxy) predates this draft and explicitly claims the same uniform restricted-order bound, with a Lean proof reported in its packet. The tracker says the argument looks sound but did not build that file. We retain our independent proof as a comparison note, not a new solution to Question 3(ii). Priority for the finite single-interval criterion is still being checked.

**Research draft.** This is a proposed answer to [Erdős and Graham, *On bases with an exact order*, Acta Arithmetica 37 (1980), 201–207, p. 206, Question 3(ii)](https://www.renyi.hu/~p_erdos/1980-22.pdf#page=6), the uniform-boundedness question in [Erdős Problem 338](https://www.erdosproblems.com/338). It does not answer Question 3(iii), which asks when the two orders are equal.

For a set \(A\) of positive integers, let \(S_h(A)\) be the sums of at most \(h\) terms, with repetitions allowed, and let \(R_h(A)\) be the corresponding sums of distinct terms. Both sets include the empty sum \(0\). Write \(\Sigma(A)=\bigcup_{h\ge0}R_h(A)\). The ordinary and restricted orders are the respective least \(h\) for which \(S_h(A)\) and \(R_h(A)\) contain all sufficiently large integers, with value \(\infty\) if no such \(h\) exists. Including or removing \(0\) in \(A\) does not affect these definitions.

## 1. Statement

**Finite theorem.** For every integer \(h\ge1\) there is an integer \(C=C(h)\ge2\) with the following property. Let \(N\ge C\) be an integer and \(A\subseteq[1,N]\cap\mathbb Z\). Suppose

1. every integer in \([N/C,N]\) belongs to \(S_h(A)\);
2. for each integer \(1\le q\le C\), the reduction modulo \(q\) of \(\Sigma(A\cap[1,N/C])\) is \(\mathbb Z/q\mathbb Z\).

Then \(N\in R_C(A)\).

**Corollary.** For each \(h\) there exists \(C=C(h)\) such that, for every set \(A\) of ordinary order at most \(h\), the following are equivalent:

* \(A\) has finite restricted order;
* \(\Sigma(A)\) covers all residues modulo every \(q\le C\);
* the restricted order of \(A\) is at most \(C\).

Indeed, finite restricted order implies completeness modulo every integer. The finitely many residue tests in the second clause have finitely many witnesses. For all sufficiently large \(N\), these lie in \([1,N/C]\), and assumption 1 of the finite theorem holds. Its conclusion for every such \(N\) proves the third clause.

This answers the [bounded-by-order clause](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB338%C2%BB/) affirmatively, without an explicit growth rate. [Chen, Yang and Zhao, *On a Problem of Erdős and Graham Related to Restricted Order*, Theorems 2–3](https://arxiv.org/abs/2611.33191), give the existence criterion testing **all** moduli, and uniformity over moduli for an individual locally complete basis. Here both the finite test range and the bound on restricted order depend only on \(h\), not on the basis. We prove the finite theorem independently.

## 2. A dense set of short restricted sums

For every finite set \(A\), integer \(h\ge1\) and \(M\ge0\),
\[
 |S_h(A)\cap[0,M]|\le (h+1)^h |R_h(A)\cap[0,M]|. \tag{1}
\]
To see this, for each \(x\) on the left choose a representation whose multiplicities \(m_a\) minimize \(\sum_a m_a^2\). Put \(D=\{a:m_a>0\}\) and \(w=\sum_{a\in D}a\). Choose, once per value \(w\), a set \(T_w\subseteq A\) of size at most \(h\) with sum \(w\), of **minimum cardinality** among such sets. In the representation of \(x\), replace one copy of each element of \(D\) by one copy of each element of \(T_w\). The length does not increase. Every element of \(D\setminus T_w\) decreases the squared-multiplicity sum by \(2m_a-1\), and each element of \(T_w\setminus D\) increases it by \(1\). Hence every element with \(m_a\ge2\) lies in \(T_w\), by minimality. It follows that
\[
 x=w+\sum_{a\in T_w} c_a a,\qquad 0\le c_a\le h.
\]
There are at most \((h+1)^h\) possibilities for each \(w\), and \(0\le w\le x\), proving (1).

Suppose the finite theorem fails for some \(h\). For each \(i\ge2\) choose a counterexample \(A_i,N_i\) for \(C=i\); thus \(N_i\ge i\). Subscripts \(i\) below retain their original values on all subsequences.

By a diagonal subsequence take limits
\[
 d_{a,j}=\lim_i \frac{|R_a(A_i)\cap[0,N_i/j]|}{N_i},
 \quad 0\le a\le h,\quad j=10,11,\ldots.
\]
By (1) and assumption 1, \(d_{h,j}\ge (h+1)^{-h}/j\), whereas \(d_{0,j}=0\). Choose the least \(r\) for which \(d_{r,j}>0\) for every \(j\ge10\). Fix \(j\ge10\) with \(d_{r-1,j}=0\). We have
\[
 X_i=R_r(A_i)\cap[1,N_i/j],\qquad
 |X_i|\gg N_i,\qquad e_i=|R_{r-1}(A_i)\cap[0,N_i/j]|=o(N_i). \tag{2}
\]
The lower constant need not be uniform over all counterexample sequences. Fix one representing set \(F_x\subseteq A_i\) of size at most \(r\) for each \(x\in X_i\). For any fixed \(a\in A_i\), the number of \(x\in X_i\) with \(a\in F_x\) is at most \(e_i\), by subtracting \(a\).

## 3. A compact limit with moving frequencies

Let \(L_i\) be a positive integer divisible by every fixed \(q\) for all sufficiently large \(i\), with \(L_i/N_i\to10\). For example take the smallest multiple of \(k_i!\) at least \(10N_i\), where \(k_i\) is maximal with \(k_i!\le\sqrt{N_i}\). Set \(\lambda=1/10\). On \(G_i=\mathbb Z/L_i\mathbb Z\) let \(f_i=\mathbf1_{X_i}\), using probability Haar measure and normalized convolution.

Let \(D\) be a countable product of circles \(\mathbb T=\mathbb R/\mathbb Z\). Define a homomorphism \(\gamma_i:G_i\to D\) with coordinates

* time \(v/L_i\);
* residues \(v/q\bmod1\), one for each \(q\ge1\), using the zero coordinate until \(q\mid L_i\);
* \(v\xi_{i,k}/L_i\) for \(k\ge1\), listing all frequencies \(\xi_{i,k}\) of \(G_i\) in nonincreasing order of \(|\widehat f_i|\), then padding with zeros.

Pass to a further subsequence so that the pullback of each character of \(D\) is either eventually trivial or eventually nontrivial. This is possible since the characters are the finite integer combinations of coordinates. Let \(K\) be the closed subgroup of \(D\) cut out by all eventually trivial characters.

The pushforwards \(\mu_i\) of Haar probability converge weakly to Haar probability \(\mu\) on \(K\). Indeed, each subsequential limit is supported on \(K\), and integrating a character gives \(1\) or \(0\) according as its pullback is eventually trivial or nontrivial. An eventually nontrivial character cannot therefore be trivial on \(K\). These integrals agree with Haar; characters determine measures by Stone–Weierstrass. The same density and orthogonality argument shows that each character of a closed subgroup of \(D\) is the restriction of an ambient character: otherwise it is orthogonal to a uniformly dense linear span.

Take another subsequence so that
\[
 \gamma_i(N_i)\longrightarrow T\in K,\qquad
 (\gamma_i)_*(f_i\,dm_{G_i})\ \longrightarrow\ f\,d\mu
\]
weakly, with \(0\le f\le1\) since the pushed measures are dominated by \(\mu_i\). Every limit of individual points from the varying images is in \(K\), directly from the defining relations. The time projection \(\pi:K\to\mathbb T\) is onto, since its Haar image is uniform. It is an open map: a continuous surjective homomorphism from a compact group onto a Hausdorff group is a quotient map, and the saturation of an open set under its kernel is open. We have \(\pi(T)=\lambda\), and \(f\) has positive integral by (2), supported up to null sets at times \([0,\lambda/j]\).

For any \(v_i\in G_i\) with \(\gamma_i(v_i)\to v\in K\) we claim
\[
 (f_i*f_i*f_i)(v_i)\ \longrightarrow\ (f*f*f)(v). \tag{3}
\]
For each fixed number \(J\) of leading Fourier coordinates, coefficient convergence follows from weak convergence of the measures, and evaluation at the points converges. The leading characters are distinct on \(K\) because their pullbacks are eventually distinct. Every remaining coefficient has magnitude at most \((J+1)^{-1/2}\) by Parseval. The same bound holds on \(K\), since a character distinct from these \(J\) has a pullback eventually distinct from them. Thus the tail of each cubic Fourier series is bounded in absolute value by \((J+1)^{-1/2}\), again by Parseval. The limiting series is absolutely convergent and defines the continuous convolution, proving (3).

Consequently
\[
 U=\{v\in K:(f*f*f)(v)>0\}
\]
is open and nonempty. Its time projection is contained in \([0,3\lambda/j]\) by the support of \(f\), and contains a nonempty open interval \(I\) strictly inside \((0,\lambda)\).

## 4. Phase adjustment by distinct small summands

Let \(P=\ker\pi\). For each \(q\), write \(\rho_q:P\to\mathbb Z/q\mathbb Z\) for the residue coordinate, identifying \(a/q\bmod1\) with \(a\bmod q\). It is onto, for instance by taking a subsequential limit of \(\gamma_i(1)\).

**Residue fact.** If \(H\) is a closed subgroup of finite index \(q\) in \(P\), then \(H=\ker\rho_q\).

Indeed, take any character of \(P/H\), pull it back to \(P\), and extend to an ambient character \(\chi\) as above. On \(K\), \(q\chi\) vanishes on \(P\) and thus equals \(\ell\pi\) for some integer \(\ell\), writing characters additively. This relation pulls back eventually to \(q a_i=\ell\bmod L_i\), where \(a_i\) is the frequency of \(\chi\circ\gamma_i\). Hence \(q\mid\ell\). Subtracting \((\ell/q)\pi\) from \(\chi\) leaves a character whose pullback frequency is a multiple of \(L_i/q\). Passing to a subsequence with a fixed multiple modulo \(q\) shows that the resulting character equals that multiple of the \(q\)-residue coordinate on \(K\), by stabilization of the character relations. In particular every character of \(P/H\) kills \(\ker\rho_q\). The characters separate points of the finite abelian quotient, so \(\ker\rho_q\subseteq H\); both have index \(q\).

Take a further subsequence such that the finite subsets \(\gamma_i(A_i)\) converge in the Hausdorff metric to a compact set \(B\subseteq K\). Also arrange that the counts of points in each member of a countable open basis of \(D\) are eventually constant or tend to infinity. Distinct elements of \(A_i\) have distinct images by the time coordinate. Let \(E\subseteq B\) consist of those points for which every open neighborhood has counts tending to infinity. Then \(B\setminus E\) is countable: each basis neighborhood with bounded counts contains only finitely many points of \(B\), by Hausdorff convergence. Given a fixed finite list of points of \(E\), allowing repetitions, one can approximate each of them by images of **pairwise distinct** elements of \(A_i\), avoiding any specified bounded number of other elements. This follows by successively taking distinct choices in shrinking neighborhoods, with the shrinkage sufficiently slow.

Put \(B_0=B\cap P\) and \(E_0=E\cap P\). Assumption 1 gives
\[
 P=h(B_0\cup\{0\}). \tag{4}
\]
For any \(z\in P\), arbitrarily small neighborhoods of \(z\) in \(K\) contain points of arbitrarily small **positive** time by openness of \(\pi\). Their intersections with suitable time intervals bounded away from zero have positive Haar measure. By weak convergence, and since \(N_i/(iL_i)\to0\), we may thus choose integers \(N_i/i\le y_i\le N_i\) with \(y_i/N_i\to0\) and \(\gamma_i(y_i)\to z\). Explicitly, first fix a neighborhood and an interval inside \((0,\lambda)\); all sufficiently large \(i\) have an image point there. Then diagonalize over neighborhoods and intervals shrinking to time zero. Represent \(y_i\) with at most \(h\) terms from \(A_i\), pad by zeros and pass to limits of the individual images. Each summand is between zero and \(y_i\), so its limit is in \(B_0\cup\{0\}\). This proves (4).

Let \(H\) be the closed subgroup of \(P\) generated by \(E_0\). By (4), \(P/H\) is countable, since the image of \(B_0\cup\{0\}\) there is countable. A countable compact group is finite, by translation invariance and countable additivity of Haar probability. Write \(q=[P:H]\), so \(H=\ker\rho_q\). Finite sums from \(E_0\), with repetitions and the empty sum allowed, are dense in \(H\): in a compact metrizable group positive multiples of any element return arbitrarily close to zero, so the closed monoid also contains its negative.

## 5. Time adjustment and conclusion

For every \(0<\epsilon<\lambda\), the set \(E\) has an element of time strictly between \(0\) and \(\epsilon\). In fact each real \(t\in(0,\epsilon)\) is a sum of at most \(h\) times of points of \(B\) in \([0,\epsilon]\), by applying assumption 1 to \(\lfloor t L_i\rfloor\) and taking limits of the summands. These are ordinary real sums because the integer summands are nonnegative and their sum is less than \(L_i\). Thus the positive times of \(B\) there cannot be countable, while \(B\setminus E\) is countable.

Choose \(e\in E\) with \(0<\tau=\pi(e)<|I|\), using representatives in \([0,1)\). There is an integer \(m\ge1\) with \(\lambda-m\tau\in I\). Choose \(z\in U\) of that time and put
\[
 \zeta=T-me-z\in P.
\]
For large \(i\), assumption 2 provides a subset \(D_i\subseteq A_i\cap[1,N_i/i]\) whose sum has residue \(\rho_q(\zeta)\) modulo \(q\). A minimum-cardinality such subset has at most \(q-1\) terms: otherwise two of the partial sums, including the empty sum, coincide modulo \(q\), and a nonempty block can be deleted. In particular its sum is \(o(N_i)\). Pass to a subsequence on which the image of that sum tends to some \(u\in P\). Then \(\rho_q(u)=\rho_q(\zeta)\), so \(\zeta-u\in H\).

By the density of finite sums of \(E_0\), choose a fixed list \(e_1,\ldots,e_\ell\in E_0\) such that
\[
 v=T-me-u-\sum_{a=1}^{\ell}e_a\in U.
\]
Using the approximation property of \(E\), realize \(m\) copies of \(e\) and the displayed list by distinct elements of \(A_i\) outside \(D_i\). Together with \(D_i\) these form a set \(W_i\) of bounded cardinality, say at most \(m+\ell+q\). Write \(w_i=\sum_{a\in W_i}a\). The time coordinates of the individual summands give \(w_i/L_i\to m\tau<\lambda\) as a real limit, and \(\gamma_i(N_i-w_i)\to v\).

By (3) the number of ordered triples \(x_1,x_2,x_3\in X_i\) with sum \(N_i-w_i\) is \(\gg N_i^2\). There is no wrap-around: the triple sums are at most \(3N_i/j\) and \(0<N_i-w_i\le N_i\) eventually. The number of these triples with any \(F_{x_b}\) meeting \(W_i\) is at most \(3|W_i|e_i|X_i|\), since two entries determine the third. The number with two representing sets intersecting is at most \(3|X_i|r e_i\), by first fixing one entry of the pair. Both bounds are \(o(N_i^2)\) by (2).

Some triple therefore gives pairwise disjoint representing sets, all disjoint from \(W_i\). Their union with \(W_i\) represents \(N_i\) by at most \(3r+m+\ell+q\) distinct elements of \(A_i\). This fixed number is less than \(i\) eventually, a contradiction. This proves the finite theorem. \(\square\)

The proof is nonquantitative. No bound such as \(O(h)\), no optimal order function, and no criterion for the restricted order to equal the ordinary order are asserted.
