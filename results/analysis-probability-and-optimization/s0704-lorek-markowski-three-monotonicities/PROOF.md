# Both Möbius monotonicities and stochastic monotonicity do not imply realizable monotonicity

Research manuscript. The matrix properties were independently replayed in exact integer arithmetic. This answers **Yes** to P. Lorek and P. Markowski, *Monotonicity Requirements for Efficient Exact Sampling with Markov Chains*, Markov Processes and Related Fields **23** (2017), 485–514, [Open Problem 1 on p. 500](https://openreview.net/pdf?id=5aWXrNXK0A#page=16), with a strictly positive ten-state kernel on a bounded lattice. [Journal record](https://math-mprf.org/journal/articles/id1474/). Their question is whether a chain can belong to \(\mathcal M_\downarrow\cap\mathcal M_\uparrow\cap\mathcal S\setminus\mathcal R\). Their §3, Definition 3.5 takes the same order for source and target and the two matrix signs as below. The simpler distinction \(\mathcal S\ne\mathcal R\) without both Möbius hypotheses is classical; see Fill and Machida, [*Stochastic monotonicity and realizable monotonicity*](https://doi.org/10.1214/aop/1008956698) (2001). A targeted search of the original wording, the three simultaneous hypotheses, and the authors' subsequent work found no exact resolution. This search is not a priority certification.

## 1. Order and a rectangular kernel

For a finite poset \(D\), write \(C_D(x,y)=1_{\{x\le y\}}\), the zeta matrix. With row-stochastic transition matrix \(P\) on \(D\), downward and upward Möbius monotonicity mean, respectively,
\[
C_D^{-1}P C_D\ge0,\qquad C_D^{-{\mathsf T}}P C_D^{\mathsf T}\ge0,
\]
entrywise. Stochastic monotonicity means \(P_x(U)\le P_y(U)\) for \(x\le y\) and each upset \(U\). A coupling of each comparable pair of rows in order suffices, since each upset indicator is increasing. Realizable monotonicity means the existence of one random isotone map \(F:D\to D\) with these rows as the marginals of \(F(x)\).

Let \(A=\{o,a,b,t\}\) be the four-state diamond with bottom \(o\), top \(t\), and incomparable middles \(a,b\). Let \(B\) have bottom \(O\), top \(T\), and four incomparable middles \(a_1,a_2,a_3,B_b\). The map \(\pi_B:B\to A\) sends \(O,T,B_b\) to \(o,t,b\), respectively, and each \(a_i\) to \(a\). Define a rectangular kernel \(K:A\to B\), with rows in order \((o,a,b,t)\) and columns in order \((O,a_1,a_2,a_3,B_b,T)\), by
\[
9K=\begin{pmatrix}
6&0&0&0&3&0\\
3&1&1&1&0&3\\
0&2&2&2&3&0\\
0&0&0&0&3&6
\end{pmatrix}.
\tag{1}
\]

For a direct stochastic check, first consider the kernel on \(A\) with rows, in order, \((\delta_o+\delta_b)/2\), \((\delta_o+\delta_t)/2\), \((\delta_a+\delta_b)/2\), \((\delta_b+\delta_t)/2\). Across the four covers \(o<a,o<b,a<t,b<t\), respectively, use the two equally weighted ordered output pairs
\[
(o,o),(b,t);\qquad (o,a),(b,b);\qquad (o,b),(t,t);\qquad (a,t),(b,b).
\]
Mix with weight \(1/3\) the deterministic isotone map sending \(o\) to \(o\), \(t\) to \(t\), and both \(a,b\) to \(a\). Then replace each output \(a\) by a uniform \(a_i\), lifting the other outputs uniquely. This gives (1). Each ordered pair of distinct outputs stays ordered under any such lifts, and any equal output \(a\) is lifted using the same clone in the two coordinates. Thus all four covers of \(A\) have ordered pair couplings, which establishes stochastic monotonicity of \(K\) for all comparable rows.

There are also the two rectangular inequalities
\[
C_A^{-1} K C_B\ge0,\qquad C_A^{-{\mathsf T}} K C_B^{\mathsf T}\ge0.
\tag{2}
\]
Indeed, the rows of \(C_A^{-1}K\) are \(q,K_a-K_t,K_b-K_t,K_t\), and the rows of \(C_A^{-{\mathsf T}}K\) are \(K_o,K_a-K_o,K_b-K_o,q\), where
\[
q=K_o-K_a-K_b+K_t=(1,-1,-1,-1,1,1)/3.
\]
Multiplication on the right by \(C_B\) sums over principal lower sets, and by \(C_B^{\mathsf T}\) over principal upper sets. The ordinary row differences have the requisite signs by stochastic monotonicity. For \(q\), a principal lower or upper set at an extreme has mass \(1/3\) or \(0\); at an \(a_i\) its mass is \(0\), and at \(B_b\) its mass is \(2/3\). This proves (2). The three clones are the key: their *union* retains the obstructing marginal after projection, but a single principal set at their level tests only one clone.

## 2. A single bounded lattice with a positive transition matrix

Let \(E=A\oplus B\), the ordinal sum: every state of \(A\) is below every state of \(B\). In particular \(o,T\) are its bottom and top, and \(E\) is a lattice. Let \(\mathbf1_D\) denote the all-ones column on \(D\), \(e_x\) a coordinate column, and \(\delta_x=e_x^{\mathsf T}\) a point-mass row. Initially put \(P_0\) equal to \(K\) on \(A\)-rows, and let every \(B\)-row jump to \(T\):
\[
P_0=\begin{pmatrix}0&K\\0&\mathbf1_B\delta_T\end{pmatrix},\qquad
C_E=\begin{pmatrix}C_A&\mathbf1_A\mathbf1_B^{\mathsf T}\\0&C_B\end{pmatrix},
\qquad
C_E^{-1}=\begin{pmatrix}C_A^{-1}&-e_t e_O^{\mathsf T}\\0&C_B^{-1}\end{pmatrix}.
\]
The stated inverse follows from \(C_A e_t=\mathbf1_A\) and \(e_O^{\mathsf T}C_B=\mathbf1_B^{\mathsf T}\). Stochastic monotonicity within each block follows from §1 or the constant rows, and across blocks because \(T\) is above every output. Direct multiplication gives
\[
C_E^{-1}P_0 C_E=
\begin{pmatrix}
0&C_A^{-1}KC_B-e_t\delta_T C_B\\
0&e_T\delta_T C_B
\end{pmatrix},
\qquad
C_E^{-{\mathsf T}}P_0 C_E^{\mathsf T}=
\begin{pmatrix}
e_o\mathbf1_A^{\mathsf T}&C_A^{-{\mathsf T}}K C_B^{\mathsf T}\\
0&e_O(\delta_T-K_t) C_B^{\mathsf T}
\end{pmatrix}.
\tag{3}
\]
For the first matrix, (2) applies except for the displayed subtraction, which only cancels the value \(1\) for the row \(t\) and the full principal lower set at \(T\); indeed \(\delta_T C_B\) is supported at \(T\), and \(t\) is maximal in \(A\). For the second matrix the new bottom-right block is nonnegative because \(K_t\) is stochastically dominated by \(\delta_T\). Thus \(P_0\) meets both sign tests in the same original state space \(E\).

If \(u\) is the uniform probability row on \(E\), set \(J=\mathbf1_E u\) and
\[
P=\tfrac12(P_0+J).
\tag{4}
\]
The kernel \(J\) is stochastically monotone and both Möbius tests are nonnegative: \(C_E^{-1}\mathbf1_E=e_T\) and \(C_E^{-{\mathsf T}}\mathbf1_E=e_o\). All three conditions are convex. The entries of \(P\) are at least \(1/20\), so its finite chain is irreducible and aperiodic.

## 3. A violated realization inequality

Extend \(\pi_B\) to \(\pi:E\to A\) by sending all of the \(A\) block to \(o\); this is isotone. For any deterministic isotone \(F:E\to E\), let \(G=\pi\circ F|_A:A\to A\). The events \(G(o)=b\) and \(G(b)=a\) are disjoint, since \(o<b\) and \(a,b\) are incomparable. When \(G(o)=b\), either \(G(a)=b\) or \(G(a)=t\), in the latter case forcing \(G(t)=t\). When \(G(b)=a\), either \(G(t)=a\) or \(G(t)=t\). Consequently, pointwise in the map and hence in expectation for every random isotone update, the following expression in the projected row marginals is nonpositive:
\[
\mathcal L(Q)=Q(o,\pi^{-1}(b))+Q(b,\pi^{-1}(a))
-Q(a,\pi^{-1}(b))-Q(t,\pi^{-1}(a))-Q(t,\pi^{-1}(t)).
\tag{5}
\]
But (1) gives \(\mathcal L(P_0)=1/3+2/3-0-0-2/3=1/3\), and the identical rows of \(J\) give \(\mathcal L(J)=-u(\pi^{-1}(t))=-1/10\). Hence \(\mathcal L(P)=7/60>0\), contradicting (5) if a realization existed. This completes the positive ergodic example and answers the original existence question. Nothing here asserts minimality of ten states, reversibility, or a separation for particular state-space families such as Boolean lattices.

## Formalization

The Lean 4 development in `formalization/KiwiLean/S0704/` is a **full ranked closure**. [`KiwiLean.S0704.s0704_ranked_closure`](../../../formalization/KiwiLean/S0704/Closure.lean) proves that the explicit rational ten-state kernel is strictly positive and row-stochastic on a bounded ordinal-sum lattice, satisfies both Möbius nonnegativity conditions and stochastic monotonicity for every upset, and has no joint isotone realization.

[`Basic.lean`](../../../formalization/KiwiLean/S0704/Basic.lean) kernel-checks the order/lattice instances, zeta inverse, integer-scaled matrix `180P`, row sums, both transformed Möbius matrices, and the all-upsets inequality before transferring them to the actual rational kernel. [`Closure.lean`](../../../formalization/KiwiLean/S0704/Closure.lean) defines realization using an arbitrary finite list of monotone maps with nonnegative weights summing to one and exact row marginals. The projected-diamond obstruction is `7/60` for the kernel but nonpositive for every deterministic isotone map, giving the weighted-sum contradiction.

Exact scope and the strict two-module, 18-report replay are recorded in [`formalization/S0704-SCOPE.md`](../../../formalization/S0704-SCOPE.md) and [`formalization/replays/check-s0704.sh`](../../../formalization/replays/check-s0704.sh). No minimum-state, reversibility, or Boolean-lattice-family claim is added.
