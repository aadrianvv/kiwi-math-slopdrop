# Kalai's bound for the Hansen polytope of every finite graph

Research draft. This concerns the true stable-set polytope of a finite simple graph, **without a perfectness hypothesis**. It does not prove the bound for arbitrary anti-blocking bases or arbitrary centrally symmetric polytopes. Use §§1–4 and the four-vertex counts and threshold characterization of §5 in the domination companion, and the lifted-neighbor inequality (8) and charge convention of §1 in the fractional companion. Neither auxiliary theorem for a restricted class is assumed to extend beyond its proved scope.

Prior graph-family cases include [split graphs, Freij–Henze–Schmitt–Ziegler (2013)](https://arxiv.org/abs/1201.5790) and [cographs, Parker](https://github.com/jeremypparker/mahler-hansen-cograph). The theorem of [Sanyal–Winter](https://arxiv.org/abs/2308.02909) applies to locally anti-blocking polytopes; the domination companion §6 shows why that hypothesis cannot simply be imposed on these twisted prisms. The present result covers in particular all perfect graphs, and uses the same twisted-prism definition for imperfect graphs.

**Theorem.** Let \(Q=Q(G)=\operatorname{conv}\{\mathbf1_I:I\text{ stable in }G\}\) for a finite simple graph \(G\) with \(n\) vertices. Then
\[
 s(H(Q))\ \ge\ 3^{n+1}+16N_{P_4}(G)
                    +24(N_{C_4}(G)+N_{2K_2}(G)).
\]
The value \(3^{n+1}\) occurs precisely for threshold graphs.

## 1. Deficits

Recall the ordered pair count \(D(Q)\) for states whose words differ everywhere. A nonextreme state has nonempty active set \(A\) (letter \(X\)) and partitions the remaining vertices into \(P\) (letter \(Y\), blocked) and \(N\) (letter \(Z\), slack). Its charge is the number of nonextreme neighbors plus twice its number of extreme neighbors. All charges sum to \(D(Q)-2\). A nonextreme state has charge at least two, at least three when not mixed (one of \(P,N\) is empty), and four if \(A=V\). For a mixed state the charge is the degree and satisfies
\[
             \deg(w)\ge U(Q_P)+U((Q_N)^\vee),                     \tag{1}
\]
where \(U\) counts proper nonempty faces meeting the strictly positive orthant, and \(B^\vee\) is the antiblocker. For a nonempty coordinate set these counts are at least one, and at least three unless the corresponding polytope is a coordinate simplex.

We prove \(D(Q)\ge3\cdot2^n\) by induction, the cases \(n=0,1\) as in the companions. If some two vertices have neighborhoods comparable outside the pair, the argument of §5 of the domination companion gives a coordinate \(i\) with \(D(Q)\ge2D(Q_{V-i})\). It uses just that pair in the current graph, so applies without a hereditary hypothesis because our induction includes all smaller graphs. Hence assume from now on that **no two distinct vertices have comparable neighborhoods outside the pair**.

We need three units per nonempty active set, with an additional unit at \(V\). A source is an active set whose total charge is below three. Its deficit is just one. It has a unique state, necessarily mixed with \(P\) a clique and \(N\) stable: indeed \(Q_P\) is a simplex exactly for a clique, and \((Q_N)^\vee\) is a simplex exactly when \(Q_N\) is a box, i.e. when \(N\) is stable. A source therefore has a unique all-\(X\) face \(F\) on its projection \(Q_A\).

## 2. The projection of a source after one deletion

We give the details for the genuine stable-set polytope, including where integrality matters.

* For any all-\(X\) face \(F_0\) of \(Q_S\), every stable-set indicator in \(F_0\) is a maximal stable set of \(G[S]\), since \(F_0\) has a tight strictly positive upper normal (average witnesses). For \(j\notin S\) the state extending \(F_0\) has a \(Z\) at \(j\) exactly when some such stable set can be augmented by \(j\). In fact slackness allows adding a tiny positive \(j\)-coordinate to a relative interior point of \(F_0\). A convex decomposition into stable sets then uses one containing \(j\); its projection is in \(F_0\). Conversely a compatible indicator in \(F_0\) rules out a tight upper normal positive at \(j\), since the restriction of any such normal is tight on all of \(F_0\).
* If \(F\) is the unique all-\(X\) face on \(A\), it contains **every** maximal stable-set indicator of \(G[A]\). Such an indicator is the unique maximizer of some strictly positive linear functional \(c\) (put weight \(|A|+1\) on it and 1 off it). Maximize \(c\cdot x+\epsilon\sum_{i\in A}\log x_i\) for \(\epsilon>0\). Every maximizer is positive and coordinatewise maximal, hence lies in \(F\). As \(\epsilon\downarrow0\), any limit maximizes \(c\): compare with each fixed strictly positive feasible point and use density and \(\log x_i\le0\). Closedness proves the assertion.

For a source define its witnesses to be
\[
 W_A=\{a\in A:\ \exists\,d\in P,\ t\in N,\quad
                           ad\notin E,\quad at\in E\}.
\]
This set is nonempty. For **each** choice of \(d,t\) there is a vertex adjacent to \(t\) and not to \(d\), distinct from the pair, by incomparability. Such a vertex cannot be in \(P\) (a clique) or in \(N\) (stable). Moreover \(|A|\ge2\): if \(A=\{a\}\), a blocked \(d\) would be adjacent to \(a\) by the first fact above.

Fix a witness \(a\), write \(A'=A-\{a\}\), and let \(F^\vee\) denote the dual face in \((Q_A)^\vee\). At least one of the two faces
\[
              F\cap\{x_a=0\},\qquad F^\vee\cap\{y_a=0\}          \tag{2}
\]
has positive support on **all** of \(A'\). Indeed, if the first does not, some \(b\in A'\) belongs to no maximal stable set of \(G[A]\) omitting \(a\). Then \(ab\) is a nonedge. Every neighbor \(c\) of \(a\) in \(A\) is adjacent to \(b\), since otherwise extend \(\{b,c\}\) to a maximal stable set. Each such \(c\) therefore lies in a maximal clique omitting \(a\), by extending the edge \(bc\). For a nonneighbor of \(a\) this last assertion is automatic. Every maximal clique indicator is a coordinatewise maximal point in \((Q_A)^\vee\): any outside vertex has a nonneighbor on the clique, and singleton coordinates are bounded by one. It lies in \(F^\vee\) by the same positive-normal approximation as above, or directly as follows. The sum of coordinates on the clique is maximized when all of them equal one, forcing all others zero. Approximate this nonnegative linear functional by adding the positive log barrier as above, which places the maximizers in the unique all-\(X\) face of the antiblocker, unique by duality. Averaging the clique indicators just found proves the required support in (2).

If both alternatives work, choose one, once for each \((A,a)\). We now define an actual receiving state on active set \(A'\), with blocked and slack sets denoted by \(P',N'\). No uniqueness on \(A'\) is assumed.

**Type Y.** Use the first face in (2). It is an all-\(X\) face on \(A'\) after dropping coordinate \(a\), since it has positive support there and every position was covered by a tight positive normal of \(F\). (A face on the coordinate section is read in that section.) Lift this face to the full state. Then
\[
          P'\supseteq P\cup\{a\},\qquad
          P'\setminus(P\cup\{a\})\ \subseteq\
                           \{j:aj\notin E\}.                     \tag{3}
\]
The inclusion follows by retaining all tight upper witnesses of the old blocked positions, and a tight upper witness covering \(a\), upon setting \(a\) to zero. For the second assertion, if \(j\in N\) is adjacent to \(a\), a compatible stable set in \(F\) omits \(a\). It still gives a compatible indicator in the chosen face on \(A'\), so \(j\in N'\).

**Type Z.** Use the second face in (2), dropping \(a\), taking the dual on \(A'\), and lifting. Now
\[
          N'\supseteq N\cup\{a\},\qquad
          N'\setminus(N\cup\{a\})\ \subseteq\
                           \{j:aj\in E\}.                         \tag{4}
\]
The inclusion is the dual of the first inclusion in (3), using projection–antiblocker commutation and swapping letters. The second assertion does **not** assume integrality of the full antiblocker. If \(j\in P\) has become slack and \(aj\notin E\), take a maximal stable set of \(G[A']\) compatible with \(j\) supplied by the first fact above. Add \(a\) if this preserves stability, and otherwise keep the set. Either way it is maximal in \(G[A]\) and still compatible with \(j\). By uniqueness it occurs in \(F\), contradicting \(j\in P\).

Give the chosen receiving state a debt of \(1/|W_A|\). The total debt sent by a source is exactly one.

## 3. The ledger at a fixed receiving state

In type Y, the original \(d,t\) witnessing \(a\) still satisfy \(d\in P'\), \(t\in N'\) by (3). Thus \(P'\) is **not a clique**, since \(a,d\in P'\); \(N'\subseteq N\) is stable and nonempty. In type Z, (4) similarly gives \(d\in P'\), \(t\in N'\), so that \(N'\) is **not stable**, and \(P'\subseteq P\) is a nonempty clique. The two types therefore never charge the same state.

For the rest of this section use the following local notation:

* In type Y use the original graph, and let \(B=P'\), \(C=N'\).
* In type Z use the **complementary graph** for the following purely combinatorial argument, and let \(B=N'\), \(C=P'\).

In either local graph, \(C\) is nonempty stable and \(B\) is not a clique. A candidate \(a\in B\) sending debt to this state identifies its source uniquely by \(A=A'\cup\{a\}\). That source has, in this local notation, a clique \(D_a\subseteq B\setminus\{a\}\) and a stable set \(T_a\supseteq C\), namely the original \(P,N\) in type Y or \(N,P\) in type Z. They partition \((B\cup C)\setminus\{a\}\). We know:

1. \(a\) misses some \(d\in D_a\) and sees some \(t\in C\).
2. Every neighbor of \(a\) in \(B\) belongs to \(D_a\), by (3) or (4).
3. Every other candidate \(b\) belongs to \(D_a\), since \(b\) sees a vertex in \(C\subseteq T_a\).
4. For every \(d\in D_a\) and \(t\in T_a\) there exists a witness in \(A\) adjacent to \(t\) but not \(d\). These are precisely the same witness conditions as before, with the roles swapped in the complementary case.

Two candidates \(a,b\) cannot be adjacent. Otherwise take \(d\in D_a\) missed by \(a\). Since \(b\in D_a\), it sees \(d\); hence \(d\in D_b\) by 2, contradicting \(a\in D_b\). Three candidates are impossible, since two would have to lie in the third's clique. Thus the state receives at most two debts.

By (1) its charge is at least four: in type Y use that \(Q_{P'}\) is not a simplex, in type Z that \((Q_{N'})^\vee\) is not a simplex. This leaves at least one unit beyond the baseline of three. It suffices unless there are two candidates \(a,b\) and one, say \(a\), has \(|W_{A'\cup\{a\}}|=1\).

In that case 4 implies \(a\) is adjacent to **every** \(t\in C\) and misses **every** \(d\in D_a\). By 2, \(a\) is isolated in the induced local graph on \(B\). Also \(b\in D_a\), and no vertex of \(D_a\) other than \(b\) can exist: such a vertex would be adjacent to \(b\), hence in \(D_b\) by 2, contradicting isolation of \(a\in D_b\). If \(B\) has another vertex \(e\) besides \(a,b\), then \(e\in T_a\) and \(e\) misses \(b\) (otherwise \(e\in D_b\)). In fact \(B\) is then independent: \(B\setminus\{a,b\}\subseteq T_a\), with \(a,b\) isolated in \(B\). In type Y this gives \(Q_B=[0,1]^B\); in type Z the original graph on \(B\) is complete, so \((Q_B)^\vee=[0,1]^B\). For \(|B|\ge3\), this box has \(U=2^{|B|}-1\ge7\), enough for both debts.

It remains that \(B=\{a,b\}\) is independent. In the local graph the residual \(B\cup C\) is bipartite, and \(a,b\) have a common neighbor in \(C\) by 1 and the singleton-witness property. The relevant polytope on this residual, using its antiblocker in type Z, is exactly the stable-set polytope of this bipartite graph. For type Z this follows because a bipartite graph has stable-set polytope described by its clique inequalities, hence its antiblocker is the complementary stable-set polytope, and one applies involution. No global perfectness assumption is needed.

There are at least **five** compatible neighbors here. First use the three positive upper faces of the square on \(B\), lifted as in (1); each has at least one tight upper constraint supported on \(B\). Two further states arise by setting \(x_a,x_b\) respectively to \(1/3,2/3\) and to \(2/3,1/3\), and setting for every \(c\in C\)
\[
       x_c=1-\max\big(\{x_j:j\in B,\ cj\in E_{\rm local}\}\cup\{0\}\big).
\]
These satisfy all clique inequalities, are positive on \(B\), and every \(C\) coordinate is covered by a tight upper inequality. Thus they are compatible states: they avoid \(Y\) on \(B\) and \(Z\) on \(C\) in the local polarity, as required. The common neighbor distinguishes the two tight edge patterns; no tight upper inequality is supported on \(B\) alone. Dualize in type Z and lift the states to the full polytope. This gives charge at least five, leaving two units as needed.

Consequently at **each individual receiving state**, the total assigned debt is at most its charge minus three. At every receiving active set, sum this bound for its receivers and count the nonreceivers with their nonnegative charges. This pays every debt while keeping at least three units for the active set. Other nonsource active sets already have the required charge; the full active set keeps its additional unit and cannot be a receiver. Every source contributes two and is missing exactly the distributed unit. Hence \(D(Q)\ge 3(2^n-1)+1+2=3\cdot2^n\).

## 4. Conclusion

Every coordinate projection is the stable-set polytope of an induced graph. Sum the just-proved bound in the companion face-count transform, using its exact four-vertex counts \(64,72,72\) for \(P_4,C_4,2K_2\) and their baseline \(48\). This proves the theorem, including threshold equality by the characterization and converse in that companion.