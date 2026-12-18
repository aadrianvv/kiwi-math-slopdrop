# The unlabelled Cameron law

Fix \(d\ge3\) and a finite abstract group \(\Gamma\). Let \(U_{n,d}\) be uniform on **unlabelled** simple \(d\)-regular graphs on \(n\) vertices, with \(dn\) even. Then both \(\Pr(\operatorname{Aut}(U_{n,d})\cong\Gamma)\) and \(\Pr(\Gamma\hookrightarrow\operatorname{Aut}(U_{n,d}))\) are asymptotic to positive rational constants times integer powers of \(n^{-1}\). Their exponents are exactly those for the uniform labelled graph, while their constants are the main theorem's finite template sums with each weight \(w(T)\) replaced by
\[
 \widetilde w(T)=|J(T)|\,w(T).
\]
Consequently the corresponding conditional limit exists and is rational. This is a same-proof extension of the fixed-degree model in [Cameron BCC17.13 / DM355](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf#page=44). Ordinary asymptotic rigidity in the unlabelled model is classical, e.g. [McKay–Wormald 1984, Corollary 3.10](https://users.cecs.anu.edu.au/~bdm/papers/AutomSpecDeg.pdf); the additional content is the exact weights and powers for rare abstract group events. The model here includes disconnected graphs, just as in the labelled theorem.

**Proof.** Use the closed marked support templates, excess \(a(T)\), rational weights \(w(T)\), and finite groups \(J(T)\) of the [accompanying labelled theorem](cameron-random-regular-automorphism-group-rational-limits.md). Each unlabelled type \(g\) has \(n!/|\operatorname{Aut}(g)|\) distinct labellings. For any isomorphism-invariant event \(E\), the change from the uniform labelled law \(P_L\) to the uniform unlabelled law is therefore
\[
 P_U(E)=\frac{\mathbb E_L[|\operatorname{Aut}(G)|\mathbf 1_E]}{\mathbb E_L|\operatorname{Aut}(G)|}.
\]
On the event that the canonical actual support template is \(T\), its full group is \(J(T)\) exactly, so its numerator weight is \((|J(T)| w(T)+o(1))n^{-a(T)}\) by the labelled theorem.

There is no loss from high-support reweighting. In §1 of the labelled theorem, (1) comes from summing the indicators of individual permutations (and incident graphs); it bounds the **expected number** of automorphisms moving exactly \(a\) vertices by \((C_d n^{-(d-2)/4})^a\). This also gives \(\mathbb E_L|\operatorname{Aut}(G)|=1+o(1)\). In a finite automorphism group with total moved support of size \(u\), the mean number moved by a uniform group element is at least \(u/2\). At least a third of the elements must then move more than \(u/4\), since otherwise the mean would be less than \(u/2\) (use the upper bounds \(u\) and \(u/4\) on the two events). It follows that
\[
 \mathbb E_L[|\operatorname{Aut}(G)|\,\mathbf1_{\{u>L\}}]
 \le 3\sum_{a>L/4}\mathbb E_L\#\{\text{automorphisms moving exactly }a\},
\]
which is \(O(n^{-M})\) for any prescribed \(M\) by taking a sufficiently large fixed \(L\). Sum over the remaining finitely many templates exactly as in §3 of the labelled theorem. The new weights are positive, so neither minimum excess changes.