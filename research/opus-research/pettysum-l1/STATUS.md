# STATUS (AI-generated research draft, not peer reviewed)

Goal: every l_1-sum E^{a_1} + ... + E^{a_k} contains a_1+...+a_k+1 equidistant points. Verdict: PARTIAL (updated 22 Dec 2026, 23:20 UTC).

Method: points = finite abelian group G; coordinate j = symmetric set S_j of characters, |S_j| = a_j, positive weights v.
"All distances 1" <=> sum_j f_j(m) = 1 for all m != 0, f_j = beta v_j + (nonneg. higher terms). Brouwer/complementarity gives v >= 0 with
sum f_j(m) >= 1 where v_m = 0; and f_j(m) <= (1-p/2) there. So k(1-p/2) <= 1 is enough, for ANY partition of the characters.

Results found (being written up in PROOF.md):
1. k = 2: all a, b and ALL 1 <= p <= infinity (short proof by hand; new proof of Karasev's case p = 1; closes (p_0,2)).
2. any k, 2-2/k <= p < 2, at most two odd a_j.
3. fixed k, at most two odd a_j, any 1 <= p < 2: all but finitely many tuples (random partition). k = 3: all but finitely many triples, no parity condition.
4. any c > 0: all but finitely many tuples with min a_j >= c d (no parity condition; perturbation of the group solution).
Open: explicit bounds in 3, 4; many small odd a_j.
