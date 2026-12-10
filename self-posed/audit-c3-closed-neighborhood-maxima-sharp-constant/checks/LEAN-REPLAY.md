# Audit C3 verification

For a finite connected simple graph of order at least two, let X count the vertices that attain the maximum in at least one closed neighborhood when vertex labels are independent and uniform on [0,1]. The theorem gives E[X]/|V| ≤ 81215/144144. Equality holds if and only if the graph is isomorphic to a cycle of length at least five with exactly three leaves attached to every cycle vertex. The five-cycle with its fifteen leaves attains the bound. This sharp result is a self-posed follow-up to Bogdanov’s earlier 3/4 bound.

## Replay

From the repository root, run the pinned Lean toolchain and the bundled exact integer verifier:

```sh
python3 -I self-posed/audit-c3-closed-neighborhood-maxima-sharp-constant/checks/verify.py
cd formalization
lake build KiwiLean.AuditC3
for file in KiwiLean/AuditC3*.lean; do
  lake env lean -j1 -DwarningAsError=true "$file" || exit 1
done
```

## Certificate boundary

The sole mathematical premise of `KiwiLean.AuditC3.sharp_ratio_iff` is `Certificate`. It asks for one rational degree-pair table satisfying both of the following finite checks. The witness is the common table in `data.json`, extended arbitrarily outside the indexed pairs. Its antisymmetric extension, threshold integrals and high-degree charges are defined in Lean.

- For degrees 2 through 8, `LowProfileCertificate` checks the exact rational integral at every sorted reduced profile and records the only possible equality type. The verifier covers 125,950 profiles. Its only tie is degree 5, three leaves, and neighbor degrees [5,5]. Lean proves that this reduced alphabet covers every actual neighbor list.
- For degrees 9 through 39, `MediumNumericCertificate` asks for a valid reference profile and a strictly positive integer margin at each of the 744 pairs (degree, leaf count). The verifier reads the reference multiplicities from the same file, constructs their geometric polynomials and computes these margins. Lean proves the tangent inequality, beta moment evaluation, enclosure from integer division, logarithm tail estimate, and both rounding directions. Lean also verifies the rolling coefficient recurrence, the reference polynomial degree and coefficient bounds, and extraction of the carry-free packed digits used for the integer dot products.

The high-degree inequality for every degree at least 40 and the two-vertex and star cases are kernel-checked. Lean defines the expectation as an integral on the product of unit intervals, proves ties have measure zero, and bounds the actual graph event by splitting reused comparisons. The global proof cancels the two oriented charges of each core edge. It proves that tight graphs must have a cycle core, and checks the exact overlap on each candidate: two tests of five comparisons use 8 distinct comparisons on triangles, 9 on squares, and 10 on longer cycles.

The external computation supplies the two finite predicates. The axiom output for the conditional headline is `[propext, Classical.choice, Quot.sound]`. No numerical integration or graph census enters the replay.
