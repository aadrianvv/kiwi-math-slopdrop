# Sparse source row: weighted square-root fibres and two Parseval residuals

Numerical sufficient condition, not a closed Lean degree.

Let N=n!, C_q=N/z_q, x_q the source character, and y_q an irreducible target character. The ordinary correlation is O=Σ C_q x_q² y_q; the split twist obeys |T|²≤N·U, U=Σ_g x_{type(g²)}². Write r_q=(Σ_{p:p²=q} C_p)/C_q, the number of square roots of a fixed permutation of type q. Then U=Σ_q r_q C_q x_q². For any set H of evaluated source types,

    U ≤ Σ_{q∈H} r_q C_q x_q² + max_{q∉H} r_q (N−Σ_{q∈H} C_q x_q²).

This is just source row Parseval, and needs no nonselected source character. We compute fibre counts exactly from cycle types and evaluate 12 source types with largest root count.

For the ordinary sum, select an even-class prefix A in descending centralizer size; self-conjugacy makes the source zero on odd classes. If X=N−Σ_A C_q x_q² and Y=N−Σ_A C_q y_q², every omitted even type has |y_q|≤floor(sqrt(Y·max_{q∉A}z_q/N)). Thus

    O ≥ Σ_A C_q x_q² y_q − X floor(sqrt(Y·max_{q∉A}z_q/N)).

Positivity of this lower bound and its square exceeding N·U_upper imply both split multiplicities are positive. Everything in the script is exact integer arithmetic.

| Degree | Residual superset | Sparse sufficient pass | Unresolved | Largest prefix among pass | Full-row fast pass |
|---|---:|---:|---:|---:|---:|
|37|4283|3972|311|500|3972|
|39|8749|8307|442|500|8309|
|41|5877|5575|302|500|5575|
|43|10638|10116|522|500|10121|

Degree 37's diagnostic evaluated up to 1000 classes, but no successful certificate uses more than 500. Degrees 39, 41 and 43 use a hard cap of 500. In total 27,970 of 29,547 residual targets pass this sparse test (94.66%); the earlier full-source-row fast tests pass just seven more. For degree 37, 580 rows finish by 10 classes, 1424 more by 20 and 1315 more by 50; degree 39 has 1667, 3000 and 2354 at those cutoffs. The previous full-row tests already handled the unresolved rows numerically. These new certificates avoid an entire source character table for the overwhelming majority of residual targets; they are not yet a native Lean multiplicity proof.

Reproduce from repository root:

```sh
python formalization/optional/s0047-finite-work/sparse-source-envelope.py 37 formalization sparse37.json 1000
python formalization/optional/s0047-finite-work/sparse-source-envelope.py 39 formalization sparse39.json 500
python formalization/optional/s0047-finite-work/sparse-source-envelope.py 41 formalization sparse41.json 500
python formalization/optional/s0047-finite-work/sparse-source-envelope.py 43 formalization sparse43.json 500
```

The square-root fibre inequality was independently proposed and tested by the degree-27 worker; the two-sided Parseval ordinary bound and aggregate degree-37/39 checks are a complementary verification route.
