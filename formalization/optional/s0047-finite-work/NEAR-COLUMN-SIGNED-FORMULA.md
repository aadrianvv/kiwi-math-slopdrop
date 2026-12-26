# Exact signed Specht multiplicities within six boxes of the sign column

**Scope.** This is a paper derivation and a reproducible exact-integer audit, not a native Lean degree closure. In each of the 39 prescribed degrees \(26\le n\le64\), both physical split multiplicities are positive for every target with exactly 4, 5 or 6 boxes off its first column. There are \(5+7+11=23\) such partitions per degree, hence 897 degree/target pairs. The smallest certified value of ordinary multiplicity minus an absolute, sign-free twist bound is **190**. This says nothing by itself about all the other targets. No new ranked entry, independent mathematical discovery or novelty priority is claimed.

The boundary was conspicuous in a selective-character experiment: all seven degree-37 certificates which still needed the entire even source row concerned targets four or five boxes off the first column. The calculation below avoids *both* full degree-\(n\) character rows. It is not tied to \(n=37\), nor to the sparse-character estimate.

## 1. A small Young-subgroup test

Write \(S^\alpha\) for the complex Specht indexed by \(\alpha\), \(\chi_\alpha\) for its character, and \(\alpha'\) for the transpose. Fix a source \(\lambda\vdash n\), a target \(\mu=(n-k,\tau)'\), \(\tau\vdash k\), \(n\ge 2k\). Set
\[
 O_\mu=\langle\chi_\lambda^2,\chi_\mu\rangle,\qquad
 T_\mu=\langle\psi^2\chi_\lambda,\chi_\mu\rangle,\qquad
 (\psi^2 f)(g)=f(g^2).
\]
The two required dimensions, in order symmetric then alternating, are \((O_\mu+T_\mu)/2\) and \((O_\mu-T_\mu)/2\). All pairings below are normalized character inner products. Symmetric-group characters are real and invariant under inversion.

For \(m\le k\), \(\eta\vdash m\), define
\[
 B_{m,\eta}=\mathrm{Ind}_{S_{n-m}\times S_m}^{S_n}(\mathrm{sgn}_{n-m}\boxtimes\chi_\eta),
 \qquad c_{\beta,\delta}=c^\lambda_{\beta,\delta}
 \quad(\beta\vdash n-m,\ \delta\vdash m).
\]
Only \(\beta\subseteq\lambda\) needs to be considered. Let
\(g_{\delta,\epsilon,\eta}=\langle\chi_\delta\chi_\epsilon,\chi_\eta\rangle_{S_m}\) and
\(a_{\delta,\eta}=\langle\psi^2\chi_\delta,\chi_\eta\rangle_{S_m}\). Then the exact block contributions are
\[
 O(B_{m,\eta})
 =\sum_{\beta,\delta,\epsilon}c_{\beta,\delta}c_{\beta',\epsilon}
       g_{\delta,\epsilon,\eta},\qquad
 T(B_{m,\eta})
 =\sum_{\beta=\beta',\delta}
 (-1)^{(|\beta|-d(\beta))/2}c_{\beta,\delta}a_{\delta,\eta},
\]
where \(d(\beta)\) is the Durfee size; an absent \(\beta'\) contributes zero.

**Proof.** Restrict \(\chi_\lambda\) to the genuine Young subgroup. Littlewood–Richardson gives \(\sum c_{\beta,\delta}\chi_\beta\boxtimes\chi_\delta\). For the ordinary square, multiply this sum by itself and apply Frobenius reciprocity. Pairing \(\chi_\beta\chi_\gamma\) with the sign character gives \(\mathbf1_{\gamma=\beta'}\) by sign twisting and orthogonality. For the twist, restriction and \(\psi^2\) commute, \(\psi^2\) is additive on characters, and \((u,v)^2=(u^2,v^2)\). The large factor is the sign-twisted Frobenius–Schur indicator. It vanishes unless \(\beta=\beta'\); for a self-conjugate Specht it equals the displayed sign, since the sign line occurs in precisely the corresponding symmetric or alternating square. This also handles the empty partition with sign \(+1\).

Consequently
\[
 |T(B_{m,\eta})|\le B^*_{m,\eta}
 :=\sum_{\beta=\beta',\delta}c_{\beta,\delta}|a_{\delta,\eta}|.
\]
For a *positivity* certificate, one only needs the vanishing for non-self-conjugate shapes and norm at most one for the other indicators. No exact Frobenius–Schur sign is needed in this bound.

## 2. First inversion: the Schur creation identity

The Jacobi–Trudi/Bernstein creation formula
\(s_{(a,\tau)}=\sum_{i\ge0}(-1)^i h_{a+i} e_i^\perp s_\tau\) follows by expansion along the first row of the Jacobi–Trudi determinant (equivalently the Bernstein vertex operator). The adjoint Pieri rule deletes a vertical \(i\)-strip. Apply the sign involution to the whole identity and use the Frobenius characteristic to obtain
\[
 \chi_\mu=\sum_{m=0}^k(-1)^{k-m}
 \sum_{\substack{\kappa\vdash m\\\tau/\kappa\text{ vertical strip}}} B_{m,\kappa'} .
\]
Thus \(O_\mu\) and \(T_\mu\) are the corresponding signed sums of the quantities in §1. A sign-free bill is
\(B_\mu=\sum_{m,\kappa}B^*_{m,\kappa'}\), with no alternating signs. Whenever \(O_\mu>B_\mu\), both physical multiplicities are strictly positive. The 897 audited cells all satisfy this stronger test.

## 3. Second inversion: unitriangular Pieri only

No creation-operator formalization is needed for an eventual Lean port. For each \(\kappa\vdash m\) apply horizontal Pieri to \(h_{n-m}s_\kappa\), then transpose all resulting targets. Since \(n\ge2m\), this gives exactly
\[
 B_{m,\kappa'}=\chi_{(n-m,\kappa)'}+
 \sum_{\substack{|\sigma|<m\\ \kappa_i\ge\sigma_i\ge\kappa_{i+1}\ \forall i}}
 \chi_{(n-|\sigma|,\sigma)'} .
\]
Indeed horizontal-strip interlacing says that an output row list has form \((n-|\sigma|,\sigma)\), with \(n-|\sigma|\ge\kappa_1\) automatic and precisely the inequalities printed. The only possible output of depth \(m\) is \(\sigma=\kappa\), with coefficient one. This is a unitriangular system by depth, so subtract the previously computed lower layers, independently for \(O\) and \(T\). The audit checks this recurrence against the first inversion on every one of the 897 targets. Depths 0–3 are included internally in this recursion; they are not counted as new 897 entries.

## 4. Small arithmetic, independent tests and reproduction

An original degree-\(n\) target or source class table is unnecessary. To compute all LR numbers at a given \(m\), apply rim-hook removals of the parts of each small cycle type \(d\vdash m\) to \(\lambda\). The coefficient at remaining shape \(\beta\) is the skew character \(\chi^{\lambda/\beta}(d)\) by Murnaghan–Nakayama. Take its \(S_m\) character inner product with \(\chi_\delta\). This is \(c^\lambda_{\beta,\delta}\). All remaining Kronecker or Adams pairings are original \(S_m\) sums with \(m\le6\). The small solver checks integrality and nonnegativity of the LR counts, and integrality of all physical ranks. For scale: at \(m=6\) only **232** and **287** source subshapes occur in degrees 37 and 39; their full symmetric groups have 21,637 and 31,185 conjugacy classes, respectively.

Reproduce from the repository root, with the three companion files next to each other:
```
python3 formalization/optional/s0047-finite-work/audit-near-column.py \
  formalization \
  formalization/optional/s0047-finite-work/near-column-full-spectrum-checks.json \
  /tmp/near-column-26-64.json
```

The expected JSON contains all 46 available comparisons against independently enumerated **full** \(S_{37}\) and \(S_{39}\) character sums (all 23 targets at depths 4–6 in each degree), not results generated by the small solver. Their exact symmetric and exterior multiplicities both agree. For a single degree, e.g. run
`python3 formalization/optional/s0047-finite-work/near-column-lr.py 37 6 formalization /tmp/near-column37.json`.
The full-spectrum calculations can also be regenerated using the separate `diagnostic-selective-finite-residual.py` for the two indicated degrees.

## 5. Native boundary

Relevant existing canonical files under `formalization/KiwiLean/S0047/` are:

- `CriticalHookLRBlock.block_character_lr` (actual arbitrary-source two-block character expansion), `CriticalHookLRRestricted.lr_cast_blocks` (size transport and the OAI actual-Specht adapter).
- `CriticalHookPieriFrobenius.finite_block_pieri` (actual finite-group horizontal Pieri), and `FiniteThirdMixedPieri` for the sign-twist orientation in degree-three tests.
- `CriticalHookIndicators.indicator_norm_le` and `indicator_vanish` for the sign-free cap, and `SignMultiplicityLocation.self_conjugate_sign_location` for the exact indicator sign.
- The true normalized signed-rank class formula in `SignedSpecht` / `RowMultiplicity`.

These are reference **module names**, not uniform Lean namespace prefixes. The missing general binding is the small-block expression and unitriangular recursion at arbitrary finite sources, equality of the sparse LR inventory to the native coefficients (or native finite LR-table receipts instead), and its finite all-degree certificate. The independent small calculation is **not** by itself a Lean theorem and makes no claim to a full S0047 badge.

