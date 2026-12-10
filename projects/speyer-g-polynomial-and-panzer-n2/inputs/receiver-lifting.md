# Universal interiority in penultimate receiver lifting

This lemma uses the [top-cell description for specialization](specialization.md).

Suppose M is connected and F is a nonempty proper flat. Let H be obtained by adjoining some but not all connected components of M/F to F; suppose at least one component is adjoined. Put B=E−H, N=M|H. Use the full-loss Higgs cut against B on H. Then F spans the mark p, and the single-element specialization subdivisions on (N|F)^+ and N^+ share this cut on F. every top contributing local cell is of the form S|(G+p)⊕R_F. Lift it by appending all the components of N/F unchanged.

The lifted cell is interior: take a union W of its exterior components and write it as J∪C, with J a union of old exterior components and C a union of included terminal components. If C is empty use the old strict rank test. If J and C are both nonempty, use

```math
r_N(J\cup C) \ge r_N(J)+r_{N/F}(C) > r_{R_F}(J)+r_{N/F}(C),
```

where the first inequality follows from submodularity since $`J\subseteq F`$ (giving $`r_N(J\cup C)-r_N(J)\ge r_N(F\cup C)-r_N(F)=r_{N/F}(C)`$) and the strict second inequality is the old strict rank test.
If J is empty, the strict inequality r_N(C)>r_(N/F)(C) follows because C is a nonempty union of components of M/F; rank equality would disconnect M. Unions containing the marked factor are handled by freeness in the ambient N^+. The face description in the specialization theorem realizes the lift by imposing the extra equality at F.
