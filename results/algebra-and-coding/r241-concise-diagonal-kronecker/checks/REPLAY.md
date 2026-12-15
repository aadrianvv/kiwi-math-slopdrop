# R241: diagonal Kronecker replay

**Role: MIXED.** The seven small sector evaluations in [§3](../PROOF.md) are theorem-critical. Recomputing them by a second method, as well as the graph and residue checks, is supplementary. The [checker](verify.py) uses only Python's standard library, takes no arguments, and requires no downloaded data.

From the directory containing `PROOF.md` run with assertions enabled:

~~~sh
python3 -I -B -u checks/verify.py
~~~

Python 3.12.16 on Linux x86-64, exit code 0. Expected output:

~~~text
checked 1 (2,) 1 1
checked 2 (3, 1) 2 5
checked 3 (4, 1, 1) 3 10
checked 3 (4, 2) 1 4
checked 3 (3, 3) 1 2
checked 8 (8, 4, 1, 1, 1, 1) 5 68
checked 10 (9, 5, 1, 1, 1, 1, 1, 1) 5 162
checked K3,3, prisms t=2..6 and all residues
~~~

## Finite calculation

Each printed row reports $b,L,B,D$. The seven inputs and expected outputs are literal integers and tuples at the start of the script. The proof only requires the $B$ values and the $D$ values of sectors used in pairs.

* Enumerate each partition of $b$ and of $b-1$ by decreasing upper bounds on each next part. This includes the empty partition at size zero. The largest $b$ is 10; the largest list has 42 elements.
* For the entries of $T$ and both rectangular versions of $U$, transpose the **first** input partition. For $U$ sum over every removable corner of $L$, selected by a strict drop to the next part, with a final zero understood.
* The tableau recursion fills the skew shape top to bottom and within each row from right to left. Each step chooses every label allowed by the upper and right neighbors, remaining content and the ballot condition. No weighting or random sampling is used. The recursion visits each valid tableau once.
* In the cyclic sum for $B$ all three input partitions have size $b$. For $D$ the first two have size $b$ and the third has size $b-1$, with $U$ for the factors crossing this boundary. Every term is included, even when two or three input partitions coincide.

## Independent checks

The second evaluation of all matrix entries uses the character inner product. For $T(\alpha,\beta)$ restrict $[L]$ to the two symmetric groups and pair with $[\alpha]\otimes\mathrm{sgn}$ on the first and $[\beta]$ on the second. For $U$, include a further trivial one-point factor, adding a fixed point to each combined cycle type. Characters are computed by Murnaghan–Nakayama, summing over all connected border-strip removals with no $2\times2$ block. The denominator is $|\alpha|!\,|\beta|!$; divisibility is checked. This method uses neither LR tableaux nor corner deletion. When $b\le3$ the checker additionally computes the final isolated-sector diagonal Kronecker coefficient by a cubic character sum.

For $K_{3,3}$ and the prisms with $2\le t\le6$, the script builds explicit labels by tree elimination, checks every unordered triple with repetitions against the desired stars, then counts labeled proper edge colorings recursively. It also checks all residues modulo 60 needed in (3). These examples do not replace the uniform cut, generic-label or size arguments.

SHA-256 of `checks/verify.py`:

~~~text
41dc3f2ee0db334e30ff96b78b4e5e1230310beb9e99fe01d0314ed4fb2ebcd0
~~~
