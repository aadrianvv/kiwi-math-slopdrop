# R254: bipartite transfer replay

**Role: SANITY-ONLY.** The [proof](../PROOF.md) is independent of this finite check. The [checker](verify.py) uses only Python's standard library.

From the directory containing `PROOF.md` run with assertions enabled:

~~~sh
python3 -I -B -u checks/verify.py
~~~

Python 3.12.16 on Linux x86-64, exit code 0. Expected output:

~~~text
N=54, states=226, discrepancy=16 x^7
N=54, states=242, discrepancy=0 x^7
N=54, states=254, discrepancy=-16 x^7
N=54, states=242, discrepancy=0 x^7
N=54, states=240, discrepancy=0 x^7
N=54, states=242, discrepancy=0 x^7
N=54, states=254, discrepancy=-16 x^7
N=54, states=242, discrepancy=0 x^7
N=54, states=226, discrepancy=16 x^7
N=188, states=2838, general transfer identity
N=188, states=2964, general transfer identity
N=188, states=2908, general transfer identity
N=188, states=2908, general transfer identity
N=332, states=29302, discrepancy=256 x^12
N=332, states=29302, discrepancy=-256 x^12
N=332, states=29966, discrepancy=0 x^12
N=476, states=125075, discrepancy=2048 x^16
Checks passed: 17
~~~

The script reconstructs the graph from the linear forms by decoding the label from each ordered symbol pair. It counts left subsets using only right-neighborhood masks. Once a right vertex has no unprocessed neighbors, only the number of such vertices already forbidden matters. The packed left-cardinality counts use a radix greater than the number of left subsets. Each available right vertex then contributes a factor of one plus the variable. The final radix exceeds the number of all vertex subsets.

The 17 graph polynomials are compared with the three-class trace plus the signed correction. Cases with neither or both literal vertices selected can affect the general identity when the individual square factors are absent. The script does not test the Boolean circuit conversion or the facet correspondence, which are proved directly.

SHA-256 of `checks/verify.py`:

~~~text
3b233d5866c3f771f136021bec64a2b978128afb87f3026cdd24621d1c6b171c
~~~
