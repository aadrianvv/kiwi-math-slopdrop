# R314: polynomial threshold interpolation checks

**Role: SANITY-ONLY.** These two Python scripts use only the standard library and test the [growing-degree proof](../PROOF.md) and the [fixed-degree proof](../FIXED-DEGREE.md), respectively. Neither computation is required for a theorem. The two proofs for increased degree do not rely on a script.

From the directory containing `PROOF.md` run, with assertions enabled:

~~~sh
python3 -I -B -u checks/verify-threshold-weights.py
python3 -I -B -u checks/verify-fixed-degree-threshold.py
~~~

Python 3.12.16 on Linux x86-64; both commands exit with code 0. Combined standard output in the above order:

~~~text
full 15 3 576 rows; absolute inverse witness 2
full 16 3 697 rows; absolute inverse witness 4
full 17 4 3214 rows; absolute inverse witness 32
full 18 4 4048 rows; absolute inverse witness 512
full 19 5 16664 rows; absolute inverse witness 524288
{'dense': 16369, 'vertices': 32738, 'active rows': 114401, 'ordinary': 16278, 'DO': 8112, 'DD': 8178, 'OO': 8166, 'OD': 8100}
threshold 2 data 384 connectors 134 aux 17 active rows 518 floor log2 data witness 22 {'steps': 19, 'strict gains': 10, 'nonzero previous contribution': 387, 'omitted connector': 1}
box 2 data 1024 connectors 582 aux 25 active rows 1606 floor log2 data witness 203 {'steps': 94, 'strict gains': 77}
box 3 data 4096 connectors 1278 aux 11 active rows 5374 floor log2 data witness 86 {'steps': 53, 'strict gains': 38}
~~~

The [Gray-path check](verify-threshold-weights.py) filters the reflected order on the entire cube and compares the predicted support of each active row with literal subset containment. It examines every nontrivial weight on 2 through 14 data bits. In five full systems it constructs the inactive block, checks triangularity, computes the appropriate inverse row, and evaluates both interpolants on the full Boolean cube.

The [fixed-degree check](verify-fixed-degree-threshold.py) computes Walsh coefficients from binary indicators, tests pivots and amplification, and verifies every active equation in the original Boolean coordinates, including possible contributions from later products. It uses exact fractions. Its auxiliary pool is enlarged as needed for these finite examples; it does not test the asymptotic capacity estimate.

SHA-256:

~~~text
8a7e0bec8671487498c5e9bcd6baff2cccb9af08f0970c84c58a1a74333280c5  checks/verify-threshold-weights.py
09add86a97360a8c759f52d441d5d3785321372ba4f881578bee9fd96421c95f  checks/verify-fixed-degree-threshold.py
~~~
