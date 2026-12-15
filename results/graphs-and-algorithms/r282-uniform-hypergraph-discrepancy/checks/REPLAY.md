# R282: denominator and discrepancy replay

**Role: SANITY-ONLY.** The [proof](../PROOF.md) is independent of this finite check. The [checker](verify.py) uses only Python's standard library.

From the directory containing `PROOF.md` run with assertions enabled:

~~~sh
python3 -I -B -u checks/verify.py
~~~

Python 3.12.16 on Linux x86-64, exit code 0. Expected output:

~~~text
z=-71663616, order=248, determinant=10000000000000000000000000000000000000000013, exact denominator=10000000000000000000000000000000000000000013
z=71663616, order=252, determinant=8727963568087712425891397479476727340041449, exact denominator=8727963568087712425891397479476727340041449
small snd tests: 447 even quotients, 504 odd quotients
~~~

The two large runs build literal binary power systems with Walsh block size 16 and conference order 4. They use opposite radix signs with the same conference sign. The script computes a determinant and a column of the adjugate by fraction-free elimination, then checks the solution and denominator after complementing columns. For each large system it tests six filler intervals. A certificate from the transposed solve rules out multiples of the denominator across each entire interval of red counts.

The 951 smaller cases use the accumulator alone with the denominator equal to the actual smallest nondivisor of half the uniformity. They also check each filler count individually. The large cases test the modular obstruction without requiring this smallest-nondivisor condition. These examples do not test the asymptotic costs or the lower packing argument.

SHA-256 of `checks/verify.py`:

~~~text
13f4db63741f4115c3c53a4389655f4ca5505ddea7cc618146a4802c380b75a1
~~~
