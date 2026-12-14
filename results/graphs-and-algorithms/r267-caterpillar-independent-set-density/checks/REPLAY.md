# R267: caterpillar density replay

**Role: SANITY-ONLY.** The [checker](verify.py) requires Python 3.10 or later, no external data or packages. The [proof](../PROOF.md) uses only the displayed algebraic inequalities, not the finite enumeration.

From the directory containing `PROOF.md` run with assertions enabled:

~~~sh
python3 -I -B -u checks/verify.py
~~~

Python 3.12.16 on Linux x86-64, exit code 0. Expected output:

~~~text
Four exact numerator identities and interval signs verified.
Verified 65535 spine words; 1023 by independent subset enumeration.
~~~

After clearing the three displayed linear factors each numerator has degree at most two. Three distinct exact rational evaluations therefore check each polynomial identity. Concavity and the endpoint checks, or positive coefficients, suffice for the signs. The script also tests the transfer model, valuation and contraction on every word of length at most 15, with direct independent-set enumeration for lengths at most 9.

SHA-256 of `checks/verify.py`:

~~~text
70330ec9ad6028f8bf00d58749c11d9e3d934951676dc2f70b41a7c78dd2ac2f
~~~
