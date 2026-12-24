# R239: Concise numbers of labeled graph realizations

**Role: SANITY-ONLY.** The [proof](../PROOF.md) is independent of these checks. The [checker](verify.py) uses only Python's standard library.

From the directory containing `PROOF.md` run with assertions enabled:

~~~sh
python3 -I -B -u checks/verify.py
~~~

Python 3.12.16 on Linux x86-64, exit code 0. Expected output:

~~~text
304 words checked by independent labeled enumeration.
~~~

The script enumerates all words over $L,U,J$ of length at most seven giving at most eleven vertices. For each word it counts matrices by choosing the labeled support of one row at a time and graphs by choosing all labeled neighbors of one vertex at a time. The remaining degree lists can be sorted for memoization; choices among equal-degree labels still count separately. Neither count uses the interval tiling recurrence. These finite examples do not establish an asymptotic estimate.

SHA-256 of `checks/verify.py`:

~~~text
0211dac3086b0d66bcbc4cdc44293d5b06a09bb5803a2e7ca868d7368747dc2c
~~~
