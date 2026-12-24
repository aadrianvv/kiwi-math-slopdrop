# R240: Concise Littlewood–Richardson coefficients

**Role: SANITY-ONLY.** The [proof](../PROOF.md) is independent of these checks. The [checker](verify.py) uses only Python's standard library.

From the directory containing `PROOF.md` run with assertions enabled:

~~~sh
python3 -I -B -u checks/verify.py
~~~

Python 3.12.16 on Linux x86-64, exit code 0. Expected output:

~~~text
364 words checked cell by cell
Every integer 2 through 40 checked cell by cell
~~~

The script enumerates all words over $L,U,J$ of length at most five. It fills skew diagrams one cell at a time in reading order, enforcing content, the ballot test and the row and column conditions directly, without assuming a deficit state. Separately it uses the subtraction algorithm to prescribe each integer from 2 through 40 and checks the resulting coefficient. These finite examples do not establish an asymptotic estimate.

SHA-256 of `checks/verify.py`:

~~~text
15dfcbb5467162d0915b720d42c90efed291ee0bc762fca25ffd492365616014
~~~
