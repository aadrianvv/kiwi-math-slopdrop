# R253: chromatic and Tutte equivalence replay

**Role: SANITY-ONLY.** Neither finite test enters the [proof](../PROOF.md). Both scripts use Python's standard library. Run with assertions enabled from the directory containing `PROOF.md`. Recorded with Python 3.12.16 on Linux x86-64. Both exit codes were 0.

## Part I: [chromatic graph counts](verify.py)

~~~sh
python3 -I -B -u checks/verify.py
~~~

Expected output:

~~~text
n=1, clauses=[], order=25, signed=0
n=1, clauses=[(1,)], order=31, signed=-1
n=1, clauses=[(-1,)], order=31, signed=1
n=1, clauses=[(1,), (-1,)], order=37, signed=0
n=1, clauses=[(1, -1)], order=31, signed=0
n=2, clauses=[(1, 2)], order=53, signed=-1
n=2, clauses=[(-1, -2)], order=53, signed=1
n=2, clauses=[(1, 2), (-1, -2)], order=59, signed=0
n=2, clauses=[(1,), (2,)], order=59, signed=-1
n=3, clauses=[(-1, 2, 3)], order=75, signed=1
Checks passed: 40
~~~

The script constructs both graphs, fixes the seven anchors to distinct prescribed colors and eliminates the remaining vertex variables one at a time. It compares the resulting difference against the signed Boolean count times the predicted factor, at each of 7, 8, 9 and 10 colors. The anchor falling factorial cancels because it multiplies both counts.

SHA-256 of `checks/verify.py`:

~~~text
23dd40bb1824fae0ef3e50d70c11f51aa51bb68d59df67772e2fd2667a51e80a
~~~

## Part II: [star transfers and traces](verify_tutte.py)

~~~sh
python3 -I -B -u checks/verify_tutte.py
~~~

Expected output:

~~~text
Local ordered-pair entries visited: 225140
Full ordered-pair cyclic transfer checks: 18
~~~

The second script sums the star-center colors directly. It visits ordered pairs at 3 through 6 colors for five integer edge parameters and tests the support implication and the amplitude in its specified orientation. It also multiplies the full ordered-pair matrices for short cycles at 8, 9 and 10 colors, including equal controls and positive, negative and zero trace differences. It does not enumerate the full padded Boolean reduction.

SHA-256 of `checks/verify_tutte.py`:

~~~text
bf7b903656ab6b4a71cc122e011b7c6744e7f38c8b779e3595221776a5a75d62
~~~
