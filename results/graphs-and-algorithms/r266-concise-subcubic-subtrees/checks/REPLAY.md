# R266: inverse subtree count replay

**Role: MIXED.** The [checker](verify.py) requires Python 3.10 or later, no external data or packages. The [proof](../PROOF.md) uses the finite base and exception tests. The forward cross-check and witness examples are supplementary.

From the directory containing `PROOF.md` run with assertions enabled:

~~~sh
python3 -I -B -u checks/verify.py
~~~

Python 3.12.16 on Linux x86-64, exit code 0. Expected output:

~~~text
Forward states (spines including start; rooted trees): 2454025 5198
Caterpillar and subcubic tree exceptions: 61 45
Interval, construction through 20000, and two large counts passed.
~~~

The bit sets test every avoiding count in the base interval at root count 186 and compare the exact missing totals below 3659 with the literal list. Avoiding counts above 4226 cannot affect either test. The binary-child test generates all unordered factorizations of every root count up to 236, discarding totals above 236, then compares with the second literal list. These checks are theorem-critical.

The forward pass uses total count as its ordering instead, extending every smaller state and allowing all pairs of children. It stops at total 4412 on spines and 236 on rooted trees. Example constructions include every admitted count through 20,000 and two larger integers; the script uses a weaker bit-length bound for those examples than the logarithmic inequality proved in the text.

SHA-256 of `checks/verify.py`:

~~~text
c964b568e78c7042be31041eb4c5771b2ca6d9c01bad5388b430f74f732a3986
~~~
