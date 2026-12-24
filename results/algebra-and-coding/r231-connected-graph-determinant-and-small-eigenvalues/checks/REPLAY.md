# R231: replay for connected graph determinants

**Role: SANITY-ONLY.** The [proof](../PROOF.md) is independent of these
finite checks. The [script](verify.py) uses only Python's standard library.

From the directory containing `PROOF.md` run with assertions enabled:

~~~sh
python3 -I -B -u checks/verify.py
~~~

Python 3.12.16 on Linux x86-64, exit code 0. The six exact determinants
can take tens of minutes on a slow machine. Expected output:

~~~text
order=4141, edges before digits=26044, main pairs=256, helper pairs=1814, Z bits=422
  determinant checked: 2
  inverse diagonal verified via independent cofactor (842 bits)
  determinant checked: -113
order=4144, edges before digits=26046, main pairs=256, helper pairs=1815, Z bits=422
  determinant checked: 1
  inverse diagonal verified via independent cofactor (844 bits)
  determinant checked: 843 bits
~~~

The parameters $s=4$, $d=2$, $p=3$ give $a=64$, $z=-96$,
$Z=96^{64}$. The script checks the color square, the Walsh signs and
every equation for the first kernel vector. It constructs the physical
edge sets, testing for loops and repeated edges before any deliberate
diagonal adjustment.

For the determinant computation, the script eliminates helper pairs
by exact Schur complements of blocks with determinant $-1$ and applies
integer Bareiss elimination to the remaining physical matrix. It does
not transform the main vertex pairs to the proof's basis or compute
the determinant via the kernel formula. The tests include:

* Odd order: determinant $2$, inverse diagonal $Z^2/2$, and a separate
  symmetric binary example with one loop and determinant $-113$.
* Even order: determinant $1$, inverse diagonal $2Z^2$, and a separate
  graph with a large negative determinant $-4\lfloor Z^2/7\rfloor$.
* Each inverse diagonal is checked by adding one to that diagonal
  entry of the original matrix, recomputing the determinant, and
  dividing the difference by the previous determinant.

This samples the matrix construction **before** connecting components.
It does not test the analytic connectivity step, every residue choice,
both prime classes, or the asymptotic estimates.

SHA-256 of `checks/verify.py`:

~~~text
5ca7d6dea6617decacbd85da5b9101f4e3c47d4bf60d6eada911404f77ffd89f
~~~
