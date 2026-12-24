# Exact replay for HALF

From this directory, run `python3 check-half.py` with SymPy installed, **without** optimization flags (it uses assertions). All polynomial coefficients belong to the rational field. No graph searches, numerical optimizations, or data files are used. The script verifies five log-comparison intervals and the 183 polynomial signs described in [HALF](HALF.md). It does not verify the derivation of the inequalities, the limiting argument, or the spectrum construction in [CUTOFF](CUTOFF.md).

The standalone verifier is [check-half.py](check-half.py).

Expected output:

```
5 log intervals and 183 positive certificates verified
```
