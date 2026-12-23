"""Exploratory floating-point checks of three identities in arXiv:2612.23661 (Tao-Zou).
Not a verification of the paper.  Run: python check_constants.py"""
import numpy as np
from mpmath import mp, quad, quadosc, sin, cos, log, pi, inf, mpf
mp.dps = 20
# (3.27): int_0^inf (sin u + sin 2u - sin 3u)/u^2 du = 3 log 3 - 2 log 2
F = lambda u: (sin(u)+sin(2*u)-sin(3*u))/u**2
v = quad(F, [mpf(10)**-8, 1, 3, 6]) + quadosc(F, [6, inf], period=2*pi)
print("(3.27)", v, 3*log(3)-2*log(2))
# Lemma 3.3: int_0^inf (sin r - sin(2r)/2)/r^2 dr = log 2
G = lambda u: (sin(u)-sin(2*u)/2)/u**2
v = quad(G, [mpf(10)**-8, 1, 3, 6]) + quadosc(G, [6, inf], period=2*pi)
print("(3.10)", v, log(2))
# Lemma 3.3 cubic mean: <(W(z+u)-W(z))^3> = 3(sin u - sin(2u)/2), W = sin + sin 2.
z = 2*np.pi*np.arange(256)/256; W = lambda x: np.sin(x)+np.sin(2*x)
err = max(abs(np.mean((W(z+u)-W(z))**3)-3*(np.sin(u)-np.sin(2*u)/2)) for u in np.linspace(0, 7, 50))
print("cubic mean, max error", err)
# Section 5 mechanism: K skew-adjoint on Z_Q  =>  Re(FFT(d) conj FFT(K*d)) = 0.
rng = np.random.default_rng(0); Q = 101
K = rng.normal(size=Q)+1j*rng.normal(size=Q); K = K-np.conj(K[(-np.arange(Q)) % Q])
d = rng.normal(size=Q)+1j*rng.normal(size=Q); D = np.fft.fft(d)
v = np.fft.ifft(np.fft.fft(K)*D)
print("skew-adjoint identity, max |Re|", np.max(np.abs((D*np.conj(np.fft.fft(v))).real)))
