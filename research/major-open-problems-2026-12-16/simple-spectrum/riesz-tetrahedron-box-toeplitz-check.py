import numpy as np
def integrals(a):
    a=np.asarray(a,dtype=float)
    b=np.where(a==0,1.0,a)
    u=2j*np.pi*b
    J=np.expm1(u)/u
    I=(np.exp(u)-J)/u
    return np.where(a==0,1,J),np.where(a==0,0.5,I)
for name in ['t','1-t']:
    for N in [16,64,256]:
        idx=np.arange(-N,N+1)
        J,I=integrals(2*(idx[None,:]-idx[:,None]))
        A=I if name=='t' else J-I
        J,I=integrals(0.5-2*idx)
        b=I if name=='t' else J-I
        c=np.linalg.solve(A,b)
        assert np.min(np.linalg.eigvalsh(A))>.24999
        if name=='t':
            s0=np.exp(0.5j*np.pi)
            s1=(np.exp(0.5j*np.pi)+2*np.exp(1j*np.pi))/3
        else:
            s0=(2+np.exp(0.5j*np.pi))/3
            s1=np.exp(0.5j*np.pi)
        kappa=(s0-s1)/(2j*np.pi)
        pos=c[N+1:].sum()
        neg=c[:N].sum()
        assert abs(pos-kappa*np.log(N))<.4
        assert abs(neg+kappa*np.log(N))<.4
        print(name,N,round(np.linalg.norm(c),6),complex(round(pos.real,6),round(pos.imag,6)),complex(round(neg.real,6),round(neg.imag,6)))
