"""Independently verify the explicit periodic insertion construction."""
n0=39
base=541200
form=(1<<0)|(1<<11)|(1<<12)|(1<<13)
finite="100011000110001000010000100001000010000"
zero="10000"

def walk(w):
    s=base; e=0
    for bit in w:
        x=int(bit)
        defects=(s&form).bit_count()+x-1
        assert defects>=0
        e+=defects
        s=(s>>1)|(x<<23)
    assert s==base
    return e
assert len(finite)==n0 and walk(finite)==11
assert walk(zero)==0
for n in range(39,601,5):
    u=finite+zero*((n-39)//5)
    assert len(u)==n
    S=[i for i,x in enumerate(u) if x=='1']
    assert len(S)==(n+11)//5
    assert {((i+j)%n) for i in S for j in [0,1,-1,12,-12]}==set(range(n))
print('113 explicit domination witnesses at orders 39,44,...,599')
