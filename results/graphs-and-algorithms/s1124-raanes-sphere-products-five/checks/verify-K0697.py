from itertools import product
V=[[-7,67,-115,-47],[-7,67,107,-63],[105,-9,8,110],[-103,1,5,67],[11,-126,-5,-67]]
W=[[[-53,-31,65,44],[-25,-29,-84,28],[-50,35,19,-77],[66,-46,-5,-66],[39,87,-15,61]],[[-27,-32,96,17],[-51,-30,-56,51],[-49,35,-29,-72],[70,-49,-5,-69],[38,84,23,57]]]
U=[(-1000,0),(-1000,325),(-809,587),(-809,588)]
checks=[]
for k, i, j, b, (c,s) in product(range(2),range(5),range(5),
                                  (866025,866026),U):
    if i==j: continue
    s *= 2*k-1
    x,y,z,t=V[j]
    vt=[-500000*x-b*y, b*x-500000*y,
        1000*(c*z-s*t),1000*(s*z+c*t)]
    h=W[k][i]
    checks += [10**6*sum(x*y for x,y in zip(V[j],h)),
               -sum(x*y for x,y in zip(vt,h))]
assert len(checks)==640 and min(checks)==20000000

print("Certificate passes")
