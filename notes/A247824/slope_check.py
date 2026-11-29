from array import array
from bisect import bisect_left
from math import isqrt

data = [(16, 1868322), (17, 5439831)]
offset = 1322164
subtrahend = 20868473
limit = max(k*(target+offset)-subtrahend for k,target in data)
# Independent segmented sieve. No stored or submitted prime ranks are inputs.
small = [p for p in range(2,isqrt(limit)+1) if all(p%d for d in range(2,isqrt(p)+1))]
primes = array('I',[2])
for start in range(3,limit+1,2*131072):
    stop=min(limit+1,start+2*131072)
    mask=bytearray([1])*((stop-start+1)//2)
    for p in small[1:]:
        if p*p >= stop: break
        lo=max(p*p,-(-start//p)*p)
        if not lo%2: lo+=p
        j=(lo-start)//2
        if j<len(mask): mask[j::p]=bytes((len(mask)-1-j)//p+1)
    primes.extend(start+2*j for j,bit in enumerate(mask) if bit)
for k,target in data:
    a=1
    first=None
    tail=[]
    for j in range(1,851):
        x=k*(a+offset)-subtrahend
        assert x<=limit
        new=max(a,min(1748116320732,1+bisect_left(primes,x)))
        tail=(tail+[(j,a,x,new)])[-6:]
        if new>=target and first is None: first=j
        if new==a: break
        a=new
    print(k,'target',target,'at 850',a,'first reached',first,'last evaluated iteration',j,'cutoff',x, 'strict prime rank',bisect_left(primes,x))
    print(tail)
    assert a>=target
