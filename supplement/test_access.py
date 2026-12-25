"""Test the companion implementation by direct endpoint counting."""
from collections import Counter
from random import Random
from check import graph_test
from access import prepare, reduction

def batch(title,pairs):
    d = Counter()
    total = 0
    for n,k in pairs:
        name,f = prepare(n,k)
        graph_test(n,k,[f(i) for i in range(n)],3 if name=="exception" else 2)
        d[name] += 1
        total += 3*n
    print(title, "pairs",sum(d.values()),"edges",total,dict(d),flush=True)

def valid(n,k):
    return 2<=k and 2*k<n and n not in (3*k,4*k)

if __name__=="__main__":
    batch("n=5..319",((n,k) for n in range(5,320)
                      for k in range(2,(n+1)//2) if valid(n,k)))
    batch("n=320..360",((n,k) for n in range(320,361)
                        for k in range(2,(n+1)//2) if valid(n,k)))
    rng = Random(20261225)
    sample = {(10010,2002),(10010,4004),(10010,1430),(10010,2860),(10010,4290),
              (10007,2),(10007,4),(10007,6),(100000,43750),(100000,49999)}
    for _ in range(120):
        n = rng.randint(361,15000)
        k = rng.randint(2,(n-1)//2)
        if valid(n,k):
            sample.add((n,k))
    batch("larger",sorted(sample))
    assert reduction(321,10)==("circle",178)
    print("PASS")
