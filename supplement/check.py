"""Independent finite checks for the paper. Python 3.10+, no third-party imports."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Run without -O or -OO to enable all checks.")


def lines(file):
    return (HERE/file).read_text(encoding="ascii").splitlines()


def colour(d):
    v = int(d, 8)
    return v//4, (v//2)%2, v%2


def good(m, left, right, down, up):
    """The three inequalities after cancelling the edge in question."""
    a, b, c = m
    return (left[0]+c != right[0]+right[2] and
            down[1]+c != up[1]+up[2] and
            left[0]+a != down[1]+b)


def diamond(r):
    return [(i, j) for i in range(-r, r+1) for j in range(-r, r+1)
            if abs(i)+abs(j) <= r]


def directions():
    # Compute breakpoints from differences, independently of the printed list.
    slopes = sorted({Fraction(u, v) for u, v in diamond(8) if 0 <= u <= v and v > 0})
    rays = [(s.denominator, s.numerator) for s in slopes]
    sectors = []
    for i, u in enumerate(rays):
        if i:
            sectors.append((rays[i-1], u))
        sectors.append((u, u))
    source = lines("directions.txt")
    assert len(rays) == 12 and len(sectors) == len(source) == 23
    total = 0
    for ((p,q),(r,s)), line in zip(sectors,source):
        a,b,*masks = line.split()
        a,b = int(a),int(b)
        assert (a,b) == (p+r,q+s)
        assert len(masks) == 6
        for i,j in diamond(8):
            if i*a+j*b <= 0:
                assert i*p+j*q <= 0 and i*r+j*s <= 0
        events = []
        for mask in masks:
            t = int(mask,16)
            assert 0 <= t < 2**25
            events.append([i*a+j*b for u,(i,j) in enumerate(diamond(3)) if t>>u & 1])

        def f(h,z):
            return tuple(initial ^ (sum(t<=z for t in events[3*h+i])%2)
                         for i,initial in enumerate((1,0,h)))

        for h in (0,1):
            for z in range(-4*a-1,4*a+1):
                m = f(h,z)
                if z < -3*a:
                    assert m == (1,0,h)
                if z >= 3*a:
                    assert m == (1,0,1-h)
                assert good(m, f(1-h,z-a),f(1-h,z+a),f(1-h,z-b),f(1-h,z+b))
                total += 1
    print("Direction templates:", len(sectors), "  tests at (h,z):", total)


def blocks():
    expected = {(1,2,0,1),(1,4,0,1),(2,3,0,1),(1,6,0,1),(2,5,0,1),(3,4,0,1)}
    expected |= {(1,0,r,w) for w in [5,7] for r in range(1,(w+1)//2)}
    seen = set()
    starts = 0
    for line in lines("blocks.txt"):
        p,q,r,w,P,*words = line.split()
        p,q,r,w = map(int,(p,q,r,w))
        shape = (p,q,r,w)
        assert shape in expected and shape not in seen
        seen.add(shape)
        R = max(p,q)

        def check(word,step):
            H, rem = divmod(len(word), w)
            assert H > 0 and rem == 0

            def f(i,j):
                turns, col = divmod(i,H)
                return colour(word[col*w+(j+step*turns)%w])

            for i in range(H):
                for j in range(w):
                    assert good(f(i,j), f(i-p,j),f(i+p,j),f(i-q,j-r),f(i+q,j+r))
            return H

        D = check(P,0)
        residues = set()
        for U in words:
            H = check(U,1)
            assert H > 2*R and H*w <= 42
            assert all(U[i] == P[i%len(P)] for i in range(2*R*w))
            residues.add(H%D)
            starts += 1
        assert residues == set(range(D)) and len(words) == D
    assert expected == seen and starts == 46
    print("Block families:",len(seen),"  starting blocks:",starts)


def graph_test(n,k,colours,m):
    """Count degrees afresh by iterating over the edges of the original graph."""
    assert len(colours) == n and all(len(row)==3 for row in colours)
    edges = []
    for i,(a,b,c) in enumerate(colours):
        edges.extend([(i,(i+1)%n,a),(i+n,(i+k)%n+n,b),(i,i+n,c)])
    degrees = [[0]*(2*n) for _ in range(m)]
    for x,y,c in edges:
        assert 0 <= c < m
        degrees[c][x] += 1
        degrees[c][y] += 1
    assert all(degrees[c][x]!=degrees[c][y] for x,y,c in edges)


def small():
    words = {}
    for line in lines("words.txt"):
        n,k,word = line.split()
        pair = int(n),int(k)
        assert pair not in words
        words[pair] = word
    count = Counter()
    exceptions = {(7,2),(7,3),(11,2),(11,5)}
    for n in range(5,320):
        for k in range(2,(n+1)//2):
            if n//gcd(n,k) < 5:
                continue
            if (n,k) in exceptions:
                count["exceptions"] += 1
            elif any(7*n <= 16*(k*j%n) <= 9*n for j in range((7*n+15)//16,9*n//16+1)):
                count["projection"] += 1
            elif n>=42 and any((t:=abs(b*k-q*n)+b)<=7 and t%2==1 and gcd(b,q)==1
                                for b in range(1,8) for q in range(b+1)):
                count["blocks"] += 1
            else:
                graph_test(n,k,[colour(d) for d in words.pop((n,k))],2)
                count["direct"] += 1
    assert not words
    assert count == {"projection":21618,"blocks":2444,"direct":715,"exceptions":4}
    print("Small pairs:",sum(count.values()),dict(count))


def count_two(n,k):
    """Enumerate the spoke words up to rotation and complementation."""
    vectors = list(product((0,1),repeat=n))
    def orbit(c):
        flip = tuple(1-v for v in c)
        return {x[i:]+x[:i] for i in range(n) for x in (c,flip)}

    def feasible(c,step):
        for rim in vectors:
            d = tuple(rim[i-step]+rim[i]+c[i] for i in range(n))
            if all(d[i]!=d[i-step] for i in range(n)):
                yield d

    reps,weight,pairs,solutions = 0,0,0,0
    for c in vectors:
        obj = orbit(c)
        if c != min(obj):
            continue
        reps += 1
        weight += len(obj)
        X = list(feasible(c,1))
        Y = list(feasible(c,k))
        pairs += len(X)*len(Y)
        solutions += len(obj)*sum(all(a!=b for a,b in zip(x,y)) for x in X for y in Y)
    assert weight == 2**n
    print((n,k),"spoke orbits",reps,"rim pairs over representatives",pairs,
          "labelled two-colourings",solutions)
    return solutions


def exceptions():
    assert count_two(5,2) == 40
    assert count_two(7,2) == 0
    assert count_two(11,2) == 0
    assert count_two(11,3) == 748
    for n,rows in [(7,("2201100","1220200","1201100")),
                   (11,("21122001100","00021200100","20001001100"))]:
        graph_test(n,2,list(zip(*(map(int,row) for row in rows))),3)


if __name__ == "__main__":
    directions()
    blocks()
    small()
    exceptions()
    print("PASS: all finite checks")
