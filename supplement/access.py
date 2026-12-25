"""Random access to the coloring in Corollary 13. Python 3.10+.

Run 'python access.py n k i' for the three edges at column i. All lookups
use the small text certificates. No Lean files are read. Complexity in
the paper refers to the word RAM, not to Python's big-integer arithmetic.
"""
import argparse
from bisect import bisect_right
from fractions import Fraction
from math import gcd
from pathlib import Path

HOME = Path(__file__).resolve().parent
EXCEPT = {(7,2): ("2201100","1220200","1201100"),
          (11,2): ("21122001100","00021200100","20001001100")}
CELLS = [(v>>2,(v>>1)&1,v&1) for v in range(8)]
D3 = [(i,j) for i in range(-3,4) for j in range(-3,4) if abs(i)+abs(j)<=3]
FAREY = sorted((Fraction(q,b),q,b) for b in range(1,9)
               for q in range(b//2+1) if gcd(q,b)==1)


def data(filename):
    for line in (HOME/filename).read_text(encoding="ascii").splitlines():
        yield line.split()


WORDS = {(int(n),int(k)):w for n,k,w in data("words.txt")}
BLOCKS = {tuple(map(int,row[:4])):row[4:] for row in data("blocks.txt")}
MASKS = [[int(m,16) for m in row[2:]] for row in data("directions.txt")]
SLOPES = sorted({Fraction(i,j) for i in range(5) for j in range(1,9)
                 if i<=j and i+j<=8})


def reduction(n,k):
    """Return (method, projection multiplier or short-relation triple)."""
    if n<320:
        if (n,k) in WORDS:
            return "word",WORDS[n,k]
        for j in range((7*n+15)//16,9*n//16+1):
            if 7*n<=16*(k*j%n)<=9*n:
                return "circle",j
        for b in range(1,8):
            for q in range(b+1):
                a = b*k-q*n
                if gcd(q,b)==1 and abs(a)+b in (1,3,5,7) and n>=42:
                    return "blocks",(a,b,q)
        raise ValueError("No small certificate")
    _,q,b = next(t for t in FAREY if 8*abs(t[2]*k-t[1]*n)<=n)
    a = b*k-q*n
    A = abs(a)
    e = (b-a)%2
    if e and A+b<=7:
        return "blocks",(a,b,q)
    j0 = next(t for t in range(b) if (2*q*t+a-b+e)%(2*b)==0)
    j = j0 + b*((n+b-2*j0)//(2*b))
    if e:
        sign = -1 if a<0 else 1
        z0 = sign*(2*j-n)
        d = min((n-8*z0)//(16*b), ((8+b)*n-8*A*z0)//(16*A*b))
        j += sign*b*d
    if not (7*n<=16*j<=9*n and 7*n<=16*(k*j%n)<=9*n):
        raise ValueError("Projection outside permitted interval")
    return "circle",j


def circle(n,k,J):
    u,v = 4*J-2*n, 4*(k*J%n)-2*n
    x,y = sorted([abs(u),abs(v)],reverse=True)
    if not x:
        return lambda i: (1,0,1-i%2)
    # Even rows represent rays. Odd rows represent open intervals.
    m = next(t for t,s in enumerate(SLOPES) if s.numerator*x>=s.denominator*y)
    s = SLOPES[m]
    row = 2*m if s.numerator*x==s.denominator*y else 2*m-1
    cuts = [sorted(i*x+j*y for bit,(i,j) in enumerate(D3) if mask>>bit & 1)
            for mask in MASKS[row]]

    def value(i,slot):
        h,z = divmod((4*J*i+n)%(4*n),2*n)
        initial = (1,0,h)[slot]
        return initial ^ (bisect_right(cuts[3*h+slot],z-n)&1)

    a,b = (0,1) if abs(u)>=abs(v) else (1,0)
    return lambda i: (value(i+(1 if u<0 else 0),a),
                      value(i+(k if v<0 else 0),b),value(i,2))


def blocks(n,k,a,b,q):
    if a:
        p,t = sorted([abs(a),b])
        shape = (p,t,0,1)
    else:
        shape = (1,0,q,b)
    w = shape[-1]
    L = n//w
    P,*starts = BLOCKS[shape]
    D = len(P)//w
    U = next(word for word in starts if (len(word)//w-L)%D==0)
    B = L-len(U)//w

    def value(i):
        row,col = divmod(i%n,L)
        digit = P[(col%D)*w+row] if col<B else U[(col-B)*w+row]
        return CELLS[int(digit)]

    if not a:
        return value
    outer,inner = (0,1) if b<abs(a) else (1,0)
    def triple(i):
        here = value(b*i)
        other = value(b*(i+k)) if a<0 else here
        return here[outer],other[inner],here[2]
    return triple


def prepare(n,k):
    """Return a method and a function i -> (outer,inner,spoke)."""
    if not (2<=k and 2*k<n and n not in (3*k,4*k)):
        raise ValueError("Expected 2 <= k, 2*k < n and n outside {3*k,4*k}.")
    if n in (7,11) and k in (2,(n-1)//2):
        A,B,C = EXCEPT[n,2]
        if k==2:
            return "exception",lambda i: (int(A[i%n]),int(B[i%n]),int(C[i%n]))
        # Under the map i -> -2i with layers exchanged, the outer edge reverses.
        return "exception",lambda i: (int(B[(-2*i-2)%n]),int(A[-2*i%n]),int(C[-2*i%n]))
    method,args = reduction(n,k)
    if method=="word":
        return method,lambda i: CELLS[int(args[i%n])]
    if method=="circle":
        return method,circle(n,k,args)
    return method,blocks(n,k,*args)


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("n","k","i"):
        parser.add_argument(field,type=int)
    args = parser.parse_args()
    name,at = prepare(args.n,args.k)
    i = args.i%args.n
    a,b,c = at(i)
    print(f"GP({args.n},{args.k}) | {name} | column {i}")
    print(f"outer {a}   inner {b}   spoke {c}")
