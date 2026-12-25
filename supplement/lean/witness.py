"""Read the checked tables directly from the companion Lean files.
This optional demonstrator is not used by the formal proof. Python 3.10+.
"""
import argparse
import bisect
import collections
import functools
from pathlib import Path
import re

HOME = Path(__file__).resolve().parent
SPECIAL = {(7,2), (7,3), (11,2), (11,5)}
CELLS = [(x>>2,(x>>1)&1,x&1) for x in range(8)]

def source(name):
    return (HOME/(name+'.lean')).read_text(encoding='utf-8')

@functools.cache
def certificates():
    cuts = []
    for line in source("Tables").splitlines():
        if line.startswith("def wall"):
            rows = re.findall(r"\[([^\]]*)\]",line)
            table = [[(int(a),int(b)) for a,b in re.findall(r"\((-?\d+),(-?\d+)\)",r)] for r in rows]
        elif line.startswith("theorem tests"):
            cuts.append((tuple(map(int,re.search(r'⟨(.*?)⟩',line)[1].split(','))),table))
    families = collections.defaultdict(list)
    for line in source("Families").splitlines():
        if "Shape.pump " in line:
            key,d,h,p,u = map(int,re.findall(r'\d+',line))
            families[key].append((d,h,p,u))
    cases = {}
    for a in "ABCD":
        for row in source("Cases"+a).splitlines():
            if "slice_ok " in row:
                n,tags,raw = row.split("slice_ok ")[1].split()[:3]
                cases[int(n)] = (int(tags,16),int(raw,16))
    if (len(cuts),len(families),sum(map(len,families.values())),len(cases)) != (23,11,46,315):
        raise ValueError("Unexpected certificate layout")
    return cuts,families,cases

def orient(word,k,swap,negative_outer,negative_inner):
    n = len(word)
    a,b = (1,0) if swap else (0,1)
    r = 1 if negative_outer else 0
    s = k if negative_inner else 0
    return [(word[(i+r)%n][a],word[(i+s)%n][b],word[i][2]) for i in range(n)]

def circle(n,k,j):
    u,v = 4*j-2*n,4*(k*j%n)-2*n
    x,y = sorted([abs(u),abs(v)],reverse=True)
    if 4*x > n:
        raise ValueError("Invalid projection")
    if x == 0:
        return [(1,0,(i+1)%2) for i in range(n)]
    for (p,q,r,s),table in certificates()[0]:
        if (p*y==q*x and r*y==s*x) or q*x<p*y and r*y<s*x:
            break
    else:
        raise ValueError("No table covers this direction")
    rows = [sorted(a*x+b*y for a,b in row) for row in table]
    word = []
    for i in range(n):
        h,z = divmod((4*j*i+n)%(4*n),2*n)
        z -= n
        a = 1 ^ (bisect.bisect_right(rows[3*h],z)&1)
        b = bisect.bisect_right(rows[3*h+1],z)&1
        c = h ^ (bisect.bisect_right(rows[3*h+2],z)&1)
        word.append((a,b,c))
    return orient(word,k,abs(u)<abs(v),u<0,v<0)

def short(n,k,b,q):
    a = b*k-q*n
    if a:
        p,t = sorted([b,abs(a)])
        key,w = 100*p+10*t+1,1
    else:
        key,w = 100+10*q+b,b
    length = n//w
    for d,h,p,u in certificates()[1][key]:
        if length>=h and (length-h)%d==0:
            break
    else:
        raise ValueError("Missing starting block")
    def at(i):
        j,z = divmod(i,length)
        if z<length-h:
            return CELLS[(p>>(3*((z%d)*w+j)))&7]
        return CELLS[(u>>(3*((z-length+h)*w+j)))&7]
    if not a:
        return [at(i) for i in range(n)]
    return orient([at(i*b%n) for i in range(n)],k,b>abs(a),False,a<0)

def allowed(n,k):
    return 2<=k and 2*k<n and n not in (3*k,4*k)

def construct(n,k):
    if not allowed(n,k):
        raise ValueError("Use 2 <= k, 2*k < n, n != 3*k, n != 4*k (girth >= 5)")
    if (n,k) in SPECIAL:
        part = source("Exceptions").split(f"private def witness{n}{k} :")[1]
        rows = re.findall(r'=> \(\[([0-2, ]+)\]',part)[:3]
        return "exception",list(zip(*(map(int,row.split(',')) for row in rows)))
    if n<320:
        tags,raw = certificates()[2][n]
        tag = tags>>(8*k)&255
        if tag<170:
            return "circle",circle(n,k,tag)
        if tag<224:
            q,b = divmod(tag-170,8)
            return "short",short(n,k,b,q)
        word = raw>>(3*n*(tag-224))
        return "direct",[CELLS[(word>>(3*i))&7] for i in range(n)]
    for j in range((7*n+15)//16,9*n//16+1):
        if 7*n<=16*(k*j%n)<=9*n:
            return "circle",circle(n,k,j)
    for b in range(1,8):
        q = (2*b*k+n)//(2*n)
        size = b+abs(b*k-q*n)
        if size<=7 and size%2:
            return "short",short(n,k,b,q)
    raise ValueError("No covering case")

def verify(n,k,word):
    """Recount same-colour degrees directly from the 3n undirected edges."""
    m = 3 if (n,k) in SPECIAL else 2
    if len(word)!=n or {x for col in word for x in col}!=set(range(m)):
        raise ValueError("Unexpected dimensions or palette")
    def edges():
        for i,(a,b,c) in enumerate(word):
            yield i,(i+1)%n,a
            yield n+i,n+(i+k)%n,b
            yield i,n+i,c
    counts = [[0]*(2*n) for _ in range(m)]
    for x,y,c in edges():
        counts[c][x] += 1
        counts[c][y] += 1
    for x,y,c in edges():
        if counts[c][x] == counts[c][y]:
            raise ValueError(f"Local violation at {n=}, {k=}, edge {(x,y)}, colour {c}")

def selftest():
    def batch(name,pairs):
        counters = collections.Counter()
        edges = 0
        for n,k in pairs:
            method,word = construct(n,k)
            verify(n,k,word)
            counters[method]+=1
            edges+=3*n
        print(name,"PASS",sum(counters.values()),"pairs,",edges,"edges,",dict(counters),flush=True)
    batch("5..319",((n,k) for n in range(5,320) for k in range(2,(n+1)//2) if allowed(n,k)))
    batch("320..340",((n,k) for n in range(320,341) for k in range(2,(n+1)//2) if allowed(n,k)))
    batch("large samples",[(10007,2),(10007,4),(10007,6),(10007,3141),(10007,5003),
                           (10010,2002),(10010,4004),(10010,1430),(10010,2860),(10010,4290),
                           (100000,43750),(100000,49999)])

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n",type=int,nargs="?")
    parser.add_argument("k",type=int,nargs="?")
    parser.add_argument("--test",action="store_true",help="check the small range plus large samples")
    args = parser.parse_args()
    if args.test:
        selftest()
    elif args.n is None or args.k is None or not allowed(args.n,args.k):
        parser.error("Use n k with 2 <= k, 2*k < n and n not in {3*k,4*k}, or --test.")
    else:
        method,word = construct(args.n,args.k)
        verify(args.n,args.k,word)
        print(f"GP({args.n},{args.k}): {method}, {3*args.n} edges checked")
        for label,row in zip(["outer","inner","spoke"],zip(*word)):
            print(label,''.join(map(str,row)))
