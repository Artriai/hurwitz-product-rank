#!/usr/bin/env python3
"""Exact finite checks for Hurwitz-product ranks. Standard Python 3.10+ only.

Three different calculations:
    1. Count (T-degree, multiset of noncritical primitive labels,
       restricted critical character) signatures over all character tuples.
    2. Compute the rank modulo a split prime of the untransformed conjugate
       coefficient matrix, using a Bernoulli sum and Euler factors. The
       coefficients of formal T and Y are kept separate, not evaluated.
       Neither the Fourier row transformation nor variable relabelling is used.
    3. For one product, test the full-rank criterion using a sign subgroup
       directly (no Dirichlet characters in this subroutine).

This is a finite check, NOT a proof of transcendence or a Lean verification.
Every pair (k,q) means a Hurwitz zeta value of weight k and denominator q.
Use the empty tuple () for the number 1. The total family consists of one
complete residue block per list of pairs. H=None uses K=Q; otherwise use a
subgroup of U_N (residues modulo the lcm N) as H. Computational bounds below
are deliberately small; the method enumerates every residue/character.
"""
from functools import cache
from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm, isqrt, comb, factorial, prod

@cache
def units(q):
    return tuple(a for a in range(q) if gcd(a,q)==1)

@cache
def divisors(q):
    return tuple(d for d in range(1,q+1) if q%d==0)

@cache
def primes(q):
    return tuple(p for p in divisors(q) if p>1 and
                 all(p%i for i in range(2,isqrt(p)+1)))

def subgroup(N,gens):
    S={1%N}
    for g in gens:
        assert gcd(g,N)==1
        L=set(S)
        a=g%N
        while a not in S:
            S.update(a*b%N for b in L)
            a=a*g%N
    return tuple(sorted(S))

@cache
def characters(q,e):
    """All chars of U_q in additive notation with values in Z/eZ.
    Returns full residue tables, with -1 at nonunits."""
    U=units(q)
    tabs=[{1%q:0}]
    for a in U:
        if a in tabs[0]: continue
        b=a
        d=1
        while b not in tabs[0]:
            b=b*a%q
            d+=1
        assert e%d==0
        new=[]
        for t in tabs:
            assert t[b]%d==0
            for j in range(d):
                x=t[b]//d+j*(e//d)
                T={}
                for m in range(d):
                    for u,v in t.items():
                        T[u*pow(a,m,q)%q]=(v+m*x)%e
                new.append(T)
        tabs=new
    result=tuple(tuple(t.get(u,-1) for u in range(q)) for t in tabs)
    assert len(result)==len(set(result))==len(U)
    for t in result:
        assert all((t[a]+t[b]-t[a*b%q])%e==0 for a in U for b in U)
    return result

@cache
def primitive(t):
    q=len(t)
    for f in divisors(q):
        reduced={a%f:t[a] for a in units(q)}
        if all(reduced[a%f]==t[a] for a in units(q)):
            return tuple(reduced.get(i,-1) for i in range(f))
    raise AssertionError

def params(blocks,H):
    N=lcm(*(q for block in blocks for k,q in block))
    assert all(k>=2 and q>=1 for block in blocks for k,q in block)
    if H is None: H=units(N)
    H=tuple(sorted(set(H)))
    assert H and set(H)<=set(units(N)) and all(a*b%N in H for a in H for b in H)
    return N,len(units(N)),H

def critical(k,t,e):
    return t[-1]==(k%2)*e//2 and (k%2==0 or e%2==0)

def signatures(blocks,H=None):
    N,e,H=params(blocks,H)
    sig=set()
    for B in blocks:
        for xx in product(*(characters(q,e) for k,q in B)):
            degree=0
            labels=[]
            value=[0]*len(H)
            for (k,q),t in zip(B,xx):
                if critical(k,t,e):
                    degree+=k
                    value=[(a+t[h%q])%e for a,h in zip(value,H)]
                else:
                    labels.append((k,primitive(t)))
            sig.add((degree,tuple(sorted(labels)),tuple(value)))
    return len(sig)

def full_criterion(B,H=None):
    N,e,H=params([B],H)
    for i,(k,q) in enumerate(B):
        if k%2==0 and any(k==u and gcd(q,r)>2 for u,r in B[:i]):
            return False
    S={tuple(h%q for k,q in B) for h in H}
    groups=[{j} for j,(k,q) in enumerate(B) if k%2==0]
    for w in {k for k,q in B if k%2}:
        groups.append({j for j,(k,q) in enumerate(B) if k==w})
    for group in groups:
        S|={tuple((-a if i in group else a)%q
                  for i,(a,(_,q)) in enumerate(zip(row,B))) for row in S}
    return len(S)==prod(len(units(q)) for k,q in B)

@cache
def bern(n):
    if n==0: return Q(1)
    return -sum(comb(n+1,j)*bern(j) for j in range(n))/(n+1)

@cache
def bernpoly(k,q,a):
    x=Q(a,q)
    return sum(comb(k,j)*bern(j)*x**(k-j) for j in range(k+1))

@cache
def splitprime(M,bound):
    p=(bound//M+1)*M+1
    while any(p%i==0 for i in range(2,isqrt(p)+1)):
        p+=M
    for b in range(1,p):
        z=pow(b,(p-1)//M,p)
        if all(pow(z,M//r,p)!=1 for r in primes(M)): return p,z
    raise AssertionError

def add(d,key,v,p):
    v=(d.get(key,0)+v)%p
    if v: d[key]=v
    else: d.pop(key,None)

def mul(A,B,p):
    C={}
    for (r,us),a in A.items():
        for (s,vs),b in B.items():
            add(C,(r+s,tuple(sorted(us+vs))),a*b,p)
    return C

def rowrank(rows,p):
    basis={}
    for v in rows:
        while v:
            lead=min(v)
            coeff=v[lead]
            if lead not in basis:
                ic=pow(coeff,-1,p)
                basis[lead]={i:(a*ic)%p for i,a in v.items()}
                break
            for i,a in basis[lead].items():
                add(v,i,-coeff*a,p)
    return len(basis)

def direct_rank(blocks,H=None,bound=100000):
    N,e,H=params(blocks,H)
    M=lcm(e,N)
    p,z=splitprime(M,max(bound,max([k+2 for B in blocks for k,q in B]+[N+2])))
    ts=[t for t in units(M) if t%N in H]
    assert {t%N for t in ts}==set(H)
    def red(x):
        return x.numerator*pow(x.denominator,-1,p)%p
    @cache
    def one(k,q,a,t):
        # sigma fixes the formal variables, and moves coefficients only.
        # Compute h via the full Fourier series of B_k, not via critical L-values.
        D={}
        root=lambda j: pow(z,(j*t)%M,p)
        ct=-sum(root(-a*r*(M//q))*red(bernpoly(k,q,r)) for r in range(q))
        add(D,(k,()),ct*pow(2*q*factorial(k),-1,p),p)
        for x in characters(q,e):
            if critical(k,x,e): continue
            y=primitive(x)
            b=root(-x[a]*(M//e))*pow(len(units(q)),-1,p)%p
            for ell in primes(q):
                c=y[ell%len(y)]
                if c>=0:
                    b=b*(1-root(c*(M//e))*pow(ell,-k,p))%p
            add(D,(0,((k,y),)),b,p)
        return D
    def rows():
        for B in blocks:
            for aa in product(*(units(q) for k,q in B)):
                row={}
                for t in ts:
                    poly={(0,()):1}
                    for (k,q),a in zip(B,aa):
                        poly=mul(poly,one(k,q,a,t),p)
                    row.update({(t,d,lab):v for (d,lab),v in poly.items()})
                yield row
    return rowrank(rows(),p),p

def size(blocks):
    return sum(prod(len(units(q)) for k,q in B) for B in blocks)

def verify(blocks,H=None):
    a=signatures(blocks,H)
    b,p=direct_rank(blocks,H)
    if a!=b:  # avoid accidental rank drop at a bad split prime
        b,p=direct_rank(blocks,H,p+1)
    assert a==b,(blocks,H,a,b,p)
    if len(blocks)==1:
        assert full_criterion(blocks[0],H)==(a==size(blocks)),(blocks,H,a)
    return size(blocks),a,p

def tests():
    examples=[
        ([(),((3,2),)],None,2),
        ([(),((2,12),)],None,5),
        ([((2,5),),((2,10),),((2,15),)],None,8),
        ([((3,3),(3,5))],None,8),
        ([((2,12),(2,12))],None,9),
        ([((2,3),(2,3))],None,3),
        ([((3,3),(3,3))],None,3),
        ([((2,3),(4,3))],(1,),4),
        ([((2,5),(4,5))],None,14),
        ([((2,5),)],(1,),3),
        ([((2,5),)],(1,4),3),
        ([((3,3),(3,5),(2,15))],None,None),
        ([((3,3),(3,5),(2,7))],None,48),
        ([((2,3),(3,4)),((3,4),(2,3)),((5,12),),()],None,None),
    ]
    for blocks,H,want in examples:
        rows,r,p=verify(blocks,H)
        if want is not None: assert r==want,(blocks,want,r)
        print(f"blocks={blocks}; H={H or 'all'}; rows={rows}; rank={r}; split prime={p}",flush=True)
    count=len(examples)
    for q in range(1,13):
        for k in range(2,6):
            for H in {units(q),(1%q,),subgroup(q,[-1])}:
                verify([((k,q),)],H)
                count+=1
    for q in range(3,10):
        for r in range(q,10):
            N=lcm(q,r)
            if lcm(N,len(units(N)))>120: continue
            for k,j in ((2,2),(2,3),(3,3),(3,5)):
                for H in {units(N),subgroup(N,[-1]),(1,)}:
                    verify([((k,q),(j,r))],H)
                    count+=1
    print(f"PASS: {count} finite rank checks.")
    # Broader test: compare order-of-group criterion with character signatures.
    n=0
    for q,r,s in product(range(3,8),repeat=3):
        if not q<=r<=s: continue
        N=lcm(q,r,s)
        for H in {units(N),subgroup(N,[-1]),(1,),subgroup(N,[units(N)[1]])}:
            for ks in product((2,3,5),repeat=3):
                B=tuple(zip(ks,(q,r,s)))
                ok=(signatures([B],H)==size([B]))
                assert ok==full_criterion(B,H),(B,H,ok)
                n+=1
    print(f"PASS: {n} further three-factor full-rank criterion checks.")
    print("The finite checks do not test the upstream transcendence theorem.")

if __name__=="__main__":
    tests()

