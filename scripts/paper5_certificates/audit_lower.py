"""Additional audit of the fixed lower certificate.

The reference table uses Re(z)=2 and integer Fourier frequencies.
The second table uses Re(z)=3 and half-integer frequencies.
All calculations use directed integer intervals. No cached table is read.
"""
from pathlib import Path
import json
from moment_enclosures import (ONE, ZERO, BASE, PI, rational, add, sub, scale,
                               mul, recip, sqrt_iv, atan_iv, log_iv, cmul, cexp,
                               half_moments, widen, display, euler)
from verify_lower import forms

def second_table(rho, order):
    assert 0 <= rho[0] and 2*rho[1] <= BASE
    out = [ZERO]*(order+1)
    a = rational(3)
    for k in range(8192):
        y = scale(PI, 2*k+1, 256)
        d = add(rational(9), mul(y,y))
        r = sqrt_iv(d)
        inv = recip(d)
        reciprocal = scale(inv, 3), scale(mul(y, inv), -1)
        root = sqrt_iv(scale(add(r,a), 1, 2)), sqrt_iv(scale(sub(r,a), 1, 2))
        reciprocal_root = cmul(reciprocal, root)
        zlog = add(rho,scale(log_iv(d),1,2)), atan_iv(scale(y,1,3))
        term = cmul(cexp(cmul((a,y), zlog)), reciprocal)
        for i in range(order+1):
            out[i] = add(out[i],scale(term[0],1,128))
            term = cmul(term,reciprocal_root)
    return [widen(x,10**7) for x in out]

def main():
    if not __debug__:
        raise RuntimeError('Keep Python assertions enabled.')
    data = json.loads(Path(__file__).with_name('trial.json').read_text())
    terms = [(i,tuple(p),v) for i,p,v in data['terms']]
    assert len(terms)==1151 and all(type(i)==type(v)==int and i>=0 for i,p,v in terms)
    assert all(i+2*sum(p)<=30 and sum(p)<=14 and tuple(sorted(p))==p
               and all(type(j)==int and j>=2 for j in p) for i,p,v in terms)
    assert len({(i,p) for i,p,_ in terms})==len(terms)
    assert data['rho']==[3163,10000]
    rho = rational(*data['rho'])
    order = 2*max(i+2*sum(p) for i,p,_ in terms)+2
    ref = half_moments(rho, order)
    alt = second_table(rho, order)
    for a,b in zip(ref,alt):
        assert max(a[0],b[0]) <= min(a[1],b[1])
    print('Overlapping moment intervals on both contours', len(alt), flush=True)
    print('Largest width on second contour', display((0,max(b-a for a,b in alt)), 90), flush=True)
    den,num = forms(terms,alt)
    assert den[0]>0 and num[1]<0
    ratio = BASE*num[0]//den[0], -(-BASE*num[1]//den[1])
    v = add(sub(add(rho,rational(2)),euler()),ratio)
    assert -260869*BASE < 1000000*v[0]
    assert -260868632535*BASE <= 10**12*v[0] <= 10**12*v[1] <= -260868632484*BASE
    print('Result on second contour', display(v,18))
    print('PASS', 'strict lower bound for c', '>', '-260869/1000000')

if __name__=='__main__':
    main()

