"""Check H1 for A137998 by lifting bad suffixes and their base-16 discrete logs."""
from collections import Counter

max_width = 13
modulus = 5**max_width
check_modulus = 10**38
digits = (0, 3, 5, 6, 7, 9)
jumps = {w: [pow(16, t * 5**(w-1), modulus) for t in range(5)]
         for w in range(1, max_width)}
width_counts = Counter()
candidates = 0
record = (-1, 0)
missing = []

def visit(w, suffix, carry, exponent, residue):
    global candidates, record
    if w >= 2:
        width_counts[w] += 1
        if 5**(w-2) <= exponent < 5**(w-1):
            candidates += 1
            value = pow(16, exponent, check_modulus)
            pos = next((j for j, digit in enumerate(reversed(str(value))) if digit in '1248'), None)
            if pos is None:
                missing.append(exponent)
            elif pos > record[0] or (pos == record[0] and exponent < record[1]):
                record = (pos, exponent)
    if w == max_width:
        return
    period = 5**(w-1)
    next_modulus = 5**(w+1)
    lifts = [(exponent + t*period, residue*jump % modulus)
             for t, jump in enumerate(jumps[w])]
    log_by_residue = {v % next_modulus: (e,v) for e,v in lifts}
    assert len(log_by_residue) == 5
    for b in digits:
        numerator = carry + b*5**w
        if numerator % 2:
            continue
        new_suffix = suffix + b*10**w
        e,v = log_by_residue[new_suffix % next_modulus]
        visit(w+1, new_suffix, numerator//2, e, v)

# n=0 and n=1 have powers 1 and 16. For n>=2 in its scale, 4*n>=w,
# so the 2-power congruence of the suffix is automatic.
assert 16**0 == 1 and 16**1 == 16
visit(1,6,3,0,1)
assert all(width_counts[w] == 4*3**(w-2) for w in range(2,max_width+1))
assert sorted(missing) == [4] and record == (37,30617335), (missing, record)
print(f"{candidates} candidates checked; missing {missing}; deepest first hit {record}")
