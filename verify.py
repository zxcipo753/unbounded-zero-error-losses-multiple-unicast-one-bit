#!/usr/bin/env python3
"""Finite checks for the network coding constructions. Python >= 3.9."""
import os
for env_name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
                 "VECLIB_MAXIMUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[env_name] = "1"
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product, combinations
from math import ceil, comb, prod
from pathlib import Path
from random import Random
try:
    import resource
except ImportError:  # Unavailable on some non-Unix platforms.
    resource = None

if sys.version_info < (3, 9):
    sys.exit("Python 3.9 or later is required.")
if not __debug__:
    sys.exit("Run without -O. Assertions are part of the checker.")


def gf_mul(a, b, polynomial, size):
    z = 0
    while b:
        if b & 1:
            z ^= a
        a <<= 1
        if a & size:
            a ^= polynomial
        b >>= 1
    return z


def field(size, poly):
    table = [[gf_mul(i, j, poly, size) for j in range(size)] for i in range(size)]
    for i in range(1, size):
        assert sorted(table[i]) == list(range(size))
    for i, j, k in product(range(size), repeat=3):
        assert table[i][j ^ k] == table[i][j] ^ table[i][k]
        assert table[table[i][j]][k] == table[i][table[j][k]]
        assert table[i][j] == table[j][i]
    return table


GF4 = field(4, 7)
GF8 = field(8, 11)


def scalar():
    m = GF8
    points = Counter()
    for al, be, x, y, key in product(range(8), repeat=5):
        v = m[al][x] ^ be
        z = m[al][y] ^ be
        d = al ^ x ^ y
        masked = be ^ m[x][y] ^ key
        e = masked ^ key
        assert d ^ al ^ x == y and d ^ al ^ y == x
        a, b = sorted((x, y))
        assert (d ^ a ^ b, e ^ m[a][b]) == (al, be)
        for s, p in ((x, v), (y, z)):
            assert masked ^ p ^ m[s][s] ^ m[d][s] == key
        if x != y:
            slope = m[v ^ z][m[x ^ y].index(1)]
            assert (slope, v ^ m[slope][x]) == (al, be)
        points[x == y] += 1
    assert points[True] * 8 == sum(points.values())
    unordered = Counter(tuple(sorted((x, y))) for x, y in product(range(8), repeat=2))
    assert Counter(unordered.values()) == {1: 8, 2: 28}
    assert F(sum(v*(6 if v == 1 else 5) for v in unordered.values()), 64) == F(41, 8)
    assert 12 + 3*F(4, 8) == F(27, 2)
    assert 36**4 < 2**21
    assert ((F(17, 16)**12) * F(2, 3)**2)**9 < F(1, 2)
    print("GF(8) field code:", sum(points.values()), "scalar tuples, syndrome constants OK")


# The labels and addresses in Section 3 are numbered starting at 0.
SIZES = (24, 12, 12, 12)
COST = (14, 12, 24, 21)
WEIGHT = (1, 1, 2, 1)
PARENTS = ((0, 1), (0, 2), (0, 1, 2, 3), (1, 2))
TARGET = (0, 0, 1, 2, 3, 3)
OBS = ((0, 1), (2, 3), (2,), (2,), (2, 0), (2, 1))
SIDE = ((1, 2), (3,), (0, 2, 3), (0, 1, 3), (1,), (2,))
MULT = tuple(TARGET.count(i) for i in range(4))


def phi(i, e):
    # Encode a vector over GF(4) in disjoint two-bit positions.
    assert len(i) == len(e)
    result = 0
    for k in range(len(i)):
        for l in range(k + 1, len(e)):
            result ^= GF4[i[k]][e[l]] << (2 * (l - k - 1))
    return result


def shifted(role, f):
    return sum(GF4[role][z] << (2 * k) for k, z in enumerate(f))


def words(d):
    return product(range(4), repeat=d)


def powers():
    assert MULT == (2, 1, 1, 2)
    cut_count = 0
    for depth in range(1, 7):
        assert sum(prod(COST[z] * WEIGHT[z] for z in e)
                   for e in words(depth)) == 95**depth
        assert sum(prod(SIZES[s] * MULT[s] for s in i)
                   for i in words(depth)) == 96**depth
        assert sum(prod(SIZES[s] for s in i) for i in words(depth)) == 60**depth
        classes = [comb(depth, j) * 72**j * 24**(depth-j) for j in range(depth+1)]
        assert sum(classes) == 96**depth and max(classes)*(depth+1) >= 96**depth
        small = Counter()
        for i in words(depth):
            small[i.count(0)] += prod(SIZES[s]*MULT[s] for s in i)
            # The chosen receiver sees exactly one word that can use i.
            rr = tuple((1, 2, 3, 4)[s] for s in i)
            assert tuple(TARGET[r] for r in rr) == i
            assert all(s not in SIDE[r] for s, r in zip(i, rr))
            relevant = [e for e in product(*(OBS[r] for r in rr))
                        if all(s in PARENTS[z] for s, z in zip(i, e))]
            assert relevant == [(2,)*depth]  # all W
            cut_count += 1
        assert all(small[j] == comb(depth, j)*48**depth for j in range(depth+1))
    checked = 0
    # Linearity turns every outside difference into phi(nonzero-leading word, f).
    for depth in range(1, 6):
        for u in words(depth):
            values = set()
            for f in words(depth-1):
                v = phi(u, (0,)+f)
                assert v == phi(u[1:], f) ^ shifted(u[0], f)
                if depth <= 3:
                    assert all(v == phi(u, (z,)+f) for z in range(1, 4))
                if u[0]:
                    assert v not in values
                    values.add(v)
                checked += 1
            if u[0]:
                assert len(values) == 4**(depth-1)
    # Expand every receiver through depth three, at address zero.
    # Address translation is common to all these checks.
    receivers = 0
    contacts = 0
    for depth in (1, 2, 3):
        for r in product(range(6), repeat=depth):
            target = tuple(TARGET[a] for a in r)
            outside = {}
            seen = set()
            total_side = set()
            for e in product(*(OBS[a] for a in r)):
                p = phi(target, e)
                assert (p, e) not in seen
                seen.add((p, e))
                # Side formula at every possible first divergence.
                for k, a in enumerate(r):
                    for s in SIDE[a]:
                        for tail in product(*(PARENTS[z] for z in e[k+1:])):
                            u = target[:k] + (s,) + tail
                            addr = p ^ phi(u, e)
                            assert u != target
                            assert addr == phi(u[k:], e[k:]) ^ phi(target[k:], e[k:])
                            total_side.add((u, addr))
                # Check the actual encoder parent rule, not just (5).
                for u in product(*(PARENTS[z] for z in e)):
                    a = p ^ phi(u, e)
                    assert a == phi(tuple(x ^ y for x, y in zip(u, target)), e)
                    if u[0] == target[0]:
                        assert a == phi(target[1:], e[1:]) ^ phi(u[1:], e[1:])
                    contacts += 1
            for f in product(*(OBS[a] for a in r[1:])):
                for s in range(4):
                    if s == target[0]:
                        continue
                    for l in product(*(PARENTS[z] for z in f)):
                        u = (s,)+l
                        a = phi(u, (0,)+f) ^ phi(target, (0,)+f)
                        assert (u, a) not in outside
                        outside[u, a] = f
                        if s in SIDE[r[0]]:
                            assert (u, a) in total_side
            receivers += 1
    assert 95**1000 * 10**6 < 29 * 96**1000
    print("Powers:", checked, "address evaluations,", receivers, "receiver types,",
          contacts, "parent contacts. Weighted totals 95^d and 96^d.")
    print("Unique-W cuts:", cut_count, "target strings through power 6.")


# Test the local inequality for stochastic kernels. All joint tables here have
# integer weights. A mutual information is represented as log2(a/b)/mass.
def exact_information(counts):
    rows, cols = Counter(), Counter()
    total = sum(counts.values())
    for (i, j), w in counts.items():
        rows[i] += w
        cols[j] += w
    p = total**total * prod(w**w for w in counts.values() if w)
    q = prod(w**w for w in rows.values()) * prod(w**w for w in cols.values())
    return F(p, q), total


def unicast():
    gamma = (F(27, 2), 12, 24, F(41, 2))
    assert sum(w*a for w, a in zip(WEIGHT, gamma)) == 94
    for d in range(1, 7):
        # Count the receivers directly, including multiplicity of target parts.
        requests = Counter(tuple(TARGET[a] for a in r) for r in product(range(6), repeat=d))
        assert all(requests[i] == prod(MULT[s] for s in i) for i in words(d))
        count = sum(v*2**i.count(0) for i, v in requests.items())
        assert count == 8**d and 4**(d-1)*count == 32**d//4
        total = rounded = 0
        for e in words(d):
            capacity = F(prod(gamma[z] for z in e), 12**d)
            weight = prod(WEIGHT[z] for z in e)
            total += weight*capacity
            rounded += weight*ceil(capacity)
            if e == (2,)*d:
                assert capacity == 2**d
        assert total == count * F(47, 48)**d
        assert 0 <= rounded-total <= 5**d - 2**d
        assert rounded + 1 <= count*(F(47, 48)**d+F(5, 8)**d)
        assert d < 5 or rounded < count
        if d <= 3:
            groups = defaultdict(list)
            for r in product(range(6), repeat=d):
                groups[tuple(TARGET[a] for a in r)].append(r)
            seen = set()
            for i, tests in groups.items():
                width = 2**i.count(0)
                group = set(product(tests, range(width)))
                assert not seen & group
                seen.update(group)
                for r in tests:
                    wanted = {(r, j) for j in range(width)}
                    given = {(p, j) for p in tests if p != r for j in range(width)}
                    assert wanted.isdisjoint(given) and given | wanted == group
                # Coordinatewise binary addition with every pattern of sibling bits.
                for bits in product(range(2), repeat=len(tests)):
                    agg = sum(bits) % 2
                    for j, bit in enumerate(bits):
                        assert (agg-sum(bits[:j]+bits[j+1:])) % 2 == bit
            assert len(seen) == count
    assert F(47, 48)**5+F(5, 8)**5 < 1
    # A partial demand. Enumerate all nonempty binary supports for T given
    # each binary pair. Use the uniform distribution on each allowed fiber.
    valid = 0
    for masks in product((1, 2, 3), repeat=4):
        counts = Counter()
        decoded = defaultdict(set)
        for i, mask in enumerate(masks):
            for value in range(2):
                if mask & (1 << value):
                    counts[i, value] = 2 if mask != 3 else 1
                    decoded[i % 2, value].add(i // 2)
        if all(len(v) == 1 for v in decoded.values()):
            ratio, mass = exact_information(counts)
            assert ratio >= 2**mass  # one bit conditioned on the second input
            valid += 1
    assert valid == 4
    print("Unicast counts, sums and rounding through power 6, sibling data through 3.")


def exact_codes():
    """Run both base codes on a basis and the unicast code at power two."""
    # Bit strings are represented by one byte per bit. Fields are concatenated.
    def split(value, widths):
        assert len(value) == sum(widths)
        out, pos = [], 0
        for width in widths:
            out.append(value[pos:pos+width])
            pos += width
        return out

    def xor(*args):
        size = len(args[0])
        result = 0
        for value in args:
            assert len(value) == size
            result ^= int.from_bytes(value, "little")
        return result.to_bytes(size, "little")

    def code(widths):
        ua, ub, m, p, ell, z = widths
        u = ua+ub
        cparts = (ua, ub, p, p, ell)
        r = u+m
        assert sum(cparts) == 2*r and p+ell+z == r
        assert p >= m

        def encode(letter, inputs):
            assert set(inputs) == set(PARENTS[letter])
            if letter != 3:
                ca, cb, pp, qq, dd = split(inputs[0], cparts)
                if letter == 0:
                    return ca+pp+dd
                if letter == 1:
                    return cb+qq+dd
            x0, x1 = split(inputs[1], (u, m))
            y0, y1 = split(inputs[2], (u, m))
            if letter == 3:
                return xor(x0, y0)+x1+y1
            kp, kl, kz = split(inputs[3], (p, ell, z))
            return (xor(ca+cb, x0, y0) + xor(pp, x1+bytes(p-m), kp)
                    + xor(qq, y1+bytes(p-m), kp) + xor(dd, kl) + kz)

        def decode(test, obs, side):
            assert set(obs) == set(OBS[test]) and set(side) == set(SIDE[test])
            if test == 0:
                ca, pp, dd = split(obs[0], (ua, p, ell))
                cb, qq, copy = split(obs[1], (ub, p, ell))
                assert dd == copy
                return ca+cb+pp+qq+dd
            w0, wp, wq, wl, wz = split(obs[2], (u, p, p, ell, z))
            if test in (1, 2, 3):
                kp, kl, _ = split(side[3], (p, ell, z))
                if test == 1:
                    v0, vx, vy = split(obs[3], (u, m, m))
                    return (xor(w0, v0) + xor(wp, kp, vx+bytes(p-m))
                            + xor(wq, kp, vy+bytes(p-m)) + xor(wl, kl))
                ca, cb, pp, qq, _ = split(side[0], cparts)
                point = side[4-test]
                tail = xor(wp, pp, kp) if test == 2 else xor(wq, qq, kp)
                return xor(w0, ca+cb, point[:u])+tail[:m]
            if test == 4:
                _, pp, dd = split(obs[0], (ua, p, ell))
                kp = xor(wp, pp, side[1][u:]+bytes(p-m))
            else:
                _, qq, dd = split(obs[1], (ub, p, ell))
                kp = xor(wq, qq, side[2][u:]+bytes(p-m))
            return kp+xor(wl, dd)+wz
        return encode, decode

    tight = (9, 3, 35, 37, 8, 2)
    gamma = (F(27, 2), 12, 24, F(41, 2))
    for n0, alpha, widths, a in [(4, F(47, 48), tight, gamma),
                                  (8, F(95, 96), (19, 3, 73, 75, 18, 2), COST)]:
        enc, dec = code(widths)
        lengths = [int(n0*alpha*b) for b in SIZES]
        assert lengths == [n0*alpha*b for b in SIZES]
        for position in range(-1, sum(lengths)):
            value = bytes(i == position for i in range(sum(lengths)))
            source = split(value, lengths)
            obs = [enc(z, {s: source[s] for s in PARENTS[z]}) for z in range(4)]
            assert [len(word) for word in obs] == [n0*y for y in a]
            for test in range(6):
                assert dec(test, {z: obs[z] for z in OBS[test]},
                           {s: source[s] for s in SIDE[test]}) == source[TARGET[test]]
        for d in range(2, 7):
            n = n0**d
            for s in range(4):
                inner = n*alpha*SIZES[s]
                assert inner % n0**(d-1) == 0
                for f in words(d-1):
                    size = prod(a[y] for y in f)
                    assert n*size % n0 == 0
                    assert inner*size == (n*size)*alpha*SIZES[s]

    # One complete power-two instance. Generate every source component,
    # compute each transmitted word just once, and decode from the listed links.
    rng = Random(7183)
    groups = defaultdict(dict)
    for r in product(range(6), repeat=2):
        i = tuple(TARGET[j] for j in r)
        for addr in range(4):
            groups[i, addr][r] = tuple(bytes(rng.getrandbits(1) for _ in range(47**2))
                                        for _ in range(2**i.count(0)))
    def aggregate(i, addr):
        return xor(*(b"".join(t) for t in groups[i, addr].values()))

    def inner(s, f, q):
        scale = (2 if s == 0 else 1)*47
        enc, _ = code(tuple(scale*b for b in tight))
        return enc(f, {l: aggregate((s, l), q) for l in PARENTS[f]})

    outer = [code(tuple(int(4*a)*b for b in tight)) for a in gamma]
    wire = {}
    for z, f, p in product(range(4), repeat=3):
        inputs = {s: inner(s, f, p ^ GF4[s][f]) for s in PARENTS[z]}
        word = outer[f][0](z, inputs)
        assert len(word) == 16*gamma[z]*gamma[f]
        wire[z, f, p] = word
    seen = 0
    for (i, addr), messages in groups.items():
        s, l = i
        scale = (2 if s == 0 else 1)*47
        _, dec = code(tuple(scale*b for b in tight))
        for r, desired in messages.items():
            t, v = r
            suffix = {}
            for f in OBS[v]:
                p = addr ^ GF4[s][f]
                obs = {z: wire[z, f, p] for z in OBS[t]}
                side = {a: inner(a, f, p ^ GF4[a][f]) for a in SIDE[t]}
                suffix[f] = outer[f][1](t, obs, side)
            recovered = dec(v, suffix, {b: aggregate((s, b), addr) for b in SIDE[v]})
            vector = xor(recovered, *(b"".join(w) for key, w in messages.items() if key != r))
            assert tuple(split(vector, [47**2]*len(desired))) == desired
            seen += len(desired)
    assert seen == 256
    print("Exact power codes: both bases and all six tests, power 2 unicast block OK.")


def local_views():
    rng = Random(89401)
    trials, novel = 0, 0
    for case in range(72):
        # First 48 tests use deterministic W. The last 24 randomize W
        # on selected inputs, balancing the total weight in each (C,K) cell.
        funcs = [{s: rng.choice((0, 2) if z == 2 else (0, 1, 2))
                  for s in product((0, 1), repeat=len(ps))}
                 for z, ps in enumerate(PARENTS)]
        if case >= 48:
            for c, k in product(range(2), repeat=2):
                weights = [0, 1, 1, 2]
                rng.shuffle(weights)
                for x, y in product(range(2), repeat=2):
                    funcs[2][c, x, y, k] = weights.pop()
        joint = Counter()
        for m in product((0, 1), repeat=4):
            nums = [fun[tuple(m[i] for i in p)] for fun, p in zip(funcs, PARENTS)]
            for out in product((0, 1), repeat=4):
                weight = prod(w if bit else 2-w for bit, w in zip(out, nums))
                if weight:
                    joint[m, out] += weight
        costs = [Counter() for _ in range(4)]
        views = [Counter() for _ in range(6)]
        cond = defaultdict(lambda: (Counter(), Counter()))
        support = set()
        for (m, out), wt in joint.items():
            for z, value in enumerate(out):
                costs[z][m, value] += wt
            for r in range(1, 6):
                view = tuple(out[z] for z in OBS[r]) + tuple(m[i] for i in SIDE[r])
                views[r][m[TARGET[r]], view] += wt
            c, x, y, k = m
            a, b, w, _v = out
            aa, bb = cond[c, k, w]
            aa[x, a] += wt
            bb[y, b] += wt
            support.add((c, (x, a, y, b)))
        for (c, k, w), (aa, bb) in cond.items():
            den = sum(aa.values())
            for (x, a), na in aa.items():
                for (y, b), nb in bb.items():
                    row = c, (x, a, y, b)
                    assert row in support
                    views[0][row] += F(na*nb, den)
                    novel += (funcs[2][(c, x, y, k)] == 2*(1-w))
        # Clear rational weights separately and use a common exponent.
        import math
        d = math.lcm(*(v.denominator for v in views[0].values()))
        views[0] = Counter({r: int(w*d) for r, w in views[0].items()})
        assert sum(views[0].values()) == 256*d
        assert all(sum(t.values()) == 256 for t in views[1:]+costs)
        lhs = exact_information(views[0])[0] * prod(exact_information(v)[0] for v in views[1:])**d
        rhs = prod(exact_information(v)[0]**wt for wt, v in zip(WEIGHT, costs))**d
        assert lhs <= rhs
        trials += 1
    assert novel > 0
    print("Local inequality:", trials, "exact kernel checks,", novel,
          "crossed entries excluding the retained W (with multiplicity).")


# Independent ternary elimination on dense tuples. No finite-field package.
def span(rows):
    basis = {}
    for v in rows:
        for i in range(len(v)):
            a = v[i]
            if not a:
                continue
            if i not in basis:
                basis[i] = tuple(a*x % 3 for x in v)
                break
            v = tuple((x-a*y) % 3 for x, y in zip(v, basis[i]))
    return basis


def project(v, pivots):
    v = tuple(v)
    for i in sorted(pivots):
        a = v[i]
        if a:
            v = tuple((x-a*y) % 3 for x, y in zip(v, pivots[i]))
    return v


def diff(a, b):
    return tuple((x-y) % 3 for x, y in zip(a, b))


def plus(a, b):
    return tuple((x+y) % 3 for x, y in zip(a, b))


def ternary():
    # The seven shifts are indexed by 0,...,6, and the halves by 0,1.
    tab = [[None]*14 for _ in range(14)]
    names = {}

    def put(i, j, label):
        assert tab[i][j] is None
        tab[i][j] = names.setdefault(label, len(names))

    for z, a in enumerate((3, 4)):
        for i, j in product(range(7), repeat=2):
            t = (j-i) % 7
            k, l = (i+a*t) % 7, (j+(a-2)*t) % 7
            assert (k+a*(l-k)) % 7 == i and (l+(a-2)*(l-k)) % 7 == j
            put(i+7*z, j+7*z, (z, min((i, j), (k, l))))
    for i, t in product(range(7), repeat=2):
        put(i, 7+(i+6*t+3) % 7, (2, i, t))
        put(7+(i+3*t) % 7, (i+t) % 7, (3 if t == 1 else 2, i, t))
    n = len(names)
    assert n == 112
    R, S = list(map(set, tab)), list(map(set, zip(*tab)))
    assert all(None not in row and len(row) == 14 for row in R+S)
    triples = [r & s for r in R for s in S if len(r & s) == 3]
    assert len(triples) == 70
    units = [tuple(int(k == i) for k in range(n)) for i in range(n)]
    relations = [tuple(int(i in tri) for i in range(n)) for tri in triples]
    pivots = span(relations)
    assert len(pivots) == 70
    # Compute all quotient images, drop pivot coordinates.
    images = [tuple(v[i] for i in range(n) if i not in pivots)
              for v in (project(x, pivots) for x in units)]
    assert len(set(images)) == 112
    assert all(len(v) == 42 and sum(v) % 3 == 1 for v in images)
    for tri in triples:
        assert all(sum(coord) % 3 == 0 for coord in zip(*(images[i] for i in tri)))
    # Subtract a fixed image. Dropping one more coordinate is injective
    # on the kernel of coordinate sum.
    g = [diff(v, images[0])[:-1] for v in images]
    assert len(set(g)) == 112 and len(g[0]) == 41

    def direction(row):
        return span(diff(g[i], g[min(row)]) for i in row)
    rr, ss = list(map(direction, R)), list(map(direction, S))
    assert all(len(b) == 8 for b in rr+ss)
    assert all(len(span(images[i] for i in row)) == 9 for row in R+S)
    hist = Counter()
    for i, j in product(range(14), repeat=2):
        common = R[i] & S[j]
        assert tab[i][j] in common
        dim = 18-len(span(images[a] for a in R[i] | S[j]))
        affine_dim = 16-len(span(list(rr[i].values())+list(ss[j].values())))
        assert affine_dim == dim-1 == (i//7 == j//7)
        hist[i//7 == j//7, len(common), dim] += 1
        # Verify both quotient-class decoders on every basis vector and zero.
        label = tab[i][j]
        rowrep, colrep = g[tab[i][0]], g[tab[0][j]]
        assert project(diff(g[label], rowrep), rr[i]) == (0,)*41
        assert project(diff(g[label], colrep), ss[j]) == (0,)*41
        for p in range(-1, 41):
            c = tuple(int(l == p) for l in range(41))
            data = plus(c, g[label])
            assert diff(data, g[label]) == c
            assert project(data, rr[i]) == project(plus(c, rowrep), rr[i])
            assert project(data, ss[j]) == project(plus(c, colrep), ss[j])
        # A second, raw rank calculation, without a quotient basis.
        def extended(d):
            local = dict(pivots)
            for k in sorted(d):
                v = project(units[k], local)
                if any(v):
                    p = next(l for l, a in enumerate(v) if a)
                    local[p] = tuple(v[p]*x % 3 for x in v)
            return len(local)
        assert extended(R[i])+extended(S[j])-extended(R[i] | S[j])-70 == dim
    # Recover each point from the other and the translated label, with
    # both helper choices. The K-free point decoders use only the known
    # opposite coset and the common bin supplied by the existence lemma.
    row_inverse = [{g[tab[i][j]]: j for j in range(14)} for i in range(14)]
    col_inverse = [{g[tab[i][j]]: i for i in range(14)} for j in range(14)]
    for i, j, e in product(range(14), range(14), range(2)):
        b = (j + 7*e) % 14
        translated = g[tab[i][b]]
        assert col_inverse[b][translated] == i
        assert (row_inverse[i][translated] + 7*e) % 14 == j
        assert (i//7 == b//7) == ((i//7 == j//7) != bool(e))
    assert hist == {(False, 1, 1): 98, (True, 2, 2): 28, (True, 3, 2): 70}
    for m in range(1, 15):
        for mask in range(1 << m):
            q = bin(mask).count("1")
            assert 2*min(q, m-q) <= m
    print("Ternary table: 112 distinct images, rank 70, affine dimension 41.")
    print("Cells (same half, shared labels, intersection rank):", dict(hist))


# Vectors in the formal symbols (log2(3),log2(14),log2(112),h) avoid
# floating-point approximations to edge capacities.
class Lin(tuple):
    def __add__(self, other):
        if other == 0:
            return self
        return Lin(a+b for a, b in zip(self, other))

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-1)*other

    def __mul__(self, k):
        return Lin(k*a for a in self)

    __rmul__ = __mul__


T, X, V, H = [Lin(int(i == j) for i in range(4)) for j in range(4)]
C = 41*T
U = 8*T
J = C+X
W = C+H
A = X+C-U+F(1, 2)*T+H
B = C-U
DELTA = 2*X-V-F(1, 2)*T
BT = 3*C+2*X


class Graph:
    def __init__(self):
        self.edges = {}
        self.parents = defaultdict(set)
        self.children = defaultdict(set)

    def edge(self, i, j, value):
        assert i != j and (i, j) not in self.edges
        self.edges[i, j] = value
        self.parents[j].add(i)
        self.children[i].add(j)

    def check(self, size, sources, sinks):
        vertices = set(self.parents) | set(self.children)
        assert (len(vertices), len(self.edges)) == size
        assert {s for s in vertices if not self.parents[s]} == set(sources)
        assert {s for s in vertices if not self.children[s]} == set(sinks)
        depth = {}
        ancestors = {}
        while len(depth) < len(vertices):
            old = len(depth)
            for v in vertices - depth.keys():
                if self.parents[v] <= depth.keys():
                    depth[v] = 1+max((depth[p] for p in self.parents[v]), default=-1)
                    ancestors[v] = set().union(*(ancestors[p] | {p} for p in self.parents[v]))
            assert old < len(depth), "directed cycle"
        return ancestors, max(depth.values())

    def cut(self, v, incoming):
        return sum(c for (i, j), c in self.edges.items() if (j if incoming else i) == v)

    def check_positive_rates(self):
        # Bound each logarithm on the correct side according to its sign.
        bounds = ((1, 2), (3, 4), (6, 7), (F(1, 2048), F(1, 2048)))
        for rate in self.edges.values():
            assert isinstance(rate, Lin) and len(rate) == len(bounds)
            assert sum(min(x*a, x*b) for x, (a, b) in zip(rate, bounds)) > 0


def four(binary=False, helper=False, equal=False):
    g = Graph()
    cap = dict(C=C, X=X, Y=X, K=C, A=X+C-U, B=X+C-U, W=C+U+H) if binary else \
        dict(C=24, X=12, Y=12, K=12, A=26, B=24, W=24)
    if equal:
        cap = dict(C=C, X=C, Y=C, K=C, A=2*C-U, B=2*C-U, W=2*C+U+H-X) if binary else \
            dict(C=24, X=24, Y=24, K=24, A=38, B=36, W=48)
    for name, tail, parents in (("A", "p", "CX"), ("B", "q", "CY"), ("W", "o", "CXYK")):
        for p in parents:
            g.edge(p, tail, cap[p])
        g.edge(tail, name, cap[name])
    tests = dict(T="AB", TX="WCY", TY="WCX", TC="WK", TA="WA", TB="WB")
    for sink, parents in tests.items():
        for p in parents:
            g.edge(p, sink, cap[p])
    g.edge("o", "TC", V if binary else 21)
    if binary:
        g.edge("o", "T", F(1, 2)*T+H)
    if helper:
        assert binary
        g.edge("o", "q", "one bit per block")
    anc, depth = g.check((16, 26+binary+helper), "CXYK", tests)
    assert anc["p"] == {"C", "X"}
    if not helper:
        assert anc["q"] == {"C", "Y"}
        if binary:
            # Section 7.1 uses paths in the graph after deletion.
            affected = {t for t in tests if "q" in anc[t]}
            assert affected == {"T", "TB"}
            assert all("o" in anc[t] for t in affected)
            g.check_positive_rates()
    # For each individual converse remove the indicated source link.
    for s, test in zip("CXYK", ["TC", "TX", "TY", "TA"]):
        reached = {s}
        for _ in range(16):
            reached.update(j for i, j in g.edges if i in reached and (i, j) != (s, "o"))
        assert test not in reached
    return len(g.edges), depth


def two(helper=False):
    g = Graph()
    cap = dict(J=J, N=C, E=C, Y=X, P=J, Q=C, D=C, A=A, C=C, B=B, W=W, F=J,
               G=C, K=C, Z=C)
    for s, ports in (("SL", "JNE"), ("SR", "YPQD")):
        for p in ports:
            g.edge(s, p, cap[p])
    g.edge("SL", "tL", X)
    for p in "CA":
        g.edge("J", p, cap[p])
    special = {"L": ("o", H), "UA": ("o", U), "UB": ("o", U), "V": ("o", V),
               "Z0": ("C", X)}
    def fan(ps, end):
        for p in ps.split():
            tail, cost = special[p] if p in special else (p, cap[p])
            g.edge(tail, end, cost)
    for name, parents in dict(B="C Y", W="J Y N", F="A B Y L P",
                              G="W A UA Q D", K="G Q D", Z="G Q W C V E").items():
        tail = "q" if name == "B" else "o" if name == "W" else name.lower()
        fan(parents, tail)
        g.edge(tail, name, cap[name])
    for p, parents in dict(J="F P", P="F W K Y Z0", Y="W J K",
                           Q="G D W B Y UB", D="Z E", E="Z D").items():
        fan(parents, "I"+p)
        g.edge("I"+p, "tL" if p in "JE" else "tR", cap[p])
    g.edge("K", "tL", C)
    if helper:
        g.edge("o", "q", "one bit per block")
    anc, depth = g.check((31, 67+helper), ("SL", "SR"), ("tL", "tR"))
    for s in "LR":
        assert g.cut("S"+s, False) == g.cut("t"+s, True) == BT
    if not helper:
        assert all({"o", "q"} <= anc[t] for t in ("tL", "tR"))
        g.check_positive_rates()
        ports = set("JNEYPQD")
        for v, expect in dict(A="J", C="J", B="JY", W="JNY", F="JNYP",
                              G="JNYQD", K="JNYQD", Z="JNYQDE",
                              IJ="JNYP", IP="JNYQDP", IY="JNYQD",
                              IQ="JNYQD", ID="JNYQDE", IE="JNYQDE").items():
            assert anc[v] & ports == set(expect), (v, anc[v] & ports)
        assert g.parents["f"] == {"A", "B", "Y", "o", "P"}
        assert g.parents["IP"] == {"F", "W", "K", "Y", "C"}
        assert g.parents["Z"] == {"z"} and g.parents["z"] == {"G", "Q", "W", "C", "o", "E"}
    return len(g.edges), depth


def networks():
    four_cases = [four(), four(True), four(True, True)]
    assert four_cases == [four(equal=True), four(True, equal=True), four(True, True, True)]
    two_cases = [two(), two(True)]
    print("Graphs (edges, depth): 16 vertices", four_cases, "and 31 vertices", two_cases)
    # Check the group masking and unmasking in the two-terminal decoder.
    for n, q, d, e in product(range(3), repeat=4):
        key_word = (n+q+d) % 3
        k = (key_word-q-d) % 3
        z = (key_word-q-n+e) % 3
        assert (k, (key_word-d-n) % 3, (z-e) % 3, (z-d) % 3) == (n, q, d, e)
    for j, p in product(range(14), repeat=2):
        f = (j+p) % 14
        assert (f-p) % 14 == j and (f-j) % 14 == p
    for x, y in product(range(256), repeat=2):
        supplement = x ^ y
        assert (supplement ^ y, supplement ^ x) == (x, y)


def matching_codes():
    """Check both four-source boundary points and the linear block code."""
    def partition(a, b, w, v, ell):
        r = F(1, 8)*(a+b+2*w+v+ell)
        s = w-2*r
        d = r-v-2*s
        p, q, z = a-r-d-s, b-r-d-s, r-d-s
        assert p+q+ell == v
        assert d+2*s+v == d+s+z == r
        assert r+d+s+p == a and r+d+s+q == b
        assert r+d+2*s+z == w
        return r, s, d, z, p, q, ell

    integer = partition(38, 36, 48, 21, 0)
    lengths = tuple(8*y for y in integer)
    assert lengths == (191, 2, 19, 170, 92, 76, 0)
    binary = partition(2*C-U, 2*C-U, 2*C+U+H-X, V, F(1, 2)*T+H)
    assert binary[0] == C-F(1, 8)*(DELTA-3*H)
    assert binary[4] == binary[5] == F(1, 2)*(V-binary[6])
    # Certify the strict logarithm bounds used for positivity in Section 5.
    assert 2**15849 < 3**10000 < 2**15850
    assert 2**38073 < 14**10000 < 2**38074
    assert 112 == 14*2**3
    for i, j in product((15849, 15850), (38073, 38074)):
        t, x = F(i, 10000), F(j, 10000)
        values = (t, x, x+3, F(1, 2048))
        pieces = [sum(a*b for a, b in zip(y, values)) for y in binary]
        assert all(y > 0 for y in pieces)
        assert pieces[0] < 41*t and pieces[1] > 8 and pieces[2] > 40
        assert pieces[3] > 15 and pieces[4] > 3

    # Use one bit position in a Python integer for each bit in a piece.
    def test(widths):
        r, s, d, z, p, q, ell = widths
        sizes = (d, s, s, p, q, ell, r, r, d, s, z)
        assert sum(sizes) == 4*r
        for bits in [0, (1 << (4*r))-1]+[1 << k for k in range(4*r)]:
            parts = []
            for width in sizes:
                parts.append(bits & ((1 << width)-1))
                bits >>= width
            assert bits == 0
            data, x, y, key = tuple(parts[:6]), parts[6], parts[7], tuple(parts[8:])
            dd, pp, qq, uu, vv, ll = data
            kd, ks, kz = key
            a, b = (x, dd, pp, uu), (y, dd, qq, vv)
            v, l = (uu, vv, ll), ll
            w = (x ^ y, dd ^ kd, pp ^ ks, qq ^ ks, kz)
            assert ((a[1], a[2], b[2], a[3], b[3], l), a[0], b[0]) == (data, x, y)
            assert w[0] ^ y == x and w[0] ^ x == y
            assert (w[1] ^ kd, w[2] ^ ks, w[3] ^ ks) + v == data
            assert (w[1] ^ a[1], w[2] ^ a[2], w[4]) == key
            assert (w[1] ^ b[1], w[3] ^ b[2], w[4]) == key
        return 4*r

    assert test(tuple(map(int, lengths))) == 764
    # Also exercise the L wire with a nonzero last piece.
    assert test((9, 1, 2, 6, 2, 2, 1)) == 36
    print("Four-source optima: both symbolic partitions, log bounds,",
          "764 + 36 basis inputs, zero and all ones OK")


def algebra():
    # Chain-rule identities as equality of integer vectors on formal entropies.
    names = "cxykawdbzre"
    groups = [frozenset(s) for k in range(1, 7) for s in combinations(names, k)]
    index = {s: i for i, s in enumerate(groups)}

    def ent(s):
        t = [0]*len(groups)
        if s:
            t[index[frozenset(s)]] = 1
        return Lin(t)

    def cond(s, t):
        return ent(s+t)-ent(t)

    def info(s, t, given=""):
        return cond(s, given)-cond(s, given+t)
    # Local inequality, accounting explicitly for the independence terms.
    assert info("c", "w", "k")+info("c", "xa", "wk") == \
        info("c", "x", "k")+info("c", "a", "xk")+info("c", "w", "xak")
    assert info("c", "w", "xak")+info("k", "w", "ax")+info("y", "w", "cxka") == \
        cond("w", "ax")-cond("w", "cxyka")
    assert info("c", "a", "xk")-info("c", "a", "x") == \
        info("a", "k", "cx")-info("a", "k", "x")
    # Guard calculation with the independent ports D,E.
    assert cond("z", "e")+info("zd", "e") == \
        cond("z", "d")+info("z", "d", "e")+info("d", "e")
    assert info("z", "r", "e")+cond("z", "er") == cond("z", "e")
    assert cond("w", "ak") == cond("w", "a")-cond("k", "a")+cond("k", "aw")
    assert cond("c", "wk") == cond("c", "k")+cond("w", "ck")-cond("w", "k")
    assert cond("a", "wk")+cond("b", "wk")-2*cond("cxy", "wk") == \
        cond("a", "k")+cond("b", "k")+cond("w", "ak")+cond("w", "bk") \
        -2*cond("cxy", "k")-2*cond("w", "cxyk")

    assert 2*(24+12+12+12)-(26+24+2*24+21) == 1
    assert 8*24-(38+36+2*48+21) == 1
    assert 2*(2*C+2*X)-(2*(X+C-U)+2*(C+U+H)+V+F(1, 2)*T+H) == DELTA-3*H
    assert 8*C-(2*(2*C-U)+2*(2*C+U+H-X)+V+F(1, 2)*T+H) == DELTA-3*H
    # Linear losses in (Delta_L, Delta_R, h), kept separate until the end.
    left, right, h = Lin((1, 0, 0)), Lin((0, 1, 0)), Lin((0, 0, 1))
    gap = left + right
    guard_d, guard_wire = gap+left, gap+right
    y_slot = left+right
    p_slot = left+right
    q_slot = right
    cost_y = right+y_slot
    cost_p = right+y_slot+p_slot
    cost_q = right+guard_wire+y_slot+q_slot
    cost_j = 2*left+h
    eta = cost_p+cost_j+right
    assert (cost_y, cost_p, cost_q) == ((1, 2, 0), (2, 3, 0), (2, 5, 0))
    # For each key estimate subtract the joint Q,D bound once.
    keys = [gap, gap+cost_q, gap+guard_d]
    assert keys == [(1, 1, 0), (3, 6, 0), (3, 2, 0)]
    crossing = gap+h+cost_y+eta
    before_last = crossing+eta+3*(left+h)+sum(keys)
    total = before_last+3*(gap+h)
    assert eta == (4, 4, 1) and crossing == (6, 7, 2)
    assert before_last == (20, 20, 6) and total == (23, 23, 9)
    rhs = A+B+X+C+2*X+3*(W-C)+2*U+V+total[2]*H
    assert 3*(J+X)-rhs == DELTA-13*H and 2*total[0] == 46
    assert 14**2*4 == 112*7
    assert 49**1024 > 48**1024 * 2**30
    assert 3**41 < 2**65 and 14 < 2**4
    assert 65+8+5 < 128 == (1 << 20)//(2048*4)
    n0 = 1 << 17
    assert 1+(65+8+5-128)*n0+(1 << 20) < 0
    assert 22 + F(n0, 4*2048) <= F(n0, 2048)
    assert (100*n0).bit_length()+4 < n0//2048
    assert 2**40*F(17, 2048*46)-2048*210 > 1
    print("Entropy identities, deficit coefficients, list sizes and integer scaling OK")


def printed_tables():
    # Compare the printed encoder inputs and demands with the finite templates.
    tex = Path(__file__).with_name("main.tex")
    if not tex.exists():
        print("No adjacent main.tex. Skipping typeset table comparisons.")
        return
    source = tex.read_text(encoding="utf-8")
    def table(key):
        block = source.split(r"\label{tab:" + key + "}", 1)[0].rsplit(r"\begin{table}", 1)[1]
        rows = []
        for line in block.splitlines():
            if " & " in line and line[:1] in "$012345" and line.rstrip().endswith(r"\\"):
                rows.append(tuple(v.strip(" $") for v in line.rstrip()[:-2].split("&")))
        return rows

    base = table("base")
    letters, roles = "ABWV", "CXYK"
    def names(abc, ids):
        return ",".join(abc[i] for i in ids)
    assert base[1:5] == [(letters[z], names(roles, PARENTS[z]), str(COST[z]),
                           str(WEIGHT[z])) for z in range(4)]
    assert base[6:] == [(str(r), roles[TARGET[r]], names(letters, OBS[r]),
                          names(roles, SIDE[r])) for r in range(6)]
    four_rows = table("four")
    assert four_rows[:3] == [("p", "C,X", "A", "a"), ("q", "C,Y", "B", "b"),
                              ("o", "C,X,Y,K", "W", "w")]
    assert four_rows[3:] == [("T", "A,B,L", "C,X,Y"), ("T_X", "W,C,Y", "X"),
                             ("T_Y", "W,C,X", "Y"), ("T_C", "W,V,K", "C"),
                             ("T_A", "W,A", "K"), ("T_B", "W,B", "K")]
    two_rows = table("two")
    assert two_rows == [
        ("q", "C,Y", "B", "b_0"), ("o", "J,Y,N", "W", "w"),
        ("f", "A,B,Y,L,P", "F", "j"), ("g", "W,A,U_A,Q,D", "G", "c"),
        ("k", "G,Q,D", "K", "c"), ("z", "G,Q,W,C,V,E", "Z", "c"),
        ("I_J", "F,P", "t_L", "j"), ("I_P", "F,W,K,Y,Z_0", "t_R", "j"),
        ("I_Y", "W,J,K", "t_R", "x"), ("I_Q", "G,D,W,B,Y,U_B", "t_R", "c"),
        ("I_D", "Z,E", "t_R", "c"), ("I_E", "Z,D", "t_L", "c")]
    print("Printed parent and demand tables agree with the specifications.")


if __name__ == "__main__":
    printed_tables()
    scalar()
    powers()
    local_views()
    unicast()
    exact_codes()
    networks()
    matching_codes()
    ternary()
    algebra()
    if resource is not None and sys.platform in ("darwin", "linux"):
        rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        if sys.platform == "linux":
            rss *= 1024
        print("Maximum resident memory: %.2f MB" % (rss/1_000_000))
        assert rss < 350_000_000
    print("PASS")

