"""Finite certificate for the planar Lennard-Jones 12-6 potential.

Requirements: python-flint==0.9.0.  Example: python certificate.py 320
The four finite conditions are defined in the section 'Four finite conditions'
of the accompanying manuscript. This file needs no precomputed coefficients.
It checks both targets in one run. Output rounding is for display only.

For C2 the matrix midpoint inverse and solution are proposals only. Explicit
residuals give rigorous enclosures. No check relies on a Python assertion.
"""

import sys, platform
from collections import Counter
from math import comb, factorial
from functools import lru_cache

import flint
from flint import arb as R, acb as C, arb_mat, ctx

ctx.prec = int(sys.argv[1]) if len(sys.argv) > 1 else 320
print(
    platform.python_implementation(),
    platform.python_version(),
    "python-flint",
    flint.__version__,
    "FLINT",
    flint.__FLINT_VERSION__,
    "bits",
    ctx.prec,
)


def check(test, *where):
    if not test:
        raise ValueError(where)


def fmt(x, digits=13):
    return x.str(digits)


# Upper and lower endpoints returned by Arb are dyadic numbers.
# All comparisons against non-dyadic constants use R("...") or rational arithmetic.
def big(xs):
    xs = list(xs)
    check(all(x.is_finite() for x in xs), "nonfinite")
    return max(x.upper() for x in xs)


def small(xs):
    xs = list(xs)
    check(all(x.is_finite() for x in xs), "nonfinite")
    return min(x.lower() for x in xs)


def matnorm(M):
    return big(sum(abs(M[i, j]) for i in range(M.nrows())) for j in range(M.ncols()))


pi = R.pi()
b = R(3).sqrt() / 2
k, h, H, d, alpha = pi / b, 17 * pi / 50, 29 * pi / 50, pi / 18, R(3) / 20
delta = H - h
I = sorted({(m * m + m * n + n * n) % 36 for m in range(36) for n in range(36)})
check(I == [0, 1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31], "residues")
F = I[1:]
freqs = range(-15, 16)
# C1. Use the theta transformation with a rigorous remainder after shell 40.
reps = Counter(i * i + i * j + j * j for i in range(-12, 13) for j in range(-12, 13))


def lattice(j):
    total = R(1) / (j * (j - 1))
    for m in range(1, 41):
        if reps[m]:
            x = k * m
            total += reps[m] * (x.expint(1 - j) + x.expint(j))
    tail = 32 * (-41 * k).exp() / (1 - (-k).exp())
    s = (total + R(0, tail.upper())) * k**j / factorial(j - 1)
    # Optional cross-check using the Eisenstein integer Dirichlet series.
    z = R(j)
    other = 6 * z.zeta() * (z.zeta(R(1) / 3) - z.zeta(R(2) / 3)) / 3**j
    check(s.overlaps(other), "theta cross-check", j)
    return s


S6, S12 = lattice(3), lattice(6)
q = S6 / S12
K = q * S6 / 2
aopt = 1 / q.root(6)
rhoopt = 1 / (b * aopt**2)
gap = q * S6 - 5 - 2 * q * (R(2) / 3 + 8 / (15 * R(3).sqrt()) - R(5) / 27)
check(S12 > 6 and 1 < q < R("1.1") and gap > R("0.08"), "C1 lattice")
for nm, xx in [
    ("S6", S6),
    ("S12", S12),
    ("q", q),
    ("K", K),
    ("a*", aopt),
    ("rho*", rhoopt),
    ("gap(m=5)", gap),
]:
    print(nm, fmt(xx, 22))


# Laurent convolution in exp(i d s), at absolute s, no samples or DFT.
def product(P, Q):
    out = {}
    for i, x in P.items():
        for j, y in Q.items():
            out[i + j] = out.get(i + j, C(0)) + x * y
    return out


@lru_cache(None)
def phase(i):
    return C(0, d * i).exp()


def factors(omit=None):
    poly = {0: C(1)}
    for a in I:
        if a != omit:
            poly = product(poly, {0: C(2), 1: -phase(-a), -1: -phase(a)})
    return poly


P = factors()
AA, CC, Q, eta = {}, {}, {}, {}
bands = []
for a in I:
    L = factors(a)
    AA[a] = {j: d * d * v for j, v in L.items()}
    CC[a] = product(L, {1: -C(0, d) * phase(-a) / 2, -1: C(0, d) * phase(a) / 2})
    # Q_a and log derivative of P(s)/(s-a)^2 at a, by products.
    Q[a] = d**2
    eta[a] = R(0)
    for r in I:
        if r != a:
            z = d * (a - r) / 2
            Q[a] *= 4 * z.sin() ** 2
            eta[a] += d * z.cot()
    check(Q[a] > R("0.15") and abs(eta[a]) < 3, "C1", a)
    # L(s) to L_a(z) by setting s = z + a.
    ba = [L.get(j, C(0)) * phase(a * j) for j in range(16)]
    bands += [
        [d**2 * (abs(y) + abs(x)) for x, y in zip(ba, ba[1:])],
        [2 * d * abs(y - x) for x, y in zip(ba, ba[1:])],
    ]
print("C1 minQ max|eta|", fmt(small(Q.values())), fmt(big(map(abs, eta.values()))))


def midpoint(a, c):
    prod = R(4) / (c - a) ** 2
    for r in I:
        prod *= 4 * (d * (a + c - 2 * r) / 4).sin() ** 2
    return prod


pmid = small(midpoint(a, c) for a, c in zip(I, I[1:] + [36]))
print("C4 min midpoint", fmt(pmid))
check(pmid > R("0.05"), "C4 midpoint")
fast = [poly for a in F for poly in (AA[a], CC[a])]


def discrete(poly):
    return [abs(poly[0])] + [
        abs(poly.get(-j, C(0))) + abs(poly.get(j, C(0))) for j in range(1, 16)
    ]


A = list(map(discrete, [AA[0]] + fast))
polyP = [discrete(P)]
check(len(A) == 29 and len(bands) == 30, "family sizes")


# C3. Each band is estimated over its entire width, including the reflection.
def envelope(r, v, left, right):
    X = k * k / (r * r + left * left)
    m = (v * v + (k * k - 2 * r * v) * X).sqrt()
    sig = r * k * k / (r * r + right * right) - v
    check(k * k > 2 * r * v, "k^2")
    return X.sqrt(), m, sig


def response(r, lo, hi, tail):
    v = h if tail else H
    w, m, sig = envelope(r, v, lo, hi)
    if tail:
        check(sig > 0, "tail decay")
    ret = R(0)
    for a in (I if tail else F):
        n = 36 + a if tail else a
        ret += w * (1 + abs(eta[a]) + m) * (-sig * n).exp() / Q[a]
    return ret / (1 - (-36 * sig).exp()) if tail else ret


def dotmax(fam, V):
    check(all(len(v) == len(V) for v in fam), "mass length")
    return big(sum(x * y for x, y in zip(vec, V)) for vec in fam)


points = [(d * j, d * j) for j in range(16)]
spans = [(d * j, d * (j + 1)) for j in range(15)]
for fam, r, L, tail, rep, lim in [
    (bands, h, spans, False, 0, "430"),
    (bands, h, spans, True, 0, "2e-10"),
    (A, H, points, True, (1 + delta) / (36 * delta).expm1(), "3e-12"),
    (polyP, h, points, True, 0, "1e-9"),
]:
    value = dotmax(fam, [response(r, lo, hi, tail) for lo, hi in L]) + rep
    print("C3 column", fmt(value), "<", lim)
    check(value < R(lim), "C3 col", lim)


def derivative(fam, r, L, j, x):
    U, V = [], []
    for lo, hi in L:
        w, m, sig = envelope(r, h, lo, hi)
        check(sig > 0, "wave decay")
        U.append(abs(C(r - h, hi)) ** j * ((h - r) * x).exp())
        V.append(w * m**j * (-sig * x).exp())
    return big([dotmax(fam, U), dotmax(fam, V)])


# Consequences of C2 and C3. Also check the rounded bounds used in the proof.
theta = R("2e-10") + R("3e-12") * 18 * 430
tail_norm = (R("2e-34") + 680 * R("3e-12") + R("0.3") * R("1e-9")) / (1 - theta)
check(
    theta < R("2.4e-8") and tail_norm < R("2.4e-9") and 18 * 430 * tail_norm < R("2e-5"),
    "resolvent",
)
for j, x, f, s, err1 in [
    (0, 0, "110", "200", ".003"),
    (1, 0, "600", "1600", ".013"),
    (2, 0, "3500", "16000", ".071"),
    (0, 2, "20", "100", ".0005"),
    (2, 21, ".001", "100", "1e-6"),
]:
    u, v = derivative(A, H, points, j, x), derivative(bands, h, spans, j, x)
    print("C3 response", j, x, fmt(u), fmt(v))
    check(u < R(f) and v < R(s), "C3 response", j, x)
    check(R(f) * R("2e-5") + R(s) * R("2.4e-9") < R(err1), "derivative correction", j, x)


# C2. Assemble the common matrix and enclose the solution for each target.
def waves(poly, r, dual):
    # J(s) in ordered (coefficient, exponent) pairs. Retain both frequencies.
    result = []
    for j, c in poly.items():
        z = C(r, -d * j)
        result.append((c * k / z, h - k**2 / z) if dual else (c, h - z))
    return result


def scale(waveset, r):
    return [(c * r, z) for c, z in waveset]


def evaluate(waveset, x, order):
    sums = [C(0) for i in range(order + 1)]
    moment = R(0)
    for c, z in waveset:
        term = c * (z * x).exp()
        for j in range(order):
            sums[j] += term
            term *= z
        sums[order] += term
        moment += abs(term)
    check(all(u.imag.contains(0) for u in sums), "not real", x)
    return [u.real for u in sums], moment


def jet(v, n):
    scalar = (delta * n).exp() / Q[n]
    return [scalar * v[0], scalar * (v[1] + (delta - eta[n]) * v[0])]


def column(waveset):
    return [v for n in F for v in jet(evaluate(waveset, n, 1)[0], n)]


# The directly acting block equals I. Also test it by expanding the waves.
Id28 = arb_mat([[int(i == j) for j in range(28)] for i in range(28)])
D0 = arb_mat([column(waves(p, H, False)) for p in fast]).transpose()
check(D0.contains(Id28) and matnorm(D0 - Id28) < R("1e-35"), "direct block")
T0 = arb_mat([column(waves(p, H, True)) for p in fast]).transpose()
M = arb_mat(
    [
        [int(i == j) if (i // 28 == j // 28) else T0[i % 28, j % 28] for j in range(56)]
        for i in range(56)
    ]
)
Id = arb_mat([[int(i == j) for j in range(56)] for i in range(56)])
Y = M.inv().mid()
res = matnorm(Id - Y * M)
check(res < R("1e-75"), "inverse residual", res)
invbound = matnorm(Y) / (1 - res)
check(invbound < R("17.093"), "C2 inverse")
print("C2 residual, inverse norm bound", fmt(res), fmt(invbound))
ell = R(1) / 16


@lru_cache(None)
def integral_power(i, m):
    # integral of u^i exp(-(ku-h)m/16) on [1,infinity)
    x = m * ell
    check(m > 0, "integral endpoint")
    return (h * x).exp() * (k * x).expint(-i)


def target(a6, a3, side, m, order):
    terms = [(5, a6), (2, -a3)] if side == 1 else [(-3, a3), (-6, -a6)]

    def integ(j):
        return sum(w * integral_power(i + j, m) for i, w in terms)

    def deriv(r):
        return sum(comb(r, j) * h ** (r - j) * (-k) ** j * integ(j) for j in range(r + 1))

    M = k**order * sum(abs(w) * integral_power(i + order, m) for i, w in terms)
    return [deriv(r) for r in range(order + 1)], M


def right(a6, a3, side):
    waves0 = (
        scale(waves(AA[0], H, False) + waves(AA[0], H, True), 10)
        + scale(waves(P, h, False), (-1) ** side * alpha)
        + scale(waves(P, h, True), (-1) ** (3 - side) * alpha)
    )
    data = []
    for n in F:
        t = target(a6, a3, side, 16 * n, 1)[0]
        v = evaluate(waves0, n, 1)[0]
        data += jet([a - b for a, b in zip(t, v)], n)
    return data


def finite_solution(a6, a3):
    f = arb_mat(56, 1, right(a6, a3, 1) + right(a6, a3, 2))
    center = (Y * f).mid()
    err = invbound * matnorm(M * center - f)
    check(err < R("1e-30"), "solution residual", err)
    us = [u + R(0, err.upper()) for u in center.entries()]
    norm = sum(abs(u) for u in us)
    check(20 + norm < 680, "C2 norm")
    print("C2 bound for 20 + norm of u, solution error", fmt(20 + norm), fmt(err))
    for j, u in enumerate(us):
        print("u[%02d]" % j, fmt(u, 32))

    def combined(vals):
        return {
            j: 10 * AA[0].get(j, C(0))
            + sum(u * col.get(j, C(0)) for u, col in zip(vals, fast))
            for j in freqs
        }

    fastpoly = {1: combined(us[:28]), 2: combined(us[28:])}
    result = {}
    for side in [1, 2]:
        rem = (
            waves(fastpoly[side], H, False)
            + waves(fastpoly[3 - side], H, True)
            + scale(waves(P, h, True), (-1) ** (3 - side) * alpha)
        )
        full = rem + scale(waves(P, h, False), (-1) ** side * alpha)
        result[side] = (full, rem)
        for n in F:
            for a, b in zip(evaluate(full, n, 1)[0], target(a6, a3, side, 16 * n, 1)[0]):
                check(
                    (a - b).contains(0) and abs(a - b) < R("1e-23"),
                    "finite contact",
                    n,
                    side,
                )
    return result


# C4. Bernstein lower bounds including the Taylor remainder.
def bern(derivs, moment):
    # The j-th coefficient of the degree-7 Taylor polynomial in Bernstein form.
    check(len(derivs) == 8, "derivative count")
    vals = [
        sum(
            derivs[r] * ell**r * comb(j, r) / (factorial(r) * comb(7, r))
            for r in range(j + 1)
        )
        for j in range(8)
    ]
    return small(vals) - moment * ell**8 / factorial(8)


def validate(label, beta, gamma):
    print("target", label)
    a6, a3 = beta * k**6 / 120, gamma * k**3
    pieces = finite_solution(a6, a3)
    w = beta * 4**6 - 2 * gamma * 4**3
    check(w > 4000, "C4 W")
    left0 = []
    for m in range(4):
        jac, jM = evaluate(pieces[1][0], ell * m, 8)
        left0.append(bern([-x for x in jac[:8]], jM))
    l0 = small(left0)
    check(l0 > -30, "C4 J1 origin")
    jac, jM = evaluate(pieces[2][0], 0, 9)
    l1 = bern(jac[1:9], jM)
    check(l1 > (-55 if label == "LJ" else -80), "C4 J2 origin")
    print("C4 W(1/4), lower bounds at origin", fmt(w), fmt(l0), fmt(l1))
    if label == "LJ":
        b2prime = target(a6, a3, 2, 1, 1)[0][1]
        check(b2prime < -70, "C4 B2 prime")
        print("C4 B2 prime", fmt(b2prime))
    for i in [1, 2]:
        full, rem = pieces[i]
        far = evaluate(rem, 21, 2)[1] + target(a6, a3, i, 336, 2)[1]
        check(far < R(".0015"), "C4 far", i)
        print("C4 side", i, "far bound", fmt(far))
        groups = [[], [], []]
        for m in range(4 if i == 1 else 1, 336):
            nearby = any(16 * n - 2 <= m and m + 1 <= 16 * n + 2 for n in F)
            outside = all(m + 1 <= 16 * n - 2 or m >= 16 * n + 2 for n in F)
            check(nearby != outside, "cell partition", i, m)
            g = 0 if nearby else (1 if m < 32 else 2)
            r = 2 if nearby else 0
            jac, jM = evaluate(full, m * ell, r + 8)
            bc, bM = target(a6, a3, i, m, r + 8)
            der = [(-1) ** (i + 1) * (bc[j] - jac[j]) for j in range(r, r + 8)]
            lb = bern(der, jM + bM)
            check(lb > R(["0.14", "0.06", "0.002"][g]), "C4 grid", label, i, m, lb)
            groups[g].append((lb.lower(), m))
        check(
            [len(v) for v in groups] == [38, 24 if i == 1 else 27, 270], "cell counts", i
        )
        for g, vals in enumerate(groups):
            v, m = min(vals)
            print(
                "C4 group", g, "count", len(vals), "lower", fmt(v), "at", str(m) + "/16"
            )


validate("LJ", q * q, q)
validate("R12", R(1), R(0))
print("PASS C1-C4 for LJ and R12")
