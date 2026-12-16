"""Small open-term check for the two-action construction of #304.

Closed, typed constructor syntax, with bound de Bruijn indices. Compare the
two images of each free constructor under all its lambdas by beta alone.
This test is deliberately independent of the Lean action and proof code.
"""

# A, B are the proper kind and binary choice kind.
A = "*"
B = (A, (A, A))


def kind(n):
    return (B, kind(n - 1)) if n else A


def sym(k):
    return ("free", k)


def var(i):
    return ("bound", i)


def lam(k, x):
    return ("lambda", k, x)


def arr(x, y):
    return ("arrow", x, y)


def app(f, *args):
    for a in args:
        f = ("apply", f, a)
    return f


def change(x, *, bind=None, free=None, d=0):
    tag = x[0]
    if tag == "bound":
        return bind(x[1], d) if bind else x
    if tag == "free":
        return free[x[1]] if free else x
    if tag == "lambda":
        return lam(x[1], change(x[2], bind=bind, free=free, d=d + 1))
    return (tag, *(change(y, bind=bind, free=free, d=d) for y in x[1:]))


def lift(x, delta):
    return change(x, bind=lambda i, d: var(i + delta if i >= d else i))


def reduce_head(x):
    while x[0] == "apply":
        f = reduce_head(x[1])
        if f[0] != "lambda":
            return app(f, x[2])
        a = x[2]
        x = change(f[2], bind=lambda i, d: lift(a, d) if i == d else var(i - (i > d)))
    return x


def normal(x):
    z = reduce_head(x)
    if z[0] in ("free", "bound"):
        return z
    if z[0] == "lambda":
        return lam(z[1], normal(z[2]))
    return (z[0], normal(z[1]), normal(z[2]))


def inspect(x, ctx, stack=()):
    tag = x[0]
    if tag == "free":
        return ctx[x[1]], 1
    if tag == "bound":
        return stack[x[1]], 1
    if tag == "lambda":
        k, cost = inspect(x[2], ctx, (x[1],) + stack)
        assert x[1] in (A, B)
        return (x[1], k), 1 + (1 if x[1] == A else 5) + cost
    f, l = inspect(x[1], ctx, stack)
    a, r = inspect(x[2], ctx, stack)
    if tag == "arrow":
        assert f == a == A
        return A, l + r + 1
    assert tag == "apply" and isinstance(f, tuple) and f[0] == a
    return f[1], l + r + 1


def bit(value, eta=True):
    if isinstance(value, int):
        return lam(A, lam(A, var(1 - value)))
    return lam(A, lam(A, app(lift(value, 2), var(1), var(0)))) if eta else value


def register(p):
    return ("P", p)


def successor(q):
    # Incoming arguments are already in scope. Build the carry formula
    # independently from the recursive Lean definition.
    carry = bit(1)
    f = sym(register(0))
    for i in reversed(range(q)):
        x, y = var(1), var(0)
        z = var(i + 2)
        c = lift(carry, 2)
        digit = lam(A, lam(A, app(c, app(z, x, y), app(z, y, x))))
        carry = lam(A, lam(A, app(c, x, app(z, x, y))))
        f = app(f, digit)
    return abstract(q, app(carry, f, arr(f, f)))


def abstract(q, term):
    for _ in range(q):
        term = lam(B, term)
    return term


def pointwise(r, test, left, right):
    if not r:
        return app(test, left, right)
    return lam(B, pointwise(r - 1, lift(test, 1), app(lift(left, 1), var(0)),
                            app(lift(right, 1), var(0))))


def branch_carry(q, f):
    # Only the initial constant digits are inspected. As soon as a
    # zero kills the carry, the remaining arguments pass through intact.
    if not q:
        return arr(f, f)
    left = app(f, bit(1))
    right = branch_carry(q - 1, app(f, bit(0)))
    return lam(B, pointwise(q - 1, var(0), lift(left, 1), lift(right, 1)))


def split(p, a, prefix):
    # Freeze the initial constant run and its first change. At an
    # already exposed phase only a first one is needed.
    if p <= a:
        j = prefix.index(1) + 1
    elif prefix and 1-prefix[0] in prefix:
        j = prefix.index(1-prefix[0]) + 1
    else:
        j = len(prefix)
    frozen = prefix[:j]
    assert all(isinstance(d, int) for d in frozen)
    return frozen, prefix[j:]


def increment(prefix):
    for i, digit in enumerate(prefix):
        assert digit in (0, 1)
        if digit == 0:
            return (0,) * i + (1,) + prefix[i + 1:]
    return None


def construction(m, q, eta, direct, start):
    L = 2**m
    assert 0 <= start <= min(q, 1) and q < L
    arities = {register(p): q for p in range(L)}

    def high(a, p, v):
        if len(v) == q:
            return app(sym(register(p)), *(bit(d, eta) for d in v))
        if len(v) < a or (p <= a and not any(v)):
            return arr(high(a, p, v + (0,)), high(a, p, v + (1,)))
        frozen, tail = split(p, a, v)
        tag = ("block", a, p, frozen, len(tail))
        assert arities[tag] == len(tail)
        return app(sym(tag), *(bit(d, False) for d in tail))

    def right(a, k):
        if k == q:
            c = high(a, 0, (0,) * q)
            return arr(c, c)
        return arr(high(a, 0, (0,) * k + (1,)), right(a, k + 1))

    def image(key):
        _, a, p, frozen, k = key
        word = frozen + tuple(var(i) for i in reversed(range(k)))
        t = high(a + 1, p, word)
        if p + 1 < L:
            s = high(a + 1, p + 1, word)
        else:
            w = increment(word)
            s = right(a + 1, len(word)) if w is None else high(a + 1, 0, w)
        return abstract(k, s), abstract(k, t)

    def low(r, p):
        if r == m:
            return high(start, p, ())
        return arr(low(r+1, p), low(r+1, p+2**r))

    # Enumerate the shapes of all hidden nodes. No enumeration of
    # arbitrary arguments to those nodes is needed.
    for a in range(start, q):
        for p in range(L):
            for k in range(a, q):
                if p <= a:
                    shapes = [(0,) * r + (1,) for r in range(k)]
                else:
                    shapes = [(0,) * k, (1,) * k]
                    shapes += [(j,) * r + (1-j,) for j in (0, 1) for r in range(1, k)]
                for h in shapes:
                    arities["block", a, p, h, k - len(h)] = k - len(h)

    s, t = {}, {}
    for key in arities:
        if key[0] == "P":
            p = key[1]
            if p+1 < L:
                s[key] = sym(register(p+1))
            elif direct:
                s[key] = branch_carry(q, sym(register(0)))
            else:
                s[key] = successor(q)
            t[key] = sym(key)
        else:
            s[key], t[key] = image(key)
    f = [high(start, 0, (0,) * q)]
    f.extend(high(start, 0, (0,) * j + (1,)) for j in reversed(range(q)))
    f.extend(low(r+1, 2**r) for r in reversed(range(m)))
    return arities, f, s, t


def run(m, q, eta=False, direct=True, start=0):
    arities, f, s, t = construction(m, q, eta, direct, start)
    ctx = {k: kind(a) for k, a in arities.items()}
    assert len(f) == m + q + 1
    header = sum(6 * a + 1 for a in arities.values())
    data = header
    for k in arities:
        for col in (s, t):
            ty, cost = inspect(col[k], ctx)
            assert ty == ctx[k]
            data += cost
        x, y = change(s[k], free=t), change(t[k], free=s)
        if x != y and normal(x) != normal(y):
            raise ValueError(("square", m, q, k))
    for a in f:
        ty, cost = inspect(a, ctx)
        assert ty == A
        data += cost
    left, right = f[0], arr(f[0], f[0])
    for z in f[1:]:
        left, right = arr(left, z), arr(z, right)
    U, V = change(left, free=s), change(right, free=t)
    assert normal(U) == normal(V)
    bill = data + 2*header + 3*inspect(U, ctx)[1] + inspect(V, ctx)[1] + 4
    return len(arities), data, bill


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the checks are enabled")
    cases = [(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (2, 3), (3, 3),
             (3, 4), (3, 5), (3, 6)]
    total, first = 0, 0
    for m, q in cases:
        count, data, bill = run(m, q)
        print(f"m={m} q={q}: {count} parameters, data {data}, bill {bill}", flush=True)
        assert run(m, q, eta=True, direct=False)[0] == count
        total += count
        if q:
            first += run(m, q, start=1)[0]
    print(f"PASS {total} open squares and {len(cases)} endpoint comparisons per version")
    print(f"PASS {first} open squares with the first bit exposed, {sum(q > 0 for _, q in cases)} cases")
    try:
        run(3, 5, eta=False, direct=False)
    except ValueError as err:
        print(f"Negative control (bare bits with arithmetic carry) rejected at {err.args[0]}")
    else:
        raise AssertionError("missing negative control")
