#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Jeremy Lawrence, 2026. Developed with OpenAI Codex.
# Adapts table conventions and methods of @wcwishson (#269742) and
# @lastguru-net (#271492) from Left to Solve. See ../proof/NOTICE.
"""Independent integer replay of the nine-vertex part of the six-reference proof.

The Lean files are read as data only. No proof code or external solver runs.
The accompanying README explains the two traversals and the scope of each test.
"""
import argparse
from collections import Counter, defaultdict
from copy import deepcopy
from hashlib import sha256
from itertools import combinations, permutations, product
import json
from math import comb, factorial
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Replay requires active assertions. Run Python without -O.")

BASE = Path(__file__).resolve().parent
DATA = '66858e05918488e44cd56e6ef1cc886fb309a74b2c031ae376ab9b74e9bcf95d'
ORBIT = '7e0acd9e063da02cc72d169c9fa9f55b0a1bc636b3ce305dfa292d4358c90996'
BASELINE = '3fe50a90ffc1ee8de4151afc43d5883287ef87830311ae54c970b5989b57757b'


def info(*args):
    print(*args, flush=True)


def checked_json(name, expected):
    raw = (BASE / name).read_bytes()
    assert sha256(raw).hexdigest() == expected, name
    info(name, expected)
    return json.loads(raw)


def read(proof):
    """Read only the released literal formats, with no Lean execution."""
    def source(module):
        return (proof / 'lean' / (module + '.lean')).read_text(encoding='utf8')

    src = '\n'.join(map(source, ['USampleBasis', 'UCovers9', 'UGrams', 'UData',
                                 'URules', 'UMargin']))
    intervals = []
    for i in range(16):
        for name, lo, hi in re.findall(
            r'^lemma batch(\d+) : part strongCheck (\d+) (\d+) = true',
            source(f'UBlock{i}'), re.M
        ):
            assert name == lo and int(lo) < int(hi)
            intervals.append(range(int(lo), int(hi)))
    assert len(intervals) == 128
    assert [i for part in intervals for i in part] == list(range(1897))
    info('comparison intervals', len(intervals), 'cover indices 0 through 1896 exactly once')

    def word(name):
        (val,) = re.findall(r"^def "+name+r" : ℕ := (0x[0-9a-fA-F]+)$", src, re.M)
        return int(val, 16)
    def table(name, width, n):
        val = word(name)
        assert val.bit_length() <= width*n
        return tuple(val>>(width*i) & (2**width-1) for i in range(n))
    catalog = {}
    for n in range(10):
        name = 'cat'+str(n)
        nc = max(1, (word(name).bit_length()+35)//36)
        catalog[n] = [unpack(n, z) for z in table(name, 36, nc)]
    roots = {}
    for k in (3, 5):
        (v,) = re.findall(r"^def roots"+str(k)+r" : List ℕ := \[([0-9, ]+)\]$", src, re.M)
        roots[k] = [unpack(k, int(z)) for z in v.split(',')]
    roots[7] = catalog[7]
    return table, catalog, roots, word, src


def unpack(n, v):
    adj = [0]*n
    for j in range(n):
        u = v & (2**j-1)
        adj[j] |= u
        for i in range(j):
            if u>>i&1:
                adj[i] |= 2**j
        v >>= j
    assert not v
    return tuple(adj)


def encode(g, p):
    w = 0
    for j in range(len(p)-1, 0, -1):
        a = g[p[j]]
        for i in range(j-1, -1, -1):
            w = w*2+((a>>p[i])&1)
    return w


def gather(a, p):
    """Restrict the bitset a to the vertices p in the stated order."""
    v = 0
    for i in reversed(p):
        v = v*2+(a>>i&1)
    return v


def label(g, p):
    return tuple(gather(g[i], p) for i in p)


def attachments(g):
    # Recursive insertion produces exactly all independent neighborhoods.
    v = [0]
    for i, links in enumerate(g):
        bit = 1<<i
        v.extend([x+bit for x in v if not x&links])
    assert v == [x for x in range(1<<len(g)) if all(not r&x for i, r in enumerate(g) if x>>i&1)]
    return v


def extend(g, x):
    assert 0 <= x < 1<<len(g)
    return tuple(a+((x>>i&1)<<len(g)) for i, a in enumerate(g))+(x,)


def props(g):
    assert label(g, range(len(g))) == g
    for i, a in enumerate(g):
        assert not a>>i&1
        for j, b in enumerate(g):
            if a>>j&1:
                assert b>>i&1 and not a&b


def colors(g):
    """Per-vertex histogram of adjacent degrees, used only to prune isomorphisms."""
    powers = [1<<(4*a.bit_count()) for a in g]
    return tuple(sum(powers[j] for j in range(len(g)) if a>>j&1) for a in g)


def maps(g, h, c, d):
    # Enumerate all bijections g → h, choosing least ambiguous vertices first.
    choices = [[j for j, y in enumerate(d) if y == x] for x in c]
    seq = sorted(range(len(g)), key=lambda i: len(choices[i]))
    order = [-1]*len(g)
    def visit(k, used):
        if k == len(seq):
            yield tuple(order)
            return
        i = seq[k]
        for v in choices[i]:
            if used>>v&1:
                continue
            for l in range(k):
                j = seq[l]
                if (g[i]>>j^h[v]>>order[j])&1:
                    break
            else:
                order[i] = v
                yield from visit(k+1, used|1<<v)
    return visit(0, 0)


class Index:
    def __init__(self, graphs):
        self.reps = graphs
        self.buckets = defaultdict(list)
        for i, g in enumerate(graphs):
            props(g)
            assert self.find(g) is None
            c = colors(g)
            self.buckets[tuple(sorted(c))].append((i, g, c))
    def find(self, h):
        d = colors(h)
        for i, g, c in self.buckets.get(tuple(sorted(d)), ()):
            p = next(maps(g, h, c, d), None)
            if p is not None:
                assert len(set(p)) == len(g) and label(h, p) == g
                return i, p
        return None


def cover(cat):
    indices = {}
    for n, graphs in cat.items():
        lookup = indices[n] = Index(graphs)
        if n == 0:
            assert graphs == [()]
            continue
        seen = Counter()
        for g in cat[n-1]:
            for mask in attachments(g):
                i, p = lookup.find(extend(g, mask))
                seen[i] += 1
        assert len(seen) == len(graphs)
        info('order', n, 'independent extensions', sum(seen.values()), 'classes', len(seen))
    return indices


def groups(roots, indices):
    aut = {}
    for k, graphs in roots.items():
        assert sorted(indices[k].find(g)[0] for g in graphs) == list(range(len(indices[k].reps)))
        for t, g in enumerate(graphs):
            c = colors(g)
            group = list(maps(g, g, c, c))
            # All k! permutations, compared independently even for k=7.
            z = encode(g, range(k))
            assert sorted(group) == [p for p in permutations(range(k)) if encode(g, p) == z]
            aut[k, t] = group
        info('root order', k, 'total autos', sum(len(aut[k, t]) for t in range(len(graphs))))
    return aut


def flags(table, roots, aut):
    F3 = table('mapThree', 11, 12288)
    F5 = table('mapFive', 11, 16384)
    rank = table('rankFive', 5, 448)
    start = table('startFive', 14, 14)
    dim = table('dimFive', 6, 14)
    def flag(k, t, m, e):
        if k == 3:
            x, y, z = m
            return F3[(t<<12)|(e<<9)|(z<<6)|(y<<3)|x]
        x, y = m
        return F5[start[t]+rank[t*32+x]+dim[t]*(rank[t*32+y]+dim[t]*e)]
    for k in (3, 5):
        n = (9-k)//2
        count = 0
        for t, g in enumerate(roots[k]):
            moves = [[gather(i, p) for i in range(2**k)] for p in aut[k, t]]
            for e in range(2**comb(n, 2)):
                h = unpack(n, e)
                perms = [(p, encode(h, p)) for p in permutations(range(n))]
                for m in product(range(2**k), repeat=n):
                    count += 1
                    val = flag(k, t, m, e)
                    assert 0 <= val <= 1284
                    for q in moves:
                        assert flag(k, t, tuple(q[x] for x in m), e) == val
                    for p, v in perms:
                        assert flag(k, t, tuple(m[i] for i in p), v) == val
        info('root order', k, 'flags checked under all root/exterior symmetries', count)
    return flag

SCALE = {3: 9313920, 5: 11491200}
def overlap(k, table):
    pieces = list(combinations(range(9-k), (9-k)//2))
    norm = SCALE[k]
    wt = table('wt'+str(k), 36, len(pieces)**2)
    pairs = []
    for i, a in enumerate(pieces):
        for j, b in enumerate(pieces):
            size = len(set(a)|set(b))
            ways = comb(25-k-size, 9-k-size)
            value = wt[len(pieces)*i+j]
            assert ways*value == factorial(9)*comb(25-k, 9-k)
            assert value%norm == 0
            pairs.append((i, j, value//norm))
    info('ordered flag pairs', k, len(pairs), 'including identical and overlapping choices')
    return pieces, pairs


def presentations(cat, roots, table, src):
    """Inspect every inflation coefficient and every legal root ordering."""
    code = src.split('def inflate (m : ℕ) :=', 1)[1].split('def aug ', 1)[0]
    coefficients = [(int(i), int(x, 16)) for x, i in re.findall(
        r'Nat\.mul (0x[0-9a-f]+) \(rawField m 1 1 (\d+)\)', code)]
    assert sorted(i for i, _ in coefficients) == list(range(36))
    for graph in cat[9]:
        m = encode(graph, range(9))
        matrix = sum(v for i, v in coefficients if (m >> i) & 1)
        assert matrix == sum(x << (9*i) for i, x in enumerate(graph))

    def permutation(v, n):
        p = tuple((v >> (4*j)) & 15 for j in range(n))
        assert sorted(p) == list(range(n))
        return p

    for k in (3, 5):
        n = comb(9, k)
        bases = table(f'base{k}', 36, n)
        subsets = table(f'subs{k}', 9, n)
        for base, expected in zip(bases, subsets):
            p = permutation(base, 9)
            assert sum(1 << i for i in p[: k]) == expected
        assert sorted(subsets) == [m for m in range(512) if m.bit_count() == k]

        width = 1 << comb(k, 2)
        orders = table(f'ord{k}', 4*k, width)
        tags = table(f'tags{k}', 4, width)
        legal = 0
        for i in range(width):
            h = unpack(k, i)
            if any(x & y for x in h for j, y in enumerate(h) if (x >> j) & 1):
                continue
            p = permutation(orders[i], k)
            t = tags[encode(h, p)]
            assert t < len(roots[k]) and label(h, p) == roots[k][t]
            legal += 1
        info('root order', k, 'subsets', n, 'labeled triangle-free presentations', legal)


def orbit(table, src):
    """Rebuild the compact orbit record from its packed lanes in UData."""
    tree = src[src.index('def page ('): src.index('def packet (')]
    tokens = iter(re.findall(r'(?<=i < )\d+|0x\w+', tree))

    def branch(lo, hi):
        token = next(tokens)
        if token.startswith('0x'):
            assert hi-lo == 16
            return [int(token, 16)]
        k = int(token)
        assert lo < k < hi and k % 16 == 0
        return branch(lo, k) + branch(k, hi)

    pages = branch(0, 720)
    assert next(tokens, None) is None and len(pages) == 45
    assert all(p.bit_length() <= 16*2176 for p in pages)
    assert pages[-1].bit_length() <= 2*2176
    values = [(pages[i//16] >> (2176*(i%16))) & ((1 << 2176)-1)
              for i in range(706)]
    obj = dict(head=table('cHead', 9, 448), keys=table('cKeys', 20, 5504),
               data=values, orders=table('positions', 9, 4*706))
    digest = sha256(json.dumps(obj, separators=(',', ':')).encode()).hexdigest()
    assert digest == ORBIT
    info('reconstructed orbit', digest)
    return obj


def gram_check(squares, table, word, src):
    """Compare signed square rows and the biased integer lanes used in Lean."""
    q = int(re.search(r'^def limb .*?Nat\.mul (\d+) i', src, re.M)[1])
    n, twice = map(int, re.search(
        r'^def good .+?eachBelow (\d+) .+? == (\d+)$', src, re.M).groups())
    off, mask = re.search(r'^def product .+?\) (\d+)\) (0x[0-9a-f]+)$',
                          src, re.M).groups()
    assert (q, n, twice) == (80, 34, 1 << 29)
    assert q*(n-1) == int(off) and int(mask, 16) == (1 << q)-1
    bias = twice//2
    center = n*bias*bias
    assert f'def gram (x y : ℕ) : ℤ := {center} - (product x y : ℤ)' in src
    for k, size in [(3, 20), (5, 6)]:
        mass = sum(table(f'wt{k}', 36, size**2))
        assert word(f'balance{k}') == mass*center
        assert mass % SCALE[k] == 0
        assert (mass // SCALE[k])*n*twice**2 < 1 << q

    target = [[] for _ in range(1285)]
    labels = {}
    for k, t, start, row, scale in squares:
        assert scale == 2*SCALE[k]
        for j, v in enumerate(row, start):
            target[j].append(v)
            assert labels.setdefault(j, (k, t)) == (k, t)
    pages = [word(f'page{i}') for i in range(81)]
    width = q*n
    assert all(p.bit_length() <= 16*width for p in pages)
    assert pages[-1].bit_length() <= 5*width
    values = [(pages[i//16] >> ((i%16)*width)) & ((1 << width)-1)
              for i in range(1285)]

    def check(i, x):
        lanes = [((x >> (j*q)) & ((1 << q)-1))-bias for j in range(n)]
        assert all(abs(c) <= bias for c in lanes)
        assert lanes[: n//2] == target[i] + [0]*(n//2-len(target[i]))
        assert lanes == [-y for y in reversed(lanes)]

    groups = defaultdict(list)
    for i, x in enumerate(values):
        check(i, x)
        if i in labels:
            groups[labels[i]].append(i)
    pairs = 0
    for ids in groups.values():
        for a, i in enumerate(ids):
            for j in ids[a:]:
                product_lane = ((values[i]*values[j]) >> int(off)) & int(mask, 16)
                assert center-product_lane == 2*sum(x*y for x, y in zip(target[i], target[j]))
                pairs += 1
    info('packed vectors', len(values), 'same-type unordered products', pairs)
    for pos in (0, q, q*(n-1)):
        try:
            check(1, values[1] ^ (1 << pos))
        except AssertionError:
            continue
        raise AssertionError('accepted damaged vector')
    info('correct rejection of three corrupted vectors')


# Signed, uncompressed certificate. Colors are indexed by seven-bit masks.
def parse_cut(roots, legal, row):
    assert all(type(v) is int for v in row)
    t, *rule, w = row
    assert 0 <= t < len(roots) and w > 0
    g = roots[t]
    assert rule
    if rule[0] in (-1, -2):
        if rule[0] == -1:
            _, i, r = rule
            assert i in range(7)
            values = {m: (m>>i&1) for m in legal[t]}
        else:
            _, r, *vals = rule
            assert len(vals) == len(legal[t])
            values = dict(zip(legal[t], vals))
        return (rule[0], w, r, values)
    j = None
    if rule[0] == -3:
        _, j, c, f = rule
        assert j in range(7)
    else:
        c, f = rule
    assert c in range(128) and 0 <= f < 1<<128
    fixed = [(c>>i)&1 for i in range(7)]
    palette = {x: (f>>x)&1 for x in legal[t]}
    if j is None:
        # Test all complete exterior classes, including the omitted root itself.
        valid = []
        for omit in range(7):
            keep = 127^(1<<omit)
            classes = {g[omit]: fixed[omit]}
            if all(classes.setdefault(x&keep, y) == y for x, y in palette.items()):
                valid.append(omit)
        assert valid, 'no coordinate may be erased'
    internal = sum((g[u]>>v&1) for u, v in combinations(range(7), 2) if fixed[u] == fixed[v])
    attach = {x: sum(x>>i&1 for i in range(7) if fixed[i] == spin) for x, spin in palette.items()}
    if j is None:
        return (0, w, internal, palette, attach, tuple(valid))
    # Under no six-root success and beta>=24, charging 2 undirected losses per
    # distinct unordered collision suffices. All seven-root masks remain allowed.
    keep = 127^(1<<j)
    hit = {x: int((x&keep) == g[j] and spin != fixed[j]) for x, spin in palette.items()}
    return (-3, w, internal, palette, attach, keep, hit)


def parse_square(roots, row):
    k, t, start, v, w = row
    assert all(type(i) is int for i in [k, t, start, w, *v])
    assert k in (3, 5) and t in range(len(roots[k])) and w == 2*SCALE[k]
    assert start >= 0 and v and start+len(v) <= 1285
    return k, t, start, v, w


def mutant_tests(roots, legal, squares, cuts):
    trial = deepcopy(cuts[0])
    trial[-1] = -1
    cases = [('negative weight', trial), ('erasable only on root-exterior toggles', [0, 127, 0, 1]),
        ('erasable only at omitted vertex', [0, 0, 1<<127, 1]), ('out-of-range coordinate', [0, -3, 7, 0, 0, 1]),
        ('missing signed histogram entries', [0, -2, 0, 1, 1]), ('noninteger degree', [0, -1, 0, 'x', 1])]
    for name, row in cases:
        try:
            parse_cut(roots[7], legal, row)
        except AssertionError:
            info('correct rejection', name)
        else:
            raise AssertionError('accepted bad row')
    sq = deepcopy(squares[0])
    sq[-1] += 1
    try:
        parse_square(roots, sq)
    except AssertionError:
        info('correct rejection', 'bad square normalization')
    else:
        raise AssertionError('accepted bad square')


def grams(roots, squares):
    blocks = {}
    for row in squares:
        k, t, start, v, w = parse_square(roots, row)
        key = (k, t)
        if key not in blocks:
            blocks[key] = (start, [[0]*len(v) for _ in v])
        base, a = blocks[key]
        assert base == start and len(a) == len(v)
        # Direct signed Gram sum. No packed dot products, FFT or machine words.
        for x, b in zip(v, a):
            wx = w*x
            if wx:
                for j, y in enumerate(v):
                    b[j] += wx*y
    info('square vectors', len(squares), 'active blocks', len(blocks))
    return blocks


def squares_for(k, gs, roots, blocks, flag, table):
    # Fixed root correspondence. Exhaustive symmetries in flags() ensure independence.
    iso = {}
    for t, g in enumerate(roots[k]):
        for p in permutations(range(k)):
            h = label(g, p)
            q = tuple(p.index(i) for i in range(k))
            assert label(h, q) == g
            iso[h] = (t, q)
    regions = [(r, tuple(i for i in range(9) if i not in r)) for r in combinations(range(9), k)]
    pieces, pairs = overlap(k, table)
    out = []
    flags_seen = Counter()
    for g in gs:
        total = 0
        for r, o in regions:
            t, p = iso[label(g, r)]
            if (k, t) not in blocks:
                continue
            order = tuple(r[v] for v in p)
            masks = [gather(g[i], order) for i in o]
            base, M = blocks[k, t]
            ids = []
            for subset in pieces:
                v = flag(k, t, tuple(masks[i] for i in subset), encode(g, tuple(o[i] for i in subset)))
                assert 0 <= v-base < len(M)
                ids.append(v-base)
            flags_seen[t] += len(ids)
            # Ordered pairs, including repeated choices and proper overlaps.
            total += sum(M[ids[i]][ids[j]]*z for i, j, z in pairs)
        out.append(total)
    info('square order', k, 'flags', sum(flags_seen.values()), 'range', min(out), max(out))
    return out


def evaluate(rows, x, y, e):
    ans = [0]*5
    for row in rows:
        tag, w = row[: 2]
        if tag in (-1, -2):
            _, _, k, z = row
            a, b = z[x], z[y]
            # Direct polarization (S-k)(S-k-1) for S=sum over the 18 exterior vertices.
            diag = a*(a-1-2*k)+b*(b-1-2*k)
            ans[3 if tag == -1 else 4] += w*(k*(k+1)+9*diag+306*a*b)
        else:
            _, _, inside, f, d = row[: 5]
            different = f[x] != f[y] # whether the two colors differ
            base = inside-26+9*(d[x]+d[y])+153*e*int(not different)
            ans[0 if tag == 0 else 1] += 2*w*base
            if tag == -3:
                keep, hit = row[5:]
                pair = int((x&keep) == (y&keep) and different)
                ans[2] += 4*w*(9*(hit[x]+hit[y])+153*pair)
    return ans


def cuts_by_extensions(roots, cat, aut, indices, packets, legal):
    # Reverse traversal. For a seven type F, attach two labeled exterior
    # vertices. Each resulting H' is matched to its nine class H in |Aut H|
    # ways. Every embedding F→H occurs exactly twice over the ordered triples.
    n = len(cat[9])
    A = []
    for h in cat[9]:
        c = colors(h)
        A.append(sum(1 for _ in maps(h, h, c, c)))
    info('order-nine automorphisms', sum(A), 'largest', max(A))
    vals = [[0]*5 for _ in range(n)]
    seen = [Counter() for _ in range(n)]
    num = 0
    for t, F in enumerate(roots[7]):
        for x in legal[t]:
            gx = extend(F, x)
            for y in legal[t]:
                for e in range(1 if x&y else 2):
                    child = extend(gx, y+128*e)
                    i, p = indices[9].find(child)
                    num += 1
                    seen[i][t] += A[i]
                    additions = evaluate(packets[t], x, y, e)
                    for j, a in enumerate(additions):
                        # Aggregate at twice the target count. No orbit divisions yet.
                        vals[i][j] += A[i]*a
    # Compare every (H,t) multiplicity to a second count choosing seven positions.
    direct = Counter()
    for i, h in enumerate(cat[9]):
        counts = Counter()
        for r in combinations(range(9), 7):
            t, p = indices[7].find(label(h, r))
            counts[t] += 2*len(aut[7, t])
            direct[t] += 1
        assert counts == seen[i]
        assert all(a%2 == 0 for a in vals[i])
    info('labeled seven-to-nine extensions', num, 'direct subsets', sum(direct.values()),
         'root embeddings', sum(sum(c.values()) for c in seen)//2)
    # Multiply the complete cut + moment block by a positive factor 72.
    return [[72*(a//2) for a in row] for row in vals]


# Compact certificate. Each lookup uses a five-root type and two ordered roots.
def unpack_row(g, z):
    assert type(z) is int and 0 < z < 1<<2176 and z>>2069 > 0
    top = z>>2048
    h = top%(1<<20)
    typ = top>>20&1
    w = top>>21
    vec = tuple(z>>(16*x)&65535 for x in range(128))
    if typ == 0:
        return typ, w, h, vec
    assert h>>13 == 0
    c = h>>6
    interior = sum(g[i]>>j&1 for i, j in permutations(range(7), 2) if not (c>>i^c>>j)&1)
    assert h%64 == interior
    for m, lane in enumerate(vec):
        f = lane&1
        ordinary = sum(m>>j&1 for j in range(7) if f == (c>>j&1))
        collision = ((m&63) == g[6] and f != (c>>6&1))
        assert (lane>>1) == ordinary+2*collision
    return typ, w, h, vec


def extract(roots, d):
    assert set(d) == {'head', 'keys', 'data', 'orders'}
    head, keys, zs, orders = (d[a] for a in ('head', 'keys', 'data', 'orders'))
    assert len(head) == 448 and len(keys)%64 == 0 and len(orders) == 4*len(zs)
    assert all(type(k) is int and 0 <= k < len(keys)//64 for k in head)
    assert all(type(k) is int and k >= 0 for k in keys)
    assert all(type(k) is int and 0 <= k < 512 for k in orders)
    entries = {}
    index = {}
    seen = []
    counts = Counter()
    for t, g in enumerate(roots):
        for a, b, e in product(range(32), range(32), range(2)):
            v = keys[64*head[t*32+a]+32*e+b]
            if not v:
                continue
            st, n = divmod(v, 512)
            assert n > 0 and st+n <= len(zs)
            H = extend(extend(g, a), b+32*e)
            props(H)
            contents = [unpack_row(H, zs[i]) for i in range(st, st+n)]
            seen.extend(range(st, st+n))
            entries[t, a, b, e] = contents
            index[t, a, b, e] = st
            counts.update(row[0] for row in contents)
    assert sorted(seen) == list(range(len(zs)))
    info('all packed keys', 14*32*32*2, 'nonempty', len(entries), 'rows', sorted(counts.items()), 'largest width', max(map(len, entries.values())))
    return entries, index, orders


def remap(row, perm):
    tag, w, h, v = row
    if tag:
        h = h%64+64*perm[h//64]
    inv = [0]*128
    for i, j in enumerate(perm):
        inv[j] = v[i]
    return tag, w, h, tuple(inv)


def autocheck(roots, entries, index, orders, table):
    moves = table('moves', 5, 14*64)
    total = 0
    for t, g in enumerate(roots):
        allmaps = []
        for p in permutations(range(5)):
            if label(g, p) == g:
                allmaps.append([gather(m, p)+(m&96) for m in range(128)])
        gens = []
        for gen in range(2):
            first = 64*t+32*gen
            seq = [moves[first+x%32]+(x&96) for x in range(128)]
            assert seq in allmaps
            gens.append(seq)
        for a, b, e in product(range(32), range(32), range(2)):
            lab = (t, a, b, e)
            original = entries.get(lab, ())
            for p in allmaps:
                target = entries.get((t, p[a], p[b], e), ())
                assert len(target) == len(original)
                if original:
                    total += 1
                    assert sorted(target) == sorted(remap(r, p) for r in original)
            if not original:
                continue
            st = index[lab]
            for i, p in enumerate(gens):
                target = entries[t, p[a], p[b], e]
                for j, r in enumerate(original):
                    dest = orders[4*(st+j)+i]
                    assert dest < len(target)
                    assert remap(r, p) == target[dest]
                    assert orders[4*(st+dest)+i+2] == j
    info('nonempty key checks under all 5-root automorphisms', total, 'including both generator inverses')


def basis(roots):
    lookup = {}
    for t, g in enumerate(roots):
        for p in permutations(range(5)):
            q = tuple(p.index(i) for i in range(5))
            h = label(g, p)
            rec = (t, q)
            if h not in lookup:
                lookup[h] = rec
            assert lookup[h][0] == t and label(h, q) == g
    return lookup


def sample(rows, x, y, e):
    """Recompute the natural-number evaluation including both offsets."""
    earned, owed = 0, 0
    for kind, weight, h, lanes in rows:
        u, v = lanes[x], lanes[y]
        if kind:
            if (u ^ v) & 1:
                charge = 2 if x % 64 == y % 64 else 0
            else:
                charge = e
            earned += weight * (h % 64 + 18*(u//2 + v//2) + 306*charge)
            owed += weight * 52
        else:
            assert u + v <= 131070
            poly = 306*u*v + h*(h+1) + 9*(u*u + v*v + (2*h+1)*(131070-u-v))
            earned += weight * poly
            owed += weight * (9*(2*h+1)*131070)
    return earned - owed


def recalc(gs, lookup, entries):
    places = [(r, [i for i in range(9) if i not in r]) for r in combinations(range(9), 5)]
    options = [(i, j, *[u for u in range(4) if u != i and u != j]) for i, j in permutations(range(4), 2)]
    terms = 0
    scores = []
    for g in gs:
        total = 0
        for r, ex in places:
            t, q = lookup[label(g, r)]
            base = [r[j] for j in q]
            bits = [gather(g[v], base) for v in ex]
            for i, j, l, n in options:
                a, b = ex[i], ex[j]
                rows = entries.get((t, bits[i], bits[j], g[a]>>b&1))
                if not rows:
                    continue
                x, y = ex[l], ex[n]
                mx = bits[l]+32*(g[x]>>a&1)+64*(g[x]>>b&1)
                my = bits[n]+32*(g[y]>>a&1)+64*(g[y]>>b&1)
                total += sample(rows, mx, my, g[x]>>y&1)
                terms += len(rows)
        scores.append(72*total)
    info('ordered 5+1+1 choices', len(gs)*len(places)*len(options), 'row occurrences', terms)
    return scores


def transfer(roots, legal, rows, raw):
    """Additional 25-vertex consistency tests. These are neither proof nor exhaustive."""
    # A fixed integer sequence makes this diagnostic reproducible.
    state = 20261213

    def draw(m):
        nonlocal state
        state = 48271 * state % 2147483647
        return state % m

    counts = Counter()
    for t, g in enumerate(roots[7]):
        for experiment in range(6):
            ext = legal[t]
            masks = [ext[draw(len(ext))] for _ in range(18)]
            if experiment == 0:
                masks = [0]*18
            if experiment == 1:
                masks = [ext[draw(len(ext))]]*18
            if experiment in (2, 3):
                # Include every root's own neighborhood and the root singleton.
                # Their union is invalid as soon as the root has any neighbor.
                masks[: 14] = [v for i, m in enumerate(g) for v in (m, 1<<i)]
                assert all(m in ext for m in masks)
            if experiment == 4:
                masks = [(1<<i)%128 for i in range(7)]+[0]*11
            h = g
            for j, x in enumerate(masks):
                # Build exterior neighbors greedily independent to preserve TF.
                q = x
                for i in range(7, 7+j):
                    if not h[i]&q and draw(2):
                        q |= 1<<i
                h = extend(h, q)
            props(h)
            pairs = [(masks[a-7], masks[b-7], h[a]>>b&1) for a, b in combinations(range(7, 25), 2)]
            assert len(pairs) == 153
            counts['graphs'] += 1
            for row in rows[t]:
                tag, w = row[: 2]
                direct = [0]*5
                counts['row tests'] += 1
                if tag in (-1, -2):
                    _, _, k, z = row
                    S = sum(z[a] for a in masks)
                    direct[3 if tag == -1 else 4] = (S-k)*(S-k-1)
                    assert min(direct) >= 0
                else:
                    _, _, _, f = row[: 4]
                    co = raw[id(row)][-3]
                    color = [co>>i&1 for i in range(7)]+[f[a] for a in masks]
                    cost = sum(h[i]>>j&1 for i, j in permutations(range(25), 2) if color[i] == color[j])
                    direct[0 if tag == 0 else 1] = cost-52
                    for omit in (row[-1] if tag == 0 else [raw[id(row)][2]]):
                        keep = set(range(7))-{omit}
                        outsiders = sorted(set(range(25))-keep)
                        hits = sum(color[a] != color[b] and all((h[a]>>i&1) == (h[b]>>i&1) for i in keep)
                                 for a, b in combinations(outsiders, 2))
                        if tag == 0:
                            assert hits == 0
                        else:
                            direct[2] = 4*hits
                            if hits:
                                counts['positive charges'] += 1
                sample = list(map(sum, zip(*(evaluate([row], *p) for p in pairs))))
                assert sample == [153*w*a for a in direct]
                counts['local pair row tests'] += 153
    info('transfer', sorted(counts.items()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proof', type=Path, default=BASE.parent / 'proof',
                        help='directory containing lean/ (default ../proof next to integers/)')
    args = parser.parse_args()
    table, cat, roots, word, src = read(args.proof)
    assert list(map(len, cat.values())) == [1, 1, 2, 3, 7, 14, 38, 107, 410, 1897]
    data = checked_json('whole9.json', DATA)
    assert set(data) == {'power', 'squares', 'cuts'} and data['power'] == 118
    indices = cover(cat)
    aut = groups(roots, indices)
    presentations(cat, roots, table, src)
    flag = flags(table, roots, aut)
    legal = [attachments(g) for g in roots[7]]
    mutant_tests(roots, legal, data['squares'], data['cuts'])
    gram_check(data['squares'], table, word, src)
    packets, raw = defaultdict(list), {}
    for record in data['cuts']:
        row = parse_cut(roots[7], legal, record)
        raw[id(row)] = record
        packets[record[0]].append(row)
    assert len(data['cuts']) == 506 and len(data['squares']) == 104
    hist = Counter(r[0] for s in packets.values() for r in s)
    info('unpacked rules by tag', sorted(hist.items()))
    transfer(roots, legal, packets, raw)
    parts = cuts_by_extensions(roots, cat, aut, indices, packets, legal)
    blocks = grams(roots, data['squares'])
    sq3 = squares_for(3, cat[9], roots, blocks, flag, table)
    sq5 = squares_for(5, cat[9], roots, blocks, flag, table)

    # Independently recompute the same cut and moment contributions in a
    # different order from the literal packets. Never consult recorded scores.
    compact = orbit(table, src)
    entries, index, orders = extract(roots[5], compact)
    autocheck(roots[5], entries, index, orders, table)
    for (t, a, b, e), start in index.items():
        h = extend(extend(roots[5][t], a), b + 32*e)
        for j, row in enumerate(entries[t, a, b, e]):
            if not row[0]:
                continue
            for bit in (2048, 1):
                try:
                    unpack_row(h, compact['data'][start+j] ^ (1 << bit))
                except AssertionError:
                    continue
                raise AssertionError('accepted damaged loss or attachment')
            info('correct rejection of damaged internal loss and adjusted attachment')
            break
        else:
            continue
        break
    else:
        raise AssertionError('no cut packets')

    cut = recalc(cat[9], basis(roots[5]), entries)
    assert cut == list(map(sum, parts))
    info('cut and moment comparisons agree', len(cut))
    scores = [a+b+c for a, b, c in zip(sq3, sq5, cut)]
    margin = int(re.search(r'^def margin : ℕ := (\d+)$', src, re.M)[1])
    assert len(scores) == 1897 and margin > 0 and max(scores) == -margin
    info('scores', len(scores), 'maximum', max(scores), 'index', scores.index(max(scores)),
         'minimum', min(scores), 'index', scores.index(min(scores)))
    reference = checked_json('whole9scores.json', BASELINE)
    assert all(type(x) is int for x in reference) and reference == scores
    info('PASS. All 1897 scores match exactly and are strictly negative.')


if __name__ == '__main__':
    main()
