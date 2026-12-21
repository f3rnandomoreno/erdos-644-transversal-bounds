"""Check the P7 block covers for t = 157, independently of load estimates.

Each atom is the bit mask of all anchor edges containing one point. A block
option is the bit mask of all query blocks to which that point is assigned.
Each permitted endpoint choice is tested, including points outside all edges.
Only Python's standard library is needed.
"""

from itertools import combinations_with_replacement, product


def require(condition, message):
    if not condition:
        raise AssertionError(message)


class Family:
    def __init__(self, names):
        self.names = names
        self.full = (1 << len(names)) - 1
        self.atoms = set(range(self.full + 1))
        self.edges = [set(a for a in self.atoms if a & (1 << i))
                      for i in range(len(names))]

    def label(self, mask):
        return ''.join(n for i, n in enumerate(self.names) if mask & (1 << i)) or 'outside'

    def forbid(self, *empty_regions):
        self.atoms.difference_update(*empty_regions)


class Cover:
    def __init__(self, name, family, count):
        self.name = name
        self.family = family
        self.count = count
        self.fixed = [set() for _ in range(count)]
        self.splits = []
        self.products = None

    def put(self, region, blocks):
        for block in blocks:
            self.fixed[int(block) - 1].update(region)

    def split(self, region, *choices):
        require(len(self.splits) < 3 and 1 < len(choices) <= 3, 'rounding budget')
        for previous, _ in self.splits:
            require(not (previous & region & self.family.atoms), 'overlapping split regions')
        require(all(s and all(1 <= int(b) <= self.count for b in s) for s in choices),
                'invalid destination')
        self.splits.append((region, choices))

    def options(self, atom):
        fixed = sum(1 << i for i, region in enumerate(self.fixed) if atom in region)
        for region, choices in self.splits:
            if atom in region:
                return [fixed | sum(1 << (int(b) - 1) for b in choice) for choice in choices]
        return [fixed]

    def check(self):
        f = self.family
        require(f.full not in f.atoms and len(f.names) + self.count == 7, self.name)
        if len(self.splits) == 3:
            require(sum(len(row) == 2 for _, row in self.splits) >= 2, self.name)
        pairs = choices = 0
        for a, b in combinations_with_replacement(sorted(f.atoms), 2):
            if (a | b) != f.full:
                continue
            pairs += 1
            if self.products is not None:
                require(any((a in s and b in t) or (a in t and b in s)
                            for s, t in self.products),
                        (self.name, 'missing product', f.label(a), f.label(b)))
            for i, j in product(self.options(a), self.options(b)):
                choices += 1
                if not i & j:
                    raise Uncovered(self.name, f.label(a), f.label(b), i, j)
        require(pairs > 0, 'vacuous cover')
        return pairs, choices


class Uncovered(Exception):
    pass


def triple_names(f):
    b, c, e = f.edges[:3]
    f.forbid(b & c & e)
    return b & e, b & c, c & e, b - c - e, c - b - e, e - b - c


def three_anchors():
    f = Family('BCE')
    x, y, z, d, u, v = triple_names(f)
    doubles = (x, y, z)
    opposites = (u, v, d)
    star = Cover('Centre and three arms', f, 4)
    cyclic = Cover('Cyclic half blocks', f, 4)
    halves = [('12', '34'), ('13', '24'), ('14', '23')]
    for i, (double, private) in enumerate(zip(doubles, opposites)):
        arm = str(i + 1)
        star.put(double | private, arm)
        star.split(double, '4', ''.join(b for b in '123' if b != arm))
        # Each pair of regions is split only once.
        cyclic.split(double | opposites[(i - 1) % 3], *halves[i])
    return [star, cyclic]


def four_anchors(kind, swap=False, order="BCEK", name=None):
    f = Family(order)
    x, q, r, d, a, b = triple_names(f)  # a,b,d opposite x,q,r
    k = f.edges[3]
    if swap:
        q, r, b, d = r, q, d, b
    f.forbid(k & (q | r))
    h, ak, bk, dk = x & k, a & k, b & k, d & k
    cover = Cover((name or kind) + (' (swap)' if swap else ''), f, 3)
    cover.products = [(h, q | r | a), (x - h, ak), (q, bk), (r, dk)]
    put, split = cover.put, cover.split
    if kind == 'Separate products':
        f.forbid(h)
        put(x | ak, '1')
        put(q | bk, '2')
        put(r | dk, '3')
    elif kind == 'One overflowing product':
        f.forbid(h)
        split(x, '12', '13')
        split(ak, '1', '23')
        put(q | bk, '2')
        put(r | dk, '3')
    elif kind == 'I':
        put(x | ak, '3')
        put(h | q | bk, '1')
        put(h | r | dk, '2')
        split(a - k, '1', '2', '3')
    elif kind in ('II', 'III'):
        put(x | ak, '2')
        put(h | r | dk, '1')
        split(a - k, '1', '2')
        if kind == 'II':
            put(q, '13')
            split(bk, '1', '3')
        else:
            put(q, '3')
            split(q, '1', '2')
            put(bk, '3')
    elif kind == 'Both individual bounds in the middle lemma':
        put(h | q | bk, '1')
        put(h | r | dk, '2')
        put(x, '3')
        split(ak, '12', '3')
        split(x - h, '1', '2')
        split(a - k, '1', '2', '3')
    elif kind == 'Failed individual bound in the middle lemma':
        put(h | q | bk, '1')
        put(x | r | dk, '2')
        put(x, '3')
        split(ak, '2', '3')
        split(a - k, '1', '2', '3')
    elif kind == 'Large maximum, empty opposite trace':
        f.forbid(dk)
        put(h | q | bk, '1')
        put(x, '23')
        split(ak, '2', '3')
        split(r | (a - k), '1', '2', '3')
    else:
        raise ValueError(kind)
    return cover


def response(kind):
    f = Family('BCEGF' if kind == 'R1' else 'BCEF')
    x, y, z, d, u, v = triple_names(f)
    k = f.edges[-1]
    f.forbid(y & k)
    if kind == 'R1':
        g = f.edges[3]
        f.forbid(g & (y | d), g & k & (x | z))
        cover = Cover(kind, f, 2)
        cover.put(x | u | (z & (g | k)), '1')
        cover.put(y | (v & g & k) | (z & g), '2')
        cover.split(d & k, '1', '2')
        cover.products = [(x, u), (y, v & g & k), (z & g, d & k), (x, z & (g | k))]
    else:
        cover = Cover(kind, f, 3)
        if kind == 'R2':
            cover.put(y | (k & (x | z | v)), '1')
            cover.put(z | (x & k) | d, '2')
        elif kind == 'R3':
            cover.put(y | (k & (z | v)), '1')
            cover.put(z | (k & (x | d)), '2')
            cover.split(y, '2', '3')
            cover.split(d - k, '1', '2', '3')
        else:
            raise ValueError(kind)
        cover.put(x | u | (z & k), '3')
        b, c, _ = f.edges[:3]
        cover.products = [(x & k, c), (z & k, b), (x, u & k), (z, d & k), (y, v & k)]
    return cover


def charge(order):
    f = Family(order)
    x, y, z, d, u, v = triple_names(f)
    g, w = f.edges[-2:]
    f.forbid(g & (y | d), w & (x | u), w & z & g)
    cover = Cover('Charge ' + order, f, 2)
    cover.put(y | (v & g) | (z & g), '1')
    cover.put((y & w) | (x & g) | (z & (w | g)), '2')
    cover.split(d & w, '1', '2')
    cover.products = [(y & w, v & g), (y, v & g & w), (z & g, d & w),
                      (x & g, y & w), (z & g, y & w), (x & g, z & w)]
    return cover


def pivot(order):
    f = Family(order)
    b, e, a, w = f.edges
    x = b & e
    f.forbid(x & (a | w))
    m, n = b & a, e & a
    r, o = b - e - a, a - b - e
    cover = Cover('Pivot ' + order, f, 3)
    cover.put(n | r, '1')
    cover.put(m | (o & w), '23')
    cover.put(n & w, '2')
    cover.split(x, '2', '13')
    cover.split(e - x - (n & w), '2', '3')
    cover.products = [(n & w, b), (n, r & w), (m, e & w), (m & w, e), (x, o & w)]
    return cover


def negative(cover, block, atom, expected):
    f = cover.family
    mask = next(m for m in f.atoms if f.label(m) == atom)
    region = cover.fixed[block - 1]
    require(mask in region, ('mutation has no effect', atom))
    region.remove(mask)
    try:
        cover.check()
    except Uncovered as error:
        _, a, b, i, j = error.args
        require(atom in (a, b) and ((expected is None) or expected in (a, b)), error.args)
        print(f'  Detected missing block {block} for {atom}: {a}/{b}, masks {i:b}/{j:b}')
    else:
        raise AssertionError(('mutation went undetected', cover.name, atom))
    finally:
        region.add(mask)


def main():
    cases = three_anchors()
    for kind in ('Separate products', 'One overflowing product', 'I', 'II', 'III',
                 'Both individual bounds in the middle lemma', 'Failed individual bound in the middle lemma',
                 'Large maximum, empty opposite trace'):
        cases.extend(four_anchors(kind, swap) for swap in (False, True))
    cases.extend(response(kind) for kind in ('R1', 'R2', 'R3'))
    cases.extend(charge(order) for order in ('BCEGW', 'BECIW'))
    cases.extend(pivot(order) for order in ('BEIW', 'BCGW', 'BCFW'))
    total_pairs = total_choices = 0
    for case in cases:
        pairs, choices = case.check()
        total_pairs += pairs
        total_choices += choices
        print(f'{case.name:43} {pairs:3} pairs {choices:3} assignments')
    print(f'{len(cases)} covers passed, {total_pairs} pairs, {total_choices} assignments.')
    negative(four_anchors('I'), 3, 'BEK', None)
    negative(response('R1'), 2, 'CEG', 'BF')
    negative(response('R3'), 2, 'BEF', None)
    negative(charge('BCEGW'), 1, 'EGW', 'BC')
    negative(pivot('BEIW'), 2, 'EIW', 'BE')
    # The avoidance of XG by F is essential: restore precisely that atom.
    corrupted = response('R1')
    f = corrupted.family
    restored = next(m for m in range(f.full + 1) if f.label(m) == 'BEGF')
    require(restored not in f.atoms, 'avoidance mutation has no effect')
    f.atoms.add(restored)
    corrupted.products = None  # Test block coverage directly.
    try:
        corrupted.check()
    except Uncovered as error:
        require('BEGF' in error.args[1:3], error.args)
        print(f'  Detected broken R1 avoidance: {error.args[1]}/{error.args[2]}')
    else:
        raise AssertionError('broken R1 avoidance went undetected')


if __name__ == '__main__':
    main()
