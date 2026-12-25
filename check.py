"""Exhaustive tests with finite tables, hitting sets, packing and minimax."""
from functools import lru_cache
from itertools import product


def diff(x, y):
    return sum(1 << j for j, pair in enumerate(zip(x, y)) if pair[0] != pair[1])


@lru_cache(None)
def geometry(n):
    words = list(product((0, 1, 2), repeat=n))  # 2 means erased
    masks = [sum(1 << j for j, a in enumerate(x) if a == 2) for x in words]
    # Each word corresponds to a bit set of truth-table positions.
    faces = [sum(1 << i for i, v in enumerate(product((0, 1), repeat=n))
                 if all(a in (b, 2) for a, b in zip(x, v))) for x in words]
    distances = [[diff(x, y) for y in words] for x in words]
    groups = [[sum(1 << i for i, x in enumerate(words) if x[j] == a)
               for a in range(3)] for j in range(n)]
    return masks, faces, distances, groups


@lru_cache(None)
def local(n, changes):
    # Filter the family of hitting sets and build all packable unions.
    hit = list(range(1 << n))
    pack = {0: 0}
    s = 0
    for b in changes:
        s += (b & (b-1) == 0)
        hit = [h for h in hit if h & b]
        for h, count in tuple(pack.items()):
            if not h & b:
                pack[h | b] = max(pack.get(h | b, 0), 1 + count)
    return s, max(pack.values()), min(bin(h).count("1") for h in hit)


def measures(n, rows, values, distances):
    by_point = [local(n, frozenset(distances[i][j] for j in rows
                                   if values[i] != values[j])) for i in rows]
    return tuple(map(max, zip(*by_point)))


def depth(rows, values, groups):
    classes = [sum(1 << i for i in rows if values[i] == b) for b in range(3)]

    @lru_cache(None)
    def optimal(possible):
        if any(possible & c == possible for c in classes):
            return 0
        return 1 + min(max(optimal(possible & a) for a in partition)
                       for partition in groups
                       if all(possible & a != possible for a in partition))

    return optimal(sum(classes))


def examine(n, truth, families):
    masks, faces, distances, groups = geometry(n)
    values = [0 if not truth & f else 1 if truth & f == f else 2 for f in faces]
    slices = {}
    for u in set(masks):
        rows = [i for i, a in enumerate(masks) if a == u]
        pair = [measures(n, rows, [v == b for v in values], distances) for b in (0, 1)]
        slices[u] = tuple(map(max, zip(*pair)))
    for allowed in families:
        legal = [i for i, a in enumerate(masks) if a in allowed]
        s, bs, c = measures(n, legal, values, distances)
        d = depth(legal, values, groups)
        base = tuple(map(max, zip(*(slices[u] for u in allowed))))
        assert all(a <= b <= 2*a for a, b in zip(base, (s, bs, c)))
        assert s <= bs <= c <= d <= 2*base[2]*bs
        assert bs <= 2*s**4 and c <= 2*s**5 and d <= 4*s**9
        k = max(bin(u).count("1") for u in allowed)
        if allowed == {u for u in range(1 << n) if bin(u).count("1") <= k}:
            assert c <= 2*max(s, n-k-1)
        yield base, (s, bs, c, d)


def downsets(n):
    for bits in range(1, 1 << (1 << n), 2):
        masks = {i for i in range(1 << n) if bits >> i & 1}
        if all((a & ~(1 << j)) in masks for a in masks for j in range(n)):
            yield masks


def main():
    if not __debug__:
        raise SystemExit("Run without -O")
    total = 0
    for n in (1, 2, 3):
        families = list(downsets(n))
        count = sum(1 for truth in range(1 << (1 << n))
                    for _ in examine(n, truth, families))
        print("Variables, promises, cases:", n, len(families), count)
        total += count
    print("All small cases:", total)
    for m in (1, 2):
        n = 2*m+1
        truth = sum(1 << i for i, x in enumerate(product((0, 1), repeat=n))
                    if (all(x[m+1:]) if x[0] else any(x[1:m+1])))
        for k in range(1, n+1):
            family = {u for u in range(1 << n) if bin(u).count("1") <= k}
            (base, full), = examine(n, truth, [family])
            assert base == (m+1,)*3 and full == (n,)*4
        print("Selector group size, slice, promised:", m, base, full)


if __name__ == "__main__":
    main()
