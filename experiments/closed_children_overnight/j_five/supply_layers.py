"""Continue the physical restart experiment through saved pieces and joins.

Each future use includes a separate reservation. Compare first positions,
historical data and token provenance with a calculation on unrepeated source
lists and the requested output orders. Local word model only. Python 3.9+.
"""
from collections import Counter, defaultdict
from random import Random
from supply_restart import ACTIVE, DEBTS, END, TRACKS, install, one, reference


def physical(words, groups, give, slots, stops):
    # Raw constituents remain separate. One shared emitted site, one
    # distinct site per index and a final stop on designated words.
    out, saved, placed = {}, {}, {}
    for pieces, stop in zip(groups, stops):
        seen, done = set(), False
        for i in pieces:
            out[i], saved[i] = [], []
            for key in words[i]:
                if key[1] == "T":
                    continue  # checked on this child before joining
                if key in give:
                    saved[i].append(("ref", key))
                    if not done:
                        out[i].append(("ref", key))
                    idx = slots[give[key]]
                    if not done and idx not in seen:
                        placed[pieces, idx] = i
                        if not seen:
                            out[i].append(("shared", pieces))
                        out[i].append(("new", (pieces, idx)))
                        seen.add(idx)
                        if idx == stop:
                            out[i].append(("token", (pieces, idx)))
                            done = True
                elif key[1] in DEBTS:
                    saved[i].append(("mark", key))
                    if not done:
                        out[i].append(("mark", key))
    return out, saved, placed


def symbolic(target, groups, slots, stops):
    # Locate each trigger by a minimum on the *whole* word before
    # computing any emissions or applying the stop.
    live, saved, placed = {}, {}, {}
    for pieces, stop in zip(groups, stops):
        pieces_at = [(h, a) for h, i in enumerate(pieces) for a in target[i] if a != "T"]
        active = [(j, slots[a]) for j, (_, a) in enumerate(pieces_at) if a in slots]
        at = {idx: min(p for p, x in active if x == idx) for _, idx in active}
        limit = at.get(stop, len(pieces_at))
        for i in pieces:
            live[i], saved[i] = [], []
        for j, (h, a) in enumerate(pieces_at):
            i = pieces[h]
            old = ("ref", a) if a in slots else ("mark", a)
            saved[i].append(old)
            if j > limit:
                continue
            live[i].append(old)
            if a in slots and at[slots[a]] == j:
                idx = slots[a]
                placed[pieces, idx] = i
                if j == min(at.values()):
                    live[i].append(("shared", pieces))
                live[i].append(("new", (pieces, idx)))
                if j == limit:
                    live[i].append(("token", (pieces, idx)))
    return live, saved, placed


def project(stream, give):
    return {t: list(dict.fromkeys((kind, give[p] if kind == "ref" else
                                    p[1] if kind == "mark" else p)
                                   for kind, p in word)) for t, word in stream.items()}


def charges(stream, symbols, sources):
    # Bit zero is genuine existence. Give each site a birth membership.
    # Every piece contributes two separate support flags at a join.
    out = {p: 1 | 2 << ACTIVE.index(name[0]) for p, name in symbols.items()}
    for t, word in stream.items():
        for kind, p in word:
            if kind == "ref":
                out[p] |= 1 << (10 + sources.index(t))
                # This flag combines membership of two lists.
                out[p] |= 1 << (20 + sources.index(t)//2)
    return out


def union(values, rename):
    out = defaultdict(int)
    for p, bits in values.items():
        out[rename[p]] |= bits
    return dict(out)


def trial(m, rng, counts):
    original, _ = one()
    run, give, order, _ = install(m, rng)
    target = {t: reference(t, original[t], order) for t in TRACKS}
    for t in END:
        assert target[t][-1] == "T"
        assert run.words[t][-1] == ({"t": "main", "i": "newD", "j": "newZ"}[t],
                                    "T", 1 if t == "t" else 2)
    names = sorted({a for p in target.values() for a in p if isinstance(a, tuple)})
    assert set(names) == set(give.values())
    # A real part without any ordered reading can still carry bits.
    run.free.add(("invisible", "u", 0))
    give["invisible", "u", 0] = ("u", -1)
    assert set(give) <= run.free
    names.append(("u", -1))
    slots = {x: rng.randrange(3) for x in names}
    parts = rng.sample(list(TRACKS), len(TRACKS))
    groups = ["".join(parts[j:j+3]) for j in range(0, len(parts), 3)]
    assert sorted("".join(groups)) == sorted(TRACKS)
    stops = [None, rng.randrange(3), rng.randrange(3)]
    have, saved, fires = physical(run.words, groups, give, slots, stops)
    want, old, need = symbolic(target, groups, slots, stops)
    assert fires == need and project(have, give) == want
    assert project(saved, give) == old
    for group in groups:
        word = [p for t in group for p in have[t]]
        if any(k == "token" for k, _ in word):
            assert word[-1][0] == "token"
            assert sum(k == "token" for k, _ in word) == 1
            counts["new ends"] += 1
    identity = {x: x for x in names}
    before, after = charges(saved, give, TRACKS), charges(have, give, TRACKS)
    oldbits, newbits = charges(old, identity, TRACKS), charges(want, identity, TRACKS)
    # One constant physical assignment, no choice of different parts per layer.
    assert union(before, give) == oldbits and union(after, give) == newbits
    indices = {p: slots[x] for p, x in give.items()}
    actual, wrongly_reset = union(before, indices), union(after, indices)
    assert actual == union(oldbits, slots)
    # Independently evaluate sample L => R tests directly on the original
    # selected appearances. A test can pass or fail on this word model.
    for idx, flags in actual.items():
        readers = {t for t in TRACKS if any(slots.get(x) == idx for x in target[t])}
        for a, b in ((0, 1), (2, 3), (4, 5), (6, 7), (8, 1)):
            def passes(v):
                return not (v & (1 << (10+a))) or bool(v & (1 << (10+b)))
            ok = TRACKS[a] not in readers or TRACKS[b] in readers
            assert passes(flags) == ok
            counts["tests"] += 1
            counts["incorrect slot tests"] += passes(wrongly_reset[idx]) != ok
    # Keep *separate* histories when recording the next flags.
    joint = {p: before[p] | (after[p] << 32) for p in give}
    assert union(joint, give) == {x: oldbits[x] | (newbits[x] << 32) for x in names}
    counts["charges lost if recomputed"] += sum(oldbits[x] != newbits[x] for x in names)
    counts["packets"] += len(names)
    counts["pieces"] += len(saved)
    for t in TRACKS:
        first, got = {}, []
        for _, p in (item for item in saved[t] if item[0] == "ref"):
            first.setdefault(give[p], p)
        for x, p in first.items():
            got.append(x)
            counts["winner misses a bit"] += before[p] != oldbits[x]
        assert got == [x for kind, x in old[t] if kind == "ref"]


def divided():
    # Both portions carry the same required order 0,1. Treating their
    # union as one repeatable list reverses two first indices.
    actual = [(z, j) for z in "xy" for j in range(2)]
    false = [(z, j) for j in range(2) for z in "xy"]
    take = {("x", 1): "a", ("y", 0): "b"}
    assert [take[p] for p in actual if p in take] == ["a", "b"]
    assert [take[p] for p in false if p in take] == ["b", "a"]


if __name__ == "__main__":
    divided()
    rng, counts = Random(3301), Counter()
    for m in (1, 2, 3, 5):
        for _ in range(8):
            trial(m, rng, counts)
    assert counts["charges lost if recomputed"] and counts["winner misses a bit"]
    assert counts["incorrect slot tests"]
    print("32 continuations,", dict(sorted(counts.items())), "recombination rejected")
