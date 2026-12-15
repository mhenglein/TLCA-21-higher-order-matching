#!/usr/bin/env python3
"""Finite check of simultaneous specialization using unary word outputs.

A body has h : ((o -> o) -> (o -> o) -> o) -> o and z : o.
The syntax is a chain. 'h' opens two unary locals, an index applies
one of them, and z or the rigid spare ends the chain.
"""
from collections import Counter
from itertools import combinations


def bodies(fuel, width=0):
    yield ("z",)
    yield ("spare",)
    if fuel:
        for child in bodies(fuel - 1, width + 2):
            yield ("h", *child)
        for child in bodies(fuel - 1, width):
            for slot in range(width):
                yield (slot, *child)


def identity(x):
    return x


def supply(mode, k, f, x):
    # Closed and open arguments, including re-entry with an earlier value.
    if mode == 0:
        return k(identity, identity)
    if mode == 1:
        return k(f, lambda _: x)
    if mode == 2:
        return k(lambda a: f(f(a)), f)
    if mode == 3:
        return k(lambda a: k(lambda _: a, lambda _: f(a)), identity)
    if mode == 4:
        return k(lambda _: k(identity, lambda _: x), f)
    if mode == 5:
        return k(lambda a: k(f, lambda _: a), lambda a: f(a))
    raise ValueError(mode)


def run(body, mode, mask=None, drop=False):
    # In the reference run every external letter carries its depth.
    # The masked run uses ordinary unlabelled words and actual spares.
    def visit(d, env):
        live = mask is None or d in mask
        x = (("x", d),) if mask is None else ("x" if live else "!")
        tag = body[d]
        if tag == "z":
            return x
        if tag == "spare":
            return (("!", None),) if mask is None else "!"
        if tag == "h":
            if not live and drop:
                return "!"
            def step(v):
                if mask is None:
                    return (("f", d), *v)
                return "f" + v if live else "!"
            return supply(mode, lambda p, q: visit(d + 1, (*env, p, q)), step, x)
        return env[tag](visit(d + 1, env))
    return visit(0, ())


def main():
    counts = Counter()
    for body in bodies(5):
        counts["bodies"] += 1
        for mode in range(6):
            counts["runs"] += 1
            reference = run(body, mode)
            word = "".join(letter for letter, _ in reference)
            keep = {d for _, d in reference if d is not None}
            if len(keep) > len(word):
                raise AssertionError((body, mode, reference))
            if word == "fx":
                counts["Church one"] += 1
            if run(body, mode, keep, drop=True) != word:
                counts["whole-site deletion failures"] += 1
            rest = set(range(len(body))) - keep
            for size in range(len(rest) + 1):
                for extra in combinations(rest, size):
                    mask = keep.union(extra)
                    observed = run(body, mode, mask)
                    counts["masks"] += 1
                    if observed != word:
                        raise AssertionError((body, mode, word, mask, observed))
    if run(("h", 0, "z"), 0, {2}, drop=True) != "!":
        raise AssertionError("deletion control")
    if run(("h", 0, "z"), 0, {2}) != "x":
        raise AssertionError("specialization control")
    for key, n in sorted(counts.items()):
        print(f"{key}: {n}")


if __name__ == "__main__":
    main()
