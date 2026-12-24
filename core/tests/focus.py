import multiprocessing
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import containers
import storm

KEYS = {
    "fields": [b"w1", b"w2", b"h1"],
    "groups": [b"x1", b"x2", b"x3", b"x4"],
    "lists": [b"l1", b"l2", b"l3", b"z1", b"z2", b"s1"],
}
WIDE = (b"FLUSHALL", b"FLUSHDB", b"DBSIZE", b"SCAN")
SHAPES = (
    containers.request_list,
    containers.request_sorted,
    containers.request_mix,
    containers.request_name,
    containers.request_set,
)


def some(rng, counts):
    return [b"f%d" % rng.randrange(60) for _ in range(rng.choice(counts))]


def fields(rng):
    p, names = rng.random(), KEYS["fields"]
    key = rng.choice([*names, b"w2"])
    if p < 0.62:
        return storm.dated(rng)
    if p < 0.7:
        value = b"v" * rng.choice([1, 30, 200])
        return [b"HSET", key, *[x for f in some(rng, [1, 5, 40]) for x in (f, value)]]
    if p < 0.76:
        return [b"HDEL", key, *some(rng, [1, 5, 30])]
    if p < 0.82:
        return [rng.choice([b"RENAME", b"RENAMENX"]), key, rng.choice(names)]
    if p < 0.88:
        way = rng.choice([[], [b"REPLACE"]])
        return [b"COPY", key, rng.choice(names), *way]
    if p < 0.9:
        return [b"DEL", key]
    if p < 0.93:
        return [b"HINCRBY", key, *some(rng, [1]), b"5"]
    if p < 0.95:
        return [b"PERSIST", key]
    if p < 0.97:
        return [b"EXPIRE", key, rng.choice([b"200000000", b"0"])]
    return [b"HGETALL", key]


def groups(rng):
    while True:
        args = containers.request_group(rng)
        if args[0] != b"XSETID" and (args[0] != b"XREADGROUP" or b"CLAIM" not in args):
            return args


def lists(rng):
    while True:
        args = rng.choice(SHAPES)(rng)
        if args[0].upper() not in WIDE:
            return args


def unsure(args):
    kind = args[0].upper()
    return (
        kind in storm.UNSURE
        or b"~" in args
        or b"FOO" in args
        or (kind == b"XADD" and b"*" in args)
    )


def focus(what):
    source = {"fields": fields, "groups": groups, "lists": lists}[what]
    names, patience = KEYS[what], storm.patient

    def anything(rng, sure=False, scripts=True):
        if scripts and rng.random() < 0.06:
            count = rng.choice([1, 3, 10, 40])
            return storm.script(rng, [anything(rng, True, False) for _ in range(count)])
        while True:
            args = source(rng)
            if not sure or not unsure(args):
                return args

    def patient(rng):
        if what == "lists":
            return patience(rng)
        group, peer = rng.choice([b"g", b"h"]), rng.choice([b"c1", b"c2"])
        way = rng.choice([[], [b"NOACK"], [b"COUNT", b"1"]])
        rest = [b"BLOCK", b"0", b"STREAMS", rng.choice(names), b">"]
        return [b"XREADGROUP", b"GROUP", group, peer, *way, *rest]

    def many(rng, counts):
        return [anything(rng, True) for _ in range(rng.choice(counts))]

    def step(rng):
        p, who = rng.random(), rng.randrange(storm.CLIENTS)
        if p < 0.55:
            return "do", who, anything(rng)
        if p < 0.67:
            return "batch", who, many(rng, [2, 10, 60])
        if p < 0.75:
            return "multi", who, [], [], many(rng, [1, 3, 12]), b"EXEC"
        if p < 0.78 and what != "fields":
            return "wait", who, patient(rng)
        if p < 0.8:
            return "leave", who
        if p < 0.84 and what == "fields":
            life = rng.choice([1, 20, 150])
            return "wither", rng.choice(names), life, some(rng, [1, 5, 60])
        if p < 0.85:
            return "expire", rng.choice(names), rng.choice([1, 20, 150])
        if p < 0.87:
            return "sleep", rng.choice([0.001, 0.02])
        if p < 0.9:
            return ("rewrite",)
        if p < 0.93:
            return ("check",)
        pause = rng.choice([0, 0, 0.0005, 0.002, 0.02])
        return "kill", many(rng, [0, 1, 5, 60, 300]), pause, rng.random() < 0.15

    storm.anything, storm.step = anything, step
    storm.fixed = lambda options: 0
    fork = multiprocessing.get_context("fork")
    storm.Process, storm.Queue = fork.Process, fork.Queue


if __name__ == "__main__":
    if len(sys.argv) < 2 or sys.argv[1] not in KEYS:
        sys.exit("usage: focus.py fields|groups|lists server [options of storm.py]")
    focus(sys.argv.pop(1))
    os.setpgrp()
    storm.main()
