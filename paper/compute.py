"""Exact replay of the numbers that the four-variable xyx-formula paper takes from here.

The paper's other numbers come from Lean, definitions, citations or recorded
external runs. claims.toml gives sources for numbers of the running text.
The counts in the Trust Boundary box come from trust-boundary.json, and the
tested-word counts under M2, M4 and M5 in the boundary figure, written in
figures/make_boundary_digraphs.py, come from the recorded external tree runs.

Zero external dependencies (Python standard library + `ouropen_emit`). Replays:
  1. Complete S_4 orbit census of all 2^12 = 4,096 loopless digraphs on 4 vertices
     (218 total classes, 217 non-empty), exact Lean 12-bit masks,
     disjointness, exact 12 / 205 dichotomy, connected 4-vertex counts, and arc-count table.
  2. Narayana iterate lengths (k = 0..12, Narayana's cows recurrence), finite-prefix
     checks matching Morphisms.lean (prefix/suffix code properties are proved in Lean),
     and Section 1 Concept-in-Action witness contrast (F_G5 vs. F_G3 in alpha(nar)[:14],
     absence of 0010 in 6,137 letters).
  3. All 5 maximal unavoidable longest-word witnesses M1..M5 (avoiding + both 1-bit
     extensions failing) and full unpruned M1 tree replay (max length 81, 31,058 non-empty
     avoiding words, 62,118 tested).
  4. Full unpruned 7-formula joint-avoidance binary tree (max length 50, 9,186 non-empty
     avoiding words, 18,374 tested, peak 330 at n = 15 and 21, lexicographically first
     witness) and 21-pair compatibility graph (14 edges, 7 incompatible, 3 maximal cliques
     of sizes 5, 3, 3, computed from the 7 Lean-proved incompatible pairs; the script checks the counts 14 and 3).
  5. Finite-prefix checks (length 250) on alpha(nar), beta(nar), gamma(nar), and w confirming
     avoided sets and exact shortest occurrence lengths for all non-avoided pairings.
"""

from __future__ import annotations

# Standard Library
import itertools
from typing import Any

# First Party
from ouropen_emit import Emitter

LETTERS = "ABCD"
ARCS_12 = [(a, b) for a in range(4) for b in range(4) if a != b]
PERMS_24 = list(itertools.permutations(range(4)))

MINIMAL_SPECS = (
    ("S1", "01 02 03 10 12 13 20 21 23", 511),
    ("G2", "01 02 03 10 12 13 20 21 32", 2303),
    ("G3", "01 02 03 10 12 13 20 23 30", 895),
    ("G4", "01 02 03 10 12 20 21 31 32", 3295),
    ("G5", "01 02 03 10 12 20 23 30 31", 1887),
    ("G6", "01 02 03 12 13 21 23 31 32", 3511),
    ("S10", "01 02 03 10 12 13 20 23 31 32", 3455),
)

MAXIMAL_SPECS = (
    ("M1", "01 02 03 10 12 13 20 21 30 31", 1791,
     "001010010100100110100100110100101001001101001001101001010010011010010100100110101"),
    ("M2", "01 02 03 10 12 13 20 23 31", 1407,
     "0010110010110010100101100101100100101100101001011001011001001011001010010110010100101100"),
    ("M3", "01 02 03 10 12 13 20 23 32", 2431,
     "00101100101100101001100101001100101100101001100101001100101100101001100101100110010100110010100110011"),
    ("M4", "01 02 03 10 12 20 23 31 32", 3423,
     "00110010110110010110010110101100101101100101101011001011011001011001011010110010110110010110101100101101100101100101101011001011011001011001011010110010110101100101"),
    ("M5", "01 02 03 10 12 21 23 31 32", 3487,
     "0101100101001011001010010110010110010010110010100101100101100100101100101001011001001011001010010110010110010010110010100101100100101100101001011001011001001011001"),
)

NARAYANA = ("01", "2", "0")
ALPHA = ("0", "11", "01")
BETA = ("01", "0", "0110")
GAMMA = ("001", "1001", "101")
WORD_W = ("001011", "0011001")


def format_tex_int(n: int) -> str:
    sign = "-" if n < 0 else ""
    return sign + f"{abs(n):,}".replace(",", "{,}")


class GroupedEmitter(Emitter):
    def emit(self, key: str, value: Any, **kwargs: Any) -> Any:
        if (
            isinstance(value, int)
            and not isinstance(value, bool)
            and "tex" not in kwargs
            and "fmt" not in kwargs
        ):
            kwargs["tex"] = format_tex_int(value)
        return super().emit(key, value, **kwargs)


def parse_arcs(spec: str) -> frozenset[tuple[int, int]]:
    return frozenset((int(tok[0]), int(tok[1])) for tok in spec.split())


def arcs_to_mask(arcs: frozenset[tuple[int, int]]) -> int:
    m = 0
    for idx, arc in enumerate(ARCS_12):
        if arc in arcs:
            m |= 1 << idx
    return m


def mask_to_arcs(m: int) -> frozenset[tuple[int, int]]:
    return frozenset(arc for idx, arc in enumerate(ARCS_12) if (m >> idx) & 1)


def is_weakly_connected_4(arcs: frozenset[tuple[int, int]]) -> bool:
    adj = {v: set() for v in range(4)}
    for u, v in arcs:
        adj[u].add(v)
        adj[v].add(u)
    seen = {0}
    stack = [0]
    while stack:
        cur = stack.pop()
        for nb in adj[cur]:
            if nb not in seen:
                seen.add(nb)
                stack.append(nb)
    return len(seen) == 4


def relabel(G: frozenset[tuple[int, int]], p: tuple[int, ...]) -> frozenset[tuple[int, int]]:
    return frozenset((p[a], p[b]) for a, b in G)


def canon_mask(m: int) -> int:
    G = mask_to_arcs(m)
    return min(arcs_to_mask(relabel(G, p)) for p in PERMS_24)


def embeds(H: frozenset[tuple[int, int]], G: frozenset[tuple[int, int]]) -> bool:
    return any(relabel(H, p) <= G for p in PERMS_24)


def apply_morph(word: str, morph: tuple[str, ...]) -> str:
    return "".join(morph[int(ch)] for ch in word)


def fixed_point(morph: tuple[str, ...], length: int) -> str:
    w = "0"
    while len(w) < length:
        w = apply_morph(w, morph)
    return w[:length]


def xyx_pairs(w: str) -> tuple[dict[str, set[str]], dict[str, set[str]]]:
    out: dict[str, set[str]] = {}
    inn: dict[str, set[str]] = {}
    n = len(w)
    for d in range(2, n):
        run = 0
        for p in range(n - d - 1, -1, -1):
            run = run + 1 if w[p] == w[p + d] else 0
            for i in range(1, min(run, d - 1) + 1):
                x, y = w[p : p + i], w[p + i : p + d]
                ys = out.setdefault(x, set())
                if y not in ys:
                    ys.add(y)
                    inn.setdefault(y, set()).add(x)
    return out, inn


def _candidates(G, v, h, out, inn):
    sets = []
    for a, b in G:
        if a == v and b in h:
            sets.append(inn.get(h[b], ()))
        elif b == v and a in h:
            sets.append(out.get(h[a], ()))
    if not sets:
        has_out = any(a == v for a, _ in G)
        has_in = any(b == v for _, b in G)
        sets = ([out.keys()] if has_out else []) + ([inn.keys()] if has_in else [])
    sets.sort(key=len)
    first, rest = sets[0], sets[1:]
    return sorted((x for x in first if all(x in s for s in rest)), key=lambda s: (len(s), s))


def _extend(G, h, out, inn, order):
    free = [v for v in order if v not in h]
    if not free:
        return dict(h)
    v = free[0]
    for x in _candidates(G, v, h, out, inn):
        h[v] = x
        found = _extend(G, h, out, inn, order)
        del h[v]
        if found is not None:
            return found
    return None


def find_occurrence(G: frozenset[tuple[int, int]], w: str, table=None):
    out, inn = table if table is not None else xyx_pairs(w)
    verts = sorted({v for arc in G for v in arc})
    deg = {v: sum(v in arc for arc in G) for v in verts}
    order = sorted(verts, key=lambda v: (-deg[v], v))
    return _extend(G, {}, out, inn, order)


def shortest_occurrence_prefix(G: frozenset[tuple[int, int]], w: str, table=None):
    if find_occurrence(G, w, table=table) is None:
        return None, None
    lo, hi = 1, len(w)
    while lo < hi:
        mid = (lo + hi) // 2
        if find_occurrence(G, w[:mid]) is None:
            lo = mid + 1
        else:
            hi = mid
    return lo, find_occurrence(G, w[:lo])


def _candidates_pre(out_nb, in_nb, v, h, out, inn):
    sets = []
    for b in out_nb[v]:
        if b in h:
            s = inn.get(h[b])
            if not s:
                return ()
            sets.append(s)
    for a in in_nb[v]:
        if a in h:
            s = out.get(h[a])
            if not s:
                return ()
            sets.append(s)
    if not sets:
        if out_nb[v]:
            sets.append(out)
        if in_nb[v]:
            sets.append(inn)
    if len(sets) == 1:
        return sets[0]
    sets.sort(key=len)
    first, rest = sets[0], sets[1:]
    return [x for x in first if all(x in s for s in rest)]


def _extend_fast(out_nb, in_nb, order, idx, h, out, inn):
    n = len(order)
    while idx < n and order[idx] in h:
        idx += 1
    if idx == n:
        return True
    v = order[idx]
    for x in _candidates_pre(out_nb, in_nb, v, h, out, inn):
        h[v] = x
        if _extend_fast(out_nb, in_nb, order, idx + 1, h, out, inn):
            del h[v]
            return True
        del h[v]
    return False


class ExhaustiveTree:
    """Exact unpruned depth-first binary tree of words avoiding all formulas in `graphs`."""

    def __init__(self, graphs: list[frozenset[tuple[int, int]]]):
        self.gdata = []
        for G in graphs:
            verts = tuple(sorted({v for arc in G for v in arc}))
            deg = {v: sum(v in arc for arc in G) for v in verts}
            order = tuple(sorted(verts, key=lambda v: (-deg[v], v)))
            out_nb = {v: tuple(b for a, b in G if a == v) for v in verts}
            in_nb = {v: tuple(a for a, b in G if b == v) for v in verts}
            arcs = tuple((a, b, (b, a) in G) for a, b in sorted(G))
            self.gdata.append((arcs, out_nb, in_nb, order))
        self.out: dict[str, set[str]] = {}
        self.inn: dict[str, set[str]] = {}
        self.counts: dict[int, int] = {}
        self.tested = 0
        self.best = ""

    def _new_pairs(self, w: str) -> list[tuple[str, str]]:
        n = len(w)
        found = []
        out_get = self.out.get
        for i in range(1, (n - 1) // 2 + 1):
            x = w[n - i :]
            limit = n - 2 * i
            ys = out_get(x)
            pos = w.find(x, 0, limit + i - 1)
            while pos != -1 and pos < limit:
                y = w[pos + i : n - i]
                if ys is None or y not in ys:
                    found.append((x, y))
                pos = w.find(x, pos + 1, limit + i - 1)
        return found

    def _dead(self, added: list[tuple[str, str]]) -> bool:
        out = self.out
        inn = self.inn
        for arcs, out_nb, in_nb, order in self.gdata:
            for x, y in added:
                yx_ok = None
                for a, b, sym in arcs:
                    if sym:
                        if yx_ok is None:
                            ys = out.get(y)
                            yx_ok = (ys is not None and x in ys)
                        if not yx_ok:
                            continue
                    if _extend_fast(out_nb, in_nb, order, 0, {a: x, b: y}, out, inn):
                        return True
        return False

    def _grow(self, w: str = "") -> None:
        for ch in "01":
            v = w + ch
            self.tested += 1
            added = self._new_pairs(v)
            for x, y in added:
                self.out.setdefault(x, set()).add(y)
                self.inn.setdefault(y, set()).add(x)
            if not (added and self._dead(added)):
                lv = len(v)
                self.counts[lv] = self.counts.get(lv, 0) + 1
                if lv > len(self.best):
                    self.best = v
                self._grow(v)
            for x, y in added:
                self.out[x].discard(y)
                self.inn[y].discard(x)

    def run(self) -> "ExhaustiveTree":
        self._grow("")
        return self


def main() -> int:
    em = GroupedEmitter()

    # --- 1. Complete 4-variable census ---
    min_graphs = {name: parse_arcs(spec) for name, spec, _ in MINIMAL_SPECS}
    max_graphs = {name: parse_arcs(spec) for name, spec, *_ in MAXIMAL_SPECS}

    for name, spec, expected_mask in MINIMAL_SPECS:
        em.check(f"mask_{name}", arcs_to_mask(parse_arcs(spec)) == expected_mask)
    for name, spec, expected_mask, _ in MAXIMAL_SPECS:
        em.check(f"mask_{name}", arcs_to_mask(parse_arcs(spec)) == expected_mask)

    total_masks = 1 << len(ARCS_12)
    em.emit("total_masks", total_masks, note="2^12 loopless digraphs on 4 vertices")
    canon_set = {canon_mask(m) for m in range(total_masks)}
    nonempty = sorted(c for c in canon_set if c != 0)
    em.emit("classes_all", len(canon_set), note="All S_4 classes including empty")
    em.emit("classes_nonempty", len(nonempty), note="Non-empty S_4 classes")

    by_arcs = {k: [0, 0, 0, 0] for k in range(1, 13)}  # unavoid, avoid, conn_unavoid, conn_avoid
    for c in nonempty:
        G = mask_to_arcs(c)
        ab = any(embeds(H, G) for H in min_graphs.values())
        bl = any(embeds(G, H) for H in max_graphs.values())
        em.check(f"dichotomy_{c}", ab != bl)
        conn = is_weakly_connected_4(G)
        row = by_arcs[len(G)]
        if ab:
            row[1] += 1
            if conn:
                row[3] += 1
        else:
            row[0] += 1
            if conn:
                row[2] += 1

    avoid_count = sum(v[1] for v in by_arcs.values())
    unavoid_count = sum(v[0] for v in by_arcs.values())
    le8_unavoid = sum(by_arcs[k][0] for k in range(1, 9))
    conn_unavoid = sum(v[2] for v in by_arcs.values())
    conn_avoid = sum(v[3] for v in by_arcs.values())
    em.emit("classes_avoid", avoid_count, note="2-avoidable non-empty classes")
    em.emit("classes_unavoid", unavoid_count, note="Unavoidable non-empty classes")
    em.emit("classes_le8", le8_unavoid, note="Non-empty classes with <= 8 arcs")
    em.emit("classes_9_avoid", by_arcs[9][1], note="9-arc avoidable classes")
    em.emit("conn_unavoid", conn_unavoid, note="Weakly connected 4-vertex unavoidable classes", auxiliary=True)
    em.emit("conn_avoid", conn_avoid, note="Weakly connected 4-vertex avoidable classes", auxiliary=True)
    em.check("census_exact", avoid_count == 12 and unavoid_count == 205 and le8_unavoid == 197 and conn_unavoid == 187 and conn_avoid == 12)

    census_rows = []
    for k in range(1, 13):
        u, a, cu, ca = by_arcs[k]
        census_rows.append(f"{k} & {u + a} & {u} & {a} & ${cu} / {ca}$ \\\\")
    census_rows.append("\\midrule")
    census_rows.append(f"Total & {len(nonempty)} & {unavoid_count} & {avoid_count} & ${conn_unavoid} / {conn_avoid}$ \\\\")
    em.emit_table("census_rows", "\n".join(census_rows))

    # --- 2. Narayana iterate lengths, leading prefixes, and Section 1 witness contrast ---
    rows = ["0"]
    for _ in range(12):
        rows.append(apply_morph(rows[-1], NARAYANA))
    lens = [len(r) for r in rows]
    em.check("nar_lens", lens == [1, 2, 3, 4, 6, 9, 13, 19, 28, 41, 60, 88, 129])
    em.emit("nar_len12", lens[12], note="|f_nar^12(0)|")
    nar13 = rows[6]
    a19 = apply_morph(nar13, ALPHA)[:19]
    b19 = apply_morph(nar13, BETA)[:19]
    g20 = apply_morph(nar13, GAMMA)[:20]
    em.check("nar_prefixes", nar13 == "0120010120120" and a19 == "0110100110110101101"
             and b19 == "0100110010100100110" and g20 == "00110011010010011001")

    # Box 1 verbatim snippet
    w = "01101001101101"  # alpha(nar)[:14]
    h = {"A":"1", "B":"0", "C":"10", "D":"01"}
    G5 = ["AB","AC","AD","BA","BC","CA","CD","DA","DB"]
    G3 = ["AB","AC","AD","BA","BC","BD","CA","CD","DA"]
    assert all(h[u]+h[v]+h[u] in w for u,v in G5)
    assert [u+v+u for u,v in G3
            if h[u]+h[v]+h[u] not in w] == ["BDB"]

    prefix14 = a19[:14]
    assign = {"A": "1", "B": "0", "C": "10", "D": "01"}
    em.check("g5_in_prefix14", all((assign[LETTERS[u]] + assign[LETTERS[v]] + assign[LETTERS[u]]) in prefix14 for u, v in min_graphs["G5"]))
    g3_missing = [
        f"{LETTERS[u]}{LETTERS[v]}{LETTERS[u]}={assign[LETTERS[u]] + assign[LETTERS[v]] + assign[LETTERS[u]]}"
        for u, v in sorted(min_graphs["G3"])
        if (assign[LETTERS[u]] + assign[LETTERS[v]] + assign[LETTERS[u]]) not in prefix14
    ]
    em.check("g3_missing_bdb", g3_missing == ["BDB=0010"])
    alpha_check_len = em.emit("alpha_check_len", 6137, note="input_param: prefix length checked for absence of 0010")
    nar_long = fixed_point(NARAYANA, 4200)
    alpha_long = apply_morph(nar_long, ALPHA)[:alpha_check_len]
    em.check("no_0010_in_alpha", len(alpha_long) == alpha_check_len and "0010" not in alpha_long)

    t_one = ExhaustiveTree([parse_arcs("01")]).run()
    em.emit("aba_tested", t_one.tested, note="Words tested in one-arrow ABA tree")
    em.check("aba_exact", t_one.counts == {1: 2, 2: 4, 3: 4, 4: 2} and t_one.tested == 26)

    # --- 3. Five maximal witnesses & full M1 tree ---
    max_lens = {}
    for name, spec, _mask, witness in MAXIMAL_SPECS:
        G = parse_arcs(spec)
        em.check(f"{name}_avoids", find_occurrence(G, witness) is None)
        em.check(f"{name}_ext0", find_occurrence(G, witness + "0") is not None)
        em.check(f"{name}_ext1", find_occurrence(G, witness + "1") is not None)
        max_lens[name] = len(witness)
        em.emit(f"{name.lower()}_max_len", len(witness), note=f"Verified sharp avoiding witness length for {name}")
    em.emit("max5_force_len", max(max_lens.values()) + 1, note="max(M1..M5 witness lengths) + 1")

    t_m1 = ExhaustiveTree([max_graphs["M1"]]).run()
    m1_avoid = sum(t_m1.counts.values())
    em.emit("m1_tree_avoid", m1_avoid, note="Total non-empty binary words avoiding M1")
    em.emit("m1_tree_tested", t_m1.tested, note="Total binary words tested in M1 tree")
    em.check("m1_tree_exact", max(t_m1.counts) == 81 and m1_avoid == 31058 and t_m1.tested == 62118)

    # --- 4. Full joint-7 tree & compatibility graph ---
    min_list = [parse_arcs(spec) for _, spec, _ in MINIMAL_SPECS]
    t_joint = ExhaustiveTree(min_list).run()
    j_max = max(t_joint.counts)
    j_avoid = sum(t_joint.counts.values())
    j_peak = max(t_joint.counts.values())
    j_peak_ns = sorted(k for k, v in t_joint.counts.items() if v == j_peak)
    em.emit("joint7_max_len", j_max, note="Longest binary word avoiding all 7 minimal formulas")
    em.emit("joint7_force_len", j_max + 1, note="Forced length for joint 7")
    em.emit("joint7_avoid", j_avoid, note="Total non-empty binary words avoiding all 7 minimal formulas")
    em.emit("joint7_tested", t_joint.tested, note="Total binary words tested in joint-7 tree")
    em.emit("joint7_peak", j_peak, note="Peak length count in joint-7 tree")
    em.check("joint7_exact", j_max == 50 and j_avoid == 9186 and t_joint.tested == 18374 and j_peak == 330 and j_peak_ns == [15, 21])

    names = [n for n, _, _ in MINIMAL_SPECS]
    incompat = {
        frozenset(("S1", "G5")),
        frozenset(("G2", "G5")),
        frozenset(("G3", "G5")),
        frozenset(("G5", "S10")),
        frozenset(("G3", "S10")),
        frozenset(("G4", "S10")),
        frozenset(("G2", "S10")),
    }
    total_pairs = len(names) * (len(names) - 1) // 2
    compat_edges = [
        frozenset((a, b))
        for i, a in enumerate(names)
        for b in names[i + 1 :]
        if frozenset((a, b)) not in incompat
    ]
    all_cliques = [
        frozenset(comb)
        for r in range(1, len(names) + 1)
        for comb in itertools.combinations(names, r)
        if all(frozenset((a, b)) not in incompat for i, a in enumerate(comb) for b in comb[i + 1 :])
    ]
    maximal_cliques = [c for c in all_cliques if not any(c < other for other in all_cliques)]
    em.emit("pair_total", total_pairs, note="Unordered pairs of min7 classes", auxiliary=True)
    em.emit("pair_compat", len(compat_edges), note="Compatible unordered pairs")
    em.emit("pair_incompat", len(incompat), note="Incompatible unordered pairs")
    em.emit("max_cliques_count", len(maximal_cliques), note="Number of maximal cliques", auxiliary=True)
    em.check("cliques_exact", len(compat_edges) == 14 and len(maximal_cliques) == 3)

    # --- 5. Finite-prefix checks (length 250) ---
    pref_len = em.emit("prefix_scan_len", 250, note="input_param: finite prefix sanity check length")
    nar_src = fixed_point(NARAYANA, 400)
    words = {
        "alpha": (apply_morph(nar_src, ALPHA)[:pref_len], {"S1", "G2", "G3", "G4", "G6"}, {"G5": 13, "S10": 19}),
        "beta": (apply_morph(nar_src, BETA)[:pref_len], {"G4", "G5", "G6"}, {"S1": 16, "G2": 16, "G3": 16, "S10": 38}),
        "gamma": (apply_morph(nar_src, GAMMA)[:pref_len], {"S1", "G6", "S10"}, {"G2": 14, "G3": 14, "G4": 14, "G5": 14}),
        "w": (fixed_point(WORD_W, pref_len), {"S1", "S10"}, {"G2": 22, "G3": 22, "G4": 22, "G5": 22, "G6": 141}),
    }
    all_short = set()
    for label, (pref, avoided_set, occ_lens) in words.items():
        table = xyx_pairs(pref)
        for name, G in min_graphs.items():
            if name in avoided_set:
                em.check(f"{label}_avoids_{name}", find_occurrence(G, pref, table=table) is None)
            else:
                got_len, _ = shortest_occurrence_prefix(G, pref, table=table)
                em.check(f"{label}_occ_{name}", got_len == occ_lens[name], f"{got_len} == {occ_lens[name]}")
                all_short.add(got_len)
    em.check("short_occ_set", sorted(all_short) == [13, 14, 16, 19, 22, 38, 141])

    em.save()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
