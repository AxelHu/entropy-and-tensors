# Reproduction

[Home](../README.md) · [Papers and verification scope](../papers/README.md) · [Lean proof map](../formal/README.md)

All commands below start in the repository root.

## Lean

Install Lean via elan. The [toolchain](../lean-toolchain) and [mathlib revision](../lake-manifest.json) are pinned.
The [Lake project](../lakefile.toml) uses `formal/` as its source root. For one paper:

```sh
lake exe cache get
lake build SliceDescent
lake env leanchecker -v SliceDescent
```

For all libraries, after fetching the cache:

```sh
set -e
lake build
for entry in formal/*.lean; do
    name=${entry##*/}
    lake env leanchecker -v "${name%.lean}"
done
```

The replay checks each project's declarations against its imports. It is not
a replay of mathlib, nor a check of unformalized manuscript steps. The formal
statements have been checked with at most `propext`, `Classical.choice`
and `Quot.sound`. The [proof map](../formal/README.md) distinguishes
code dependencies from references in the papers.

## Finite checks

Run any linked script from a paper's notes with Python 3.10 or newer,
or run all of them. There are no external Python dependencies for these checks.

```sh
set -e
for test in tools/check_*.py; do python3 "$test"; done
```

These are auxiliary examples, not Lean dependencies. For instance:

- [Eight-observer profile](check_rank_gap.py): all 256 projections. For GH the entropy is
  four bits but the rational and binary ranks sum to five. This alone is **not** a
  separation certificate; the universal inequality is essential.
- [Valuation frames](check_frames.py): 460 binary frames and 108 prime-power witnesses.
- [Secret sharing](check_secret.py): 491,520 conditional access digits for 15 ordinary shares,
  packet weights and the three-cycle helper sequence.
- [Six-cross witness](check_six_cross.py): normal subgroups of order-2⁴³ example,
  via binary elimination in the centre and enumeration of the quotient.
- [Duality](check_guarded.py): MMRV gluing, factorial cuts and participant count.
- [Cyclic groups](check_cyclic.py): 782 and 1,800,964 pairs of right quotients.

## Indexes

`python3 tools/catalog.py` (Python 3.11+) validates the two generated indexes,
paper files, local links and reachability of Lean modules from the library
entry points and standalone Lean files under `papers/`. It does not compile
proofs or test external URLs. Use `--write` to regenerate the
[paper index](../papers/README.md) and [proof map](../formal/README.md).

A new paper gets a directory under `papers/` containing `paper.pdf`,
`paper.tex` and a short `README.md`. Copy the metadata line and link bar of a
related paper, assigning the next stable number and one existing subject key.
Keep all Lean entry points under `formal/` and register the library in
`lakefile.toml`. Do not edit the generated tables by hand.
