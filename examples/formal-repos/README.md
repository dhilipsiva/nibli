# Formal-repos policy — nibli above Lean 4 metadata

A worked, self-verifying example of nibli as the **metadata layer over Lean 4
repositories**: Google DeepMind's formal-conjectures and formal-papers. Lean checks
the mathematics. An extractor would read the repositories' metadata into ground
facts. nibli decides what that metadata means, with every verdict a derivation.

```
Lean 4 / Mathlib             extractor            policy.nibli
──────────────────  ──►  ─────────────────  ──►  ─────────────────  ──►  verdict
check the proofs         attributes, axioms      decide what the            + proof
(mathematics lives       licenses, notes as      metadata means
 here, and only here)    ground facts            (no mathematics here)
```

Run it:

```
just verify-formal-repos
```

No extractor exists yet. `facts.nibli` is hand-written in the shape one would emit:
the two formal-conjectures entries are the worked examples in that repository's
CONTRIBUTING.md (`hadwiger_nelson`, `foo`); every other statement and every
formal-papers work is invented to exercise one rule. Nothing in it is a claim about
a real paper, proof or refutation.

## What is modelled

**formal-conjectures** states open problems as Lean theorems proved by `sorry`, each
carrying attributes: exactly one `@[category research open | research solved |
textbook | API | test]`, at least one `@[AMS n]` subject, optionally `@[question]`,
and for solved problems a `@[formal_proof using <kind> at "<url>"]` link. Solved items
from arXiv, OEIS or MathOverflow are out of scope. Here the attributes are
`member(statement, set)` facts, the proof link is a `resolved` fact, and the rules are
CONTRIBUTING's rules.

**formal-papers** holds one Lake package per paper. `formalization.yaml` records the
axioms every work depends on; a PaperLib "megatheorem" is a declaration backed by a
private unproved axiom; works under CC BY-NC, ND or SA are excluded; a per-paper
"Formalization Notes" section records a counterexample and a repaired statement when
the pipeline refutes a claim. Here the axiom list is `depend(work, axiom, Axioms)`, a
megatheorem is `assume(Paperlib, axiom)`, the license is a `label`, and a refutation
note is what the pipeline `knows`.

## Solved means resolved, not tagged

The corpus word `resolved(resolved, resolution, standard)` reads "x1 is resolved by x2
under standard x3". A kernel-checked proof settles a statement:

```
resolved(Settled_v, "https://palomar.example/proofs/settled_v", Lean).
```

The category tag is a different fact, `member(Settled_v, Research_solved)`, and the
two can disagree. The policy keeps both honest:

- `Missing_proof`: tagged solved with no resolution on record (CONTRIBUTING's
  "research solved requires a formal_proof link").
- `Stale_tag`: a resolution on record while the tag still says open.

The negative side is asked of a one-place marker, never of `resolved` itself:

```
all $s, $u: resolved($s, $u, Lean) -> mark(Resolved, $s).
all $s: member($s, Research_solved) & ~mark(Resolved, $s) -> warns(Gate, $s, Missing_proof).
```

The tempting spelling is accepted by the engine and wrong:

```text
all $s, $u: member($s, Research_solved) & ~resolved($s, $u, Lean) -> warns(Gate, $s, Missing_proof).
```

With `$u` quantified it means "some `$u` is not a proof of `$s`", which holds for every
statement, so every solved item warns. With `$u` left out of the prefix the engine
refuses the rule ("negated-complex antecedents are unsupported"). The `Settled_v` pin
(`Missing_proof` must be FALSE for a statement with a proof on record) is what catches
the wrong spelling.

## A refutation is a claim about the claimant

`knows(knower, known, subject, standard)` stores what a party claims to know. A
Formalization Notes entry saying the pipeline found `Result_x` false becomes:

```
knows(Pipeline_ai, fact { false(Result_x, Lean) }, Work_b, Formalization_notes).
```

The claim sits quoted in the second place. It is never asserted: `false` is
`derived_only`, no rule derives it, and the pins require `false(Result_x, Lean)` to
stay FALSE while the note is on record. What the note does is route the work to a
human, through a rule keyed on the fourth place:

```
all $k, $c, $w: knows($k, $c, $w, Formalization_notes) -> warns(Gate, $w, Needs_review).
```

The rule cannot look inside the quote, and that is the point. (Bind the quoted place
to a variable: `_` in a rule body is the Unspecified value and never matches a filled
place, so a rule written with `_` there silently never fires.)

## The trust boundary

- `admits(...)` closes the base vocabulary: the extractor may state these relations and
  nothing else. The block must precede every ordinary assertion, so the recipe loads
  `policy.nibli` before `facts.nibli`.
- `derived_only(...)` makes every verdict unassertable: `mark`, `warns`, `doubt`,
  `true`, `refuse`, and `false`.
- Four refusals are pinned: a direct `warns` (derived only), an unadmitted word, the
  unknown predicate `prime` (the mathematics is not vocabulary, by design), and a
  `greater` threshold inside a rule (computed comparisons are query-only).
- A quoted abstraction's typing leaves (`fact(ref)` and the `__abs_v1_…` identity
  marker) are not judged by the closure. They are decomposition artifacts of the
  admitted relation, neither can be written as vocabulary, and the quoted body is
  never collected, so the exemption admits nothing. Pinned in
  `pins/closed-vocabulary.nibli`.

## Files

| File | Role |
|---|---|
| `policy.nibli` | The trust boundary, the catalogue's closed sets, and the rules. Read it in a pull request. |
| `facts.nibli` | Hand-written, ILLUSTRATIVE facts in the shape an extractor would emit. Two CONTRIBUTING examples, everything else invented. |
| `policy.pins.nibli` | Content pins over the live policy and facts: every rule positively and negatively, the four refusals, and the quoted-refutation opacity. |

## Known limits

- The vocabulary is borrowed. `member`, `label`, `depend`, `assume` and `source` carry
  Lojban-derived place structures; `resolved` was added to the corpus for this example.
  The committed corpus is the only vocabulary, so a new concept is a corpus entry, not a
  declaration in the file.
- Nothing here touches the mathematics, and nothing can: unknown predicates are compile
  errors, arithmetic and comparisons are query-only, and quantifiers range over the
  entities the knowledge base knows.
- The pin language has no enumeration; "which works warn" is a find query at the REPL,
  not a pin.
- Files are line-oriented: a rule wrapped across two lines is a syntax error under
  `--kb`.
- The accepted-but-wrong NAF spelling above is a trap the engine does not refuse. The
  `Settled_v` pin is the guard.
