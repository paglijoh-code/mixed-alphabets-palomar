# Unequal letter frequencies in smooth sequences over {1, 8k}

This is a Lean 4 proof of two theorems about smooth sequences. A sequence over `{1, b}` is *smooth* if
one can pass to its sequence of run lengths, its *derivative*, again and again without leaving the
alphabet. Smooth words are the finite version of this.

Let `b = 8k` with `k ≥ 1`.

## What is proved

`Challenge.lean` states fifteen theorems. `Solution.lean` proves them. All names are in the namespace
`SmoothWords`.

| Declaration | Statement | In the paper |
| --- | --- | --- |
| `existsUnique_isPeriodTwo` | There is exactly one sequence `x` over `{1, b}` that starts with `b`, whose derivative starts with `1`, and whose second derivative is `x`. | Theorem 1 |
| `isSmooth` | `x` is smooth. | Theorem 1 |
| `isMorphic` | `x` is morphic. | Theorem 1(a) |
| `isLinearlyRecurrent`, `complexity` | `x` is linearly recurrent and has at most `C n` factors of length `n`. | Theorem 1(b) |
| `frequency` | `b` has a uniform frequency `f` in `x`. It is irrational, and `(4k-1)/(8k-1) < f < 1/2`. | Theorem 1(c) |
| `isSmoothWord_of_mem_language` | Every factor of a smooth sequence over `{1, b}` is a smooth word, for every `b ≥ 2`. | Section 1.1, quoted there |
| `isSmooth_complement`, `frequency_complement` | The sequence with the two letters exchanged is smooth, and `b` has in it the uniform frequency `1 - f > 1/2`. | Theorem 2(a) |
| `no_limit_of_frequencies` | The share of the letter `b` in smooth words has no limit as the length grows. | Theorem 2(a) |
| `not_language_subset` | Neither of the two sequences contains all factors of the other. | Theorem 2(b) |
| `exists_isSmoothWord_not_mem_language` | Some smooth word is not a factor of `x`. | Theorem 2(b) |
| `smoothShift_not_minimal`, `smoothShift_not_uniquelyErgodic` | The space of the two-sided sequences whose factors are smooth words is neither minimal nor uniquely ergodic. | Theorem 2(c) |
| `exists_reverse_not_mem_language` | Some factor of `x` has a reversal that is not a factor of `x`. | Theorem 2(d) |

J. Cassaigne and R. Henry conjectured for all alphabets of two letters of different parity that every
smooth sequence contains all smooth words (arXiv:2603.10733v7, Conjecture 1.16), and that the smooth
words are uniformly recurrent and uniquely ergodic (arXiv:2611.38850v2, Conjecture 1.20). The theorems
refute this for the alphabets `{1, 8k}`, and also several parts of Conjecture 1.21 of the second paper.
The conjectures themselves are not stated in Lean; the paper explains how they are read.

**What is not proved.**

- Nothing is said about other alphabets. In particular nothing follows for the Kolakoski sequence,
  which is a smooth sequence over `{1, 2}`.
- The decimals of the frequency for `b = 8, 16, 24, 32` in the paper are not formalized. No proof uses
  them.
- The converse that every smooth word is a factor of a smooth sequence is not proved here and not used.

## The source

Johnny Paglino, *Unequal letter frequencies in smooth sequences over two letters of different parity*,
December 2026, hexagon:2612.09337. The definitions of derivatives and smooth words are those of Cassaigne
and Henry (arXiv:2611.38850v2, Section 1), for the alphabet `{1, b}`.

The paper quotes from the literature that fixed points of primitive substitutions are linearly recurrent
and have uniform frequencies, and that factors of smooth sequences are smooth words. All of this is
proved here in the form that is needed.

## Files

| File in `SmoothFrequencies/` | Content | In the paper |
| --- | --- | --- |
| `Statement.lean` | The definitions of `Challenge.lean`, repeated | Section 1 |
| `Table.lean` | The 24 symbols, the substitutions and the lemma on neighbours | Section 2 |
| `Runs.lean` | Existence and uniqueness of the sequence, the complement | Section 3 |
| `PrimitiveMatrix.lean`, `Blocks.lean`, `Recurrence.lean` | Frequencies, linear recurrence and the number of factors for sequences built from blocks | quoted there |
| `Matrix.lean`, `Bounds.lean` | The matrix of the table, the frequency, its bounds and its irrationality | Sections 3 and 5 |
| `Cuts.lean`, `TwoSided.lean`, `Mirror.lean` | A word of the sequence whose reversal is not a factor | Section 6 |
| `Shift.lean` | Spaces of two-sided sequences and invariant measures | Section 7 |
| `Words.lean` | Factors of smooth sequences are smooth words | quoted there |
| `Main.lean` | The theorems for the definitions of `Challenge.lean` | Section 7 |

## How it was made

The author is Johnny Paglino (ORCID [0009-0004-6768-9612](https://orcid.org/0009-0004-6768-9612)).
The result was discovered with AI research tools, directed by the author. The text of the paper and the
Lean files were written mainly by AI tools. AI systems refereed the proof in the paper. **No person has
checked the proof line by line, and there has been no peer review.** The author relies on the formal
proof for the details.

The proof contains no `sorry` and no `native_decide`. It uses only Lean's three standard axioms:
`propext`, `Classical.choice` and `Quot.sound`. The fifteen `sorry`s in `Challenge.lean` are deliberate:
that file only states the theorems.

## Checking it

The project uses Lean and Mathlib v4.36.0.

```text
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

The last command needs Linux and `bubblewrap`. GitHub Actions runs all of these checks. The layout and
the scripts come from the [Palomar](https://palomar-registry.org/) template; submissions to Palomar go
through <https://submit.palomar-registry.org/>.

## Licence

Apache License 2.0, see `LICENSE`. The paper has its own licence.
