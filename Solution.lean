module

public import SmoothFrequencies

@[expose] public section

/-!
# Proved solution

The theorems of `Challenge.lean`, with the same statements, proved from the library
`SmoothFrequencies`.
-/

namespace SmoothWords

open MeasureTheory

/-- For `b = 8k` there is exactly one sequence with the property `IsPeriodTwo b`. The theorems below
that assume `IsPeriodTwo (8 * k) x` are about this sequence. -/
theorem existsUnique_isPeriodTwo {k : ℕ} (hk : 1 ≤ k) : ∃! x : ℕ → ℕ, IsPeriodTwo (8 * k) x :=
  Internal.existsUnique_isPeriodTwo hk

/-- The sequence is smooth. -/
theorem isSmooth {k : ℕ} (hk : 1 ≤ k) {x : ℕ → ℕ} (hx : IsPeriodTwo (8 * k) x) : IsSmooth (8 * k) x :=
  Internal.isSmooth hk hx

/-- **Theorem 1(a).** The sequence is morphic. -/
theorem isMorphic {k : ℕ} (hk : 1 ≤ k) {x : ℕ → ℕ} (hx : IsPeriodTwo (8 * k) x) : IsMorphic x :=
  Internal.isMorphic hk hx

/-- **Theorem 1(b).** The sequence is linearly recurrent. -/
theorem isLinearlyRecurrent {k : ℕ} (hk : 1 ≤ k) {x : ℕ → ℕ} (hx : IsPeriodTwo (8 * k) x) :
    IsLinearlyRecurrent x :=
  Internal.isLinearlyRecurrent hk hx

/-- **Theorem 1(b).** The number of factors of length `n ≥ 1` is at most `C n` for a constant `C`. -/
theorem complexity {k : ℕ} (hk : 1 ≤ k) {x : ℕ → ℕ} (hx : IsPeriodTwo (8 * k) x) :
    ∃ C : ℕ, ∀ n ≥ 1, {w ∈ language x | w.length = n}.Finite ∧
      {w ∈ language x | w.length = n}.ncard ≤ C * n :=
  Internal.complexity hk hx

/-- **Theorem 1(c).** The letter `b = 8k` has a uniform frequency `f` in the sequence. It is
irrational, and `(4k - 1) / (8k - 1) < f < 1/2`. -/
theorem frequency {k : ℕ} (hk : 1 ≤ k) {x : ℕ → ℕ} (hx : IsPeriodTwo (8 * k) x) :
    ∃ f : ℝ, HasUniformFrequency (8 * k) x f ∧ Irrational f ∧
      (4 * k - 1) / (8 * k - 1) < f ∧ f < 1 / 2 :=
  Internal.frequency hk hx

/-- Every factor of a smooth sequence is a smooth word, over every alphabet `{1, b}` with `b ≥ 2`. The
paper quotes this from the literature. -/
theorem isSmoothWord_of_mem_language {b : ℕ} (hb : 1 < b) {x : ℕ → ℕ} (hx : IsSmooth b x) :
    ∀ w ∈ language x, IsSmoothWord b w :=
  Internal.language_smooth hb hx

/-- **Theorem 2(a).** The complement of the sequence is smooth. -/
theorem isSmooth_complement {k : ℕ} (hk : 1 ≤ k) {x : ℕ → ℕ} (hx : IsPeriodTwo (8 * k) x) :
    IsSmooth (8 * k) (complement (8 * k) x) :=
  Internal.complement_smooth hk hx

/-- **Theorem 2(a).** If `b` has the uniform frequency `f` in the sequence, then it has the uniform
frequency `1 - f` in the complement, and `1 - f > 1/2`. -/
theorem frequency_complement {k : ℕ} (hk : 1 ≤ k) {x : ℕ → ℕ} (hx : IsPeriodTwo (8 * k) x) {f : ℝ}
    (hf : HasUniformFrequency (8 * k) x f) :
    HasUniformFrequency (8 * k) (complement (8 * k) x) (1 - f) ∧ 1 / 2 < 1 - f :=
  Internal.complement_frequency hk hx hf

/-- **Theorem 2(a).** The share of the letter `b = 8k` in a smooth word has no limit as the length of
the word tends to infinity. -/
theorem no_limit_of_frequencies {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ l : ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ w : List ℕ, IsSmoothWord (8 * k) w → N ≤ w.length →
      |(w.count (8 * k) : ℝ) / w.length - l| < ε :=
  Internal.no_limit hk

/-- **Theorem 2(b).** Neither the sequence nor its complement contains all factors of the other. -/
theorem not_language_subset {k : ℕ} (hk : 1 ≤ k) {x : ℕ → ℕ} (hx : IsPeriodTwo (8 * k) x) :
    ¬ language x ⊆ language (complement (8 * k) x) ∧
      ¬ language (complement (8 * k) x) ⊆ language x :=
  Internal.languages hk hx

/-- **Theorem 2(b).** There is a smooth word that is not a factor of the sequence. -/
theorem exists_isSmoothWord_not_mem_language {k : ℕ} (hk : 1 ≤ k) {x : ℕ → ℕ}
    (hx : IsPeriodTwo (8 * k) x) : ∃ w, IsSmoothWord (8 * k) w ∧ w ∉ language x :=
  Internal.missing_word hk hx

/-- **Theorem 2(c).** The space `X` of the two-sided sequences whose finite factors are smooth words is
a subshift, and it is not minimal: it contains a smaller subshift. -/
theorem smoothShift_not_minimal {k : ℕ} (hk : 1 ≤ k) :
    IsSubshift (smoothShift (8 * k)) ∧
      ∃ S, IsSubshift S ∧ S ⊆ smoothShift (8 * k) ∧ S ≠ smoothShift (8 * k) :=
  Internal.not_minimal hk

/-- **Theorem 2(c).** The space `X` is not uniquely ergodic: it carries two different invariant
probability measures. -/
theorem smoothShift_not_uniquelyErgodic {k : ℕ} (hk : 1 ≤ k) :
    ∃ μ ν : Measure (ℤ → ℕ), μ ≠ ν ∧
      IsInvariantOn (smoothShift (8 * k)) μ ∧ IsInvariantOn (smoothShift (8 * k)) ν :=
  Internal.not_uniquely_ergodic hk

/-- **Theorem 2(d).** There is a factor of the sequence whose reversal is not a factor. -/
theorem exists_reverse_not_mem_language {k : ℕ} (hk : 1 ≤ k) {x : ℕ → ℕ}
    (hx : IsPeriodTwo (8 * k) x) : ∃ w ∈ language x, w.reverse ∉ language x :=
  Internal.not_reversal hk hx

end SmoothWords
