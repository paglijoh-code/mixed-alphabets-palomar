module

public import SmoothFrequencies.Words
public import SmoothFrequencies.Mirror

@[expose] public section

/-!
# The theorems for the published definitions

The results on the constructed sequence `xs k` are moved to every sequence that satisfies
`IsPeriodTwo`, and to the definitions of `Challenge.lean`.
-/

namespace SmoothWords.Internal

open MeasureTheory

variable {b k n m a : ℕ} {x y : ℕ → ℕ} {z : ℤ → ℕ}

lemma smooth_iff : IsSmooth b x ↔ Smooth b x := by
  constructor
  · rintro ⟨two,r,rfl,h⟩
    refine ⟨r,rfl,fun i => ?_,fun i => (h i).2⟩
    cases i with
    | zero => exact two
    | succ i => exact (h i).1
  · rintro ⟨r,rfl,two,h⟩
    exact ⟨two 0,r,rfl,fun i => ⟨two (i+1),h i⟩⟩

lemma period_two (hk : 1 ≤ k) : IsPeriodTwo (8*k) (xs k) := by
  obtain ⟨a,b,c,d,e,f,-⟩ := solution hk
  exact ⟨a,e,ys k,⟨b,c⟩,f,a,d⟩

lemma period_two_eq (hk : 1 ≤ k) (h : IsPeriodTwo (8*k) x) : x = xs k := by
  obtain ⟨a,e,y,⟨b,c⟩,f,-,d⟩ := h
  exact ((solution hk).2.2.2.2.2.2 x y a b c d e f).1

lemma count_eq (b : ℕ) (x : ℕ → ℕ) (a n : ℕ) : (factor x a n).count b =
    ((Finset.range n).filter fun j => x (a+j) = b).card := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [factor_add,factor_one,List.count_append,ih,Finset.range_add_one,Finset.filter_insert]
    split
    · next h => rw [Finset.card_insert_of_notMem (by simp),h]; simp
    · next h => rw [List.count_eq_zero_of_not_mem (by simpa using Ne.symm h)]; rfl

lemma freq_iff {f : ℝ} : HasUniformFrequency b x f ↔ UFreq b x f := by
  unfold HasUniformFrequency UFreq
  simp only [count_eq]

lemma factor_eq_iff {x y : ℕ → ℕ} {a e n : ℕ} :
    factor x e n = factor y a n ↔ ∀ j < n, x (e+j) = y (a+j) := by
  unfold factor
  rw [List.map_inj_left]
  exact ⟨fun h j hj => h j (List.mem_range.mpr hj),fun h j hj => h j (List.mem_range.mp hj)⟩

lemma language_iff {w : List ℕ} : w ∈ language x ↔ Fc w x := by
  constructor
  · rintro ⟨a,n,rfl⟩
    exact ⟨a,fun i h => factor_get x a n i h⟩
  · rintro ⟨e,h⟩
    exact ⟨e,w.length,List.ext_getElem (factor_length _ _ _).symm fun i h1 h2 => by
      rw [factor_get]; exact h i h1⟩

lemma language_sub {x y : ℕ → ℕ} : language x ⊆ language y ↔ Sub x y := by
  constructor
  · intro h n a
    obtain ⟨e,m,q⟩ := h ⟨a,n,rfl⟩
    obtain rfl : n = m := by
      have := congrArg List.length q
      rwa [factor_length,factor_length] at this
    exact ⟨e,factor_eq_iff.mp q⟩
  · rintro h w ⟨a,n,rfl⟩
    obtain ⟨e,q⟩ := h n a
    exact ⟨e,n,factor_eq_iff.mpr q⟩

/-! ## The space of smooth words -/

/-- The two-sided sequences whose words stand in a smooth sequence belong to the space. -/
lemma YY_smooth (b1 : 1 < b) (h : Smooth b x) : YY x ⊆ smoothShift b := fun z hz p n => by
  obtain ⟨a,ha⟩ := hz p n
  have : ((List.range n).map fun j : ℕ => z (p+j)) = factor x a n :=
    List.map_congr_left fun j hj => ha j (List.mem_range.mp hj)
  rw [this]
  exact factor_smooth b1 h a n

lemma system_shift {S : Set (ℤ → ℕ)} (h : System S) : IsSubshift S := by
  refine ⟨h.ne,h.closed,Set.Subset.antisymm ?_ fun z hz => ⟨Sh (-1) z,h.shift z hz _,?_⟩⟩
  · rintro _ ⟨z,hz,rfl⟩
    have := h.shift z hz 1
    have e : shift z = Sh 1 z := by funext p; unfold shift Sh; rw [add_comm]
    rw [e]; exact this
  · funext p; unfold shift Sh; congr 1; ring

lemma space_system (ne : (smoothShift b).Nonempty) : System (smoothShift b) := by
  refine ⟨ne,closed_of fun z h p n => ?_,fun z h p q n => ?_⟩
  · obtain ⟨y,hy,e⟩ := h (p.natAbs+n)
    have : ((List.range n).map fun j : ℕ => z (p+j)) = (List.range n).map fun j : ℕ => y (p+j) :=
      List.map_congr_left fun j hj => (e _ (by
        have := List.mem_range.mp hj
        rw [abs_le]; omega)).symm
    rw [this]; exact hy p n
  · have : ((List.range n).map fun j : ℕ => Sh p z (q+j)) =
        (List.range n).map fun j : ℕ => z (p+q+j) :=
      List.map_congr_left fun j _ => by unfold Sh; rw [add_assoc]
    rw [this]; exact h (p+q) n

lemma invariant {S : Set (ℤ → ℕ)} (h : System S) (hc : IsCompact S) :
    ∃ μ, IsInvariantOn S μ := by
  obtain ⟨μ,a,p,c⟩ := measure_ex h hc
  have e : shift = Sh 1 := by funext z p; unfold shift Sh; rw [add_comm]
  exact ⟨μ,p,by rw [e]; exact a,(prob_compl_eq_zero_iff h.closed.measurableSet).mp c⟩

/-! ## Theorem 1 -/

/-- There is exactly one such sequence. -/
theorem existsUnique_isPeriodTwo (hk : 1 ≤ k) : ∃! x : ℕ → ℕ, IsPeriodTwo (8*k) x :=
  ⟨xs k,period_two hk,fun _ h => period_two_eq hk h⟩

theorem isSmooth (hk : 1 ≤ k) (h : IsPeriodTwo (8*k) x) : IsSmooth (8*k) x := by
  rw [period_two_eq hk h,smooth_iff]; exact x_smooth hk

theorem isMorphic (hk : 1 ≤ k) (h : IsPeriodTwo (8*k) x) : IsMorphic x := by
  rw [period_two_eq hk h]
  obtain ⟨S,i,θ,z,g,y,a,b,c,d⟩ := x_morphic hk
  exact ⟨S,inferInstance,θ,z,g,y,a,fun n => ⟨n,b n⟩,fun m i h => c m i h,d⟩

theorem isLinearlyRecurrent (hk : 1 ≤ k) (h : IsPeriodTwo (8*k) x) : IsLinearlyRecurrent x := by
  rw [period_two_eq hk h]
  obtain ⟨L,h⟩ := x_linrec hk
  refine ⟨L,fun n hn a d => ?_⟩
  obtain ⟨e,p,q,r⟩ := h n hn a d
  exact ⟨e,p,q,factor_eq_iff.mpr r⟩

theorem complexity (hk : 1 ≤ k) (h : IsPeriodTwo (8*k) x) : ∃ C : ℕ, ∀ n ≥ 1,
    {w ∈ language x | w.length = n}.Finite ∧ {w ∈ language x | w.length = n}.ncard ≤ C*n := by
  rw [period_two_eq hk h]
  obtain ⟨L,h⟩ := x_complexity hk
  refine ⟨L+1,fun n hn => ?_⟩
  obtain ⟨f,c⟩ := h n hn
  have e : {w ∈ language (xs k) | w.length = n} = List.ofFn '' Perron.Fac (xs k) n := by
    ext w
    constructor
    · rintro ⟨⟨a,m,rfl⟩,l⟩
      rw [factor_length] at l; subst l
      exact ⟨_,⟨a,rfl⟩,List.ext_getElem (by rw [List.length_ofFn,factor_length]) fun i h1 h2 => by
        rw [List.getElem_ofFn,factor_get]⟩
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨⟨a,n,List.ext_getElem (by rw [List.length_ofFn,factor_length]) fun i h1 h2 => by
        rw [List.getElem_ofFn,factor_get]⟩,List.length_ofFn⟩
  rw [e]
  refine ⟨f.image _,(Set.ncard_image_le f).trans (c.trans ?_)⟩
  rw [Nat.add_mul]; omega

theorem frequency (hk : 1 ≤ k) (h : IsPeriodTwo (8*k) x) : ∃ f : ℝ,
    HasUniformFrequency (8*k) x f ∧ Irrational f ∧ (4*k-1)/(8*k-1) < f ∧ f < 1/2 := by
  rw [period_two_eq hk h]
  exact ⟨fb hk,freq_iff.mpr (x_freq hk),fb_irrational hk,fb_bounds hk⟩

/-! ## Theorem 2 -/

/-- Every factor of a smooth sequence is a smooth word. -/
theorem language_smooth (b1 : 1 < b) (h : IsSmooth b x) : ∀ w ∈ language x, IsSmoothWord b w := by
  rintro _ ⟨a,n,rfl⟩
  exact factor_smooth b1 (smooth_iff.mp h) a n

theorem complement_smooth (hk : 1 ≤ k) (h : IsPeriodTwo (8*k) x) :
    IsSmooth (8*k) (complement (8*k) x) := by
  rw [period_two_eq hk h,smooth_iff]; exact (theorem_two hk).1

theorem complement_frequency (hk : 1 ≤ k) (h : IsPeriodTwo (8*k) x) {f : ℝ}
    (hf : HasUniformFrequency (8*k) x f) :
    HasUniformFrequency (8*k) (complement (8*k) x) (1-f) ∧ 1/2 < 1-f := by
  rw [period_two_eq hk h] at hf ⊢
  rw [(freq_iff.mp hf).unique (x_freq hk),freq_iff]
  exact ⟨(theorem_two hk).2.1,(theorem_two hk).2.2.1⟩

/-- The share of the letter b in a smooth word has no limit. -/
theorem no_limit (hk : 1 ≤ k) : ¬ ∃ l : ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ w : List ℕ, IsSmoothWord (8*k) w →
    N ≤ w.length → |(w.count (8*k) : ℝ)/w.length-l| < ε := by
  rintro ⟨l,h⟩
  have b1 : 1 < 8*k := by omega
  have go {x : ℕ → ℕ} {f : ℝ} (s : Smooth (8*k) x) (F : UFreq (8*k) x f) : f = l := by
    refine F.unique fun ε he => ?_
    obtain ⟨N,hN⟩ := h ε he
    refine ⟨N+1,fun n hn a => ?_⟩
    have := hN _ (factor_smooth b1 s a n) (by rw [factor_length]; omega)
    rw [factor_length,count_eq] at this
    have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    generalize (((Finset.range n).filter fun j => x (a+j) = 8*k).card : ℝ) = c at this ⊢
    rw [show c-l*n = (c/n-l)*n by field_simp,abs_mul,abs_of_pos n0]
    exact mul_le_mul_of_nonneg_right this.le n0.le
  have p := go (x_smooth hk) (x_freq hk)
  have q := go (theorem_two hk).1 (theorem_two hk).2.1
  have := (fb_bounds hk).2
  linarith

theorem languages (hk : 1 ≤ k) (h : IsPeriodTwo (8*k) x) :
    ¬ language x ⊆ language (complement (8*k) x) ∧
    ¬ language (complement (8*k) x) ⊆ language x := by
  rw [period_two_eq hk h,language_sub,language_sub]
  exact (theorem_two hk).2.2.2

theorem missing_word (hk : 1 ≤ k) (h : IsPeriodTwo (8*k) x) :
    ∃ w, IsSmoothWord (8*k) w ∧ w ∉ language x := by
  obtain ⟨w,a,b⟩ := Set.not_subset.mp (languages hk h).2
  exact ⟨w,language_smooth (by omega) (complement_smooth hk h) w a,b⟩

theorem not_minimal (hk : 1 ≤ k) : IsSubshift (smoothShift (8*k)) ∧
    ∃ S, IsSubshift S ∧ S ⊆ smoothShift (8*k) ∧ S ≠ smoothShift (8*k) := by
  have b1 : 1 < 8*k := by omega
  have S := YY_system (b := 8*k) (x := xs k) fun n => lt_two k _
  have T := YY_system (b := 8*k) (x := fun n => bar (8*k) (xs k n)) fun n => let_bar _
  have s := YY_smooth b1 (x_smooth hk)
  have t := YY_smooth b1 (theorem_two hk).1
  refine ⟨system_shift (space_system (S.ne.mono s)),_,system_shift S,s,fun e => ?_⟩
  obtain ⟨z,hz⟩ := T.ne
  have := (YY_freq (x_freq hk) (e.symm.subset (t hz))).unique (YY_freq (theorem_two hk).2.1 hz)
  have := (theorem_two hk).2.2.1
  linarith

theorem not_uniquely_ergodic (hk : 1 ≤ k) : ∃ μ ν : Measure (ℤ → ℕ), μ ≠ ν ∧
    IsInvariantOn (smoothShift (8*k)) μ ∧ IsInvariantOn (smoothShift (8*k)) ν := by
  have b1 : 1 < 8*k := by omega
  have two (n : ℕ) : Let (8*k) (xs k n) := lt_two k _
  have two' (n : ℕ) : Let (8*k) (bar (8*k) (xs k n)) := let_bar _
  have S := YY_system two
  have T := YY_system two'
  obtain ⟨μ,μ1,μ2,μ3⟩ := invariant S (compact_of S.closed fun _ h => YY_let two h)
  obtain ⟨ν,ν1,ν2,ν3⟩ := invariant T (compact_of T.closed fun _ h => YY_let two' h)
  have up {A : Set (ℤ → ℕ)} {ρ : Measure (ℤ → ℕ)} (i : IsProbabilityMeasure ρ) (h : ρ A = 1)
      (s : A ⊆ smoothShift (8*k)) : ρ (smoothShift (8*k)) = 1 :=
    le_antisymm prob_le_one (h ▸ measure_mono s)
  refine ⟨μ,ν,?_,⟨μ1,μ2,up μ1 μ3 (YY_smooth b1 (x_smooth hk))⟩,
    ⟨ν1,ν2,up ν1 ν3 (YY_smooth b1 (theorem_two hk).1)⟩⟩
  rintro rfl
  have dis : Disjoint (YY (xs k)) (YY fun n => bar (8*k) (xs k n)) :=
    Set.disjoint_left.mpr fun z a b => by
      have := (YY_freq (x_freq hk) a).unique (YY_freq (theorem_two hk).2.1 b)
      have := (theorem_two hk).2.2.1
      linarith
  have := prob_le_one (μ := μ) (s := YY (xs k) ∪ YY fun n => bar (8*k) (xs k n))
  rw [measure_union dis T.closed.measurableSet,μ3,ν3] at this
  exact absurd this (by norm_num)

theorem not_reversal (hk : 1 ≤ k) (h : IsPeriodTwo (8*k) x) :
    ∃ w ∈ language x, w.reverse ∉ language x := by
  rw [period_two_eq hk h]
  obtain ⟨w,a,b⟩ := not_mirror hk
  exact ⟨w,language_iff.mpr a,fun h => b (language_iff.mp h)⟩

/-! The examples after Cassaigne and Henry's definition, for the alphabet {1, 3}. -/

end SmoothWords.Internal
