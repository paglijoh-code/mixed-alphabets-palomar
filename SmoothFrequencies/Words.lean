module

public import SmoothFrequencies.Statement
public import SmoothFrequencies.Cuts

@[expose] public section

/-!
# Every factor of a smooth sequence is a smooth word

The finite derivative of a nonempty factor of `x` is a shorter factor of `D(x)`. The theorem follows by
induction on the length. The paper quotes it from the literature.
-/

namespace SmoothWords.Internal

variable {b k n m a : ℕ} {x y : ℕ → ℕ} {z : ℤ → ℕ}

/-! ## Finite derivatives of factors -/

lemma factor_length (x : ℕ → ℕ) (a n : ℕ) : (factor x a n).length = n := by simp [factor]

lemma factor_get (x : ℕ → ℕ) (a n i : ℕ) (h : i < (factor x a n).length) :
    (factor x a n)[i] = x (a+i) := by simp [factor]

lemma factor_add (x : ℕ → ℕ) (a n m : ℕ) :
    factor x a (n+m) = factor x a n ++ factor x (a+n) m := by
  unfold factor
  rw [List.range_add,List.map_append,List.map_map]
  congr 1
  exact List.map_congr_left fun j _ => by rw [Function.comp_apply,Nat.add_assoc]

lemma factor_one (x : ℕ → ℕ) (a : ℕ) : factor x a 1 = [x a] := rfl

lemma factor_const {c : ℕ} (h : ∀ j < n, x (a+j) = c) : factor x a n = List.replicate n c := by
  rw [List.eq_replicate_iff]
  refine ⟨factor_length x a n,fun d hd => ?_⟩
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hd
  exact h j (List.mem_range.mp hj)

lemma runLengths_const {c : ℕ} (hn : 0 < n) : runLengths (List.replicate n c) = [n] := by
  unfold runLengths
  rw [List.splitBy_of_isChain (by simp; omega)
    (List.isChain_replicate_of_rel n (by simp))]
  simp

/-- A run in front of a word that begins with another letter. -/
lemma runLengths_cons {c : ℕ} {w : List ℕ} (hn : 0 < n) (h : ∀ d ∈ w.head?, c ≠ d) :
    runLengths (List.replicate n c ++ w) = n :: runLengths w := by
  have := runLengths_const (c := c) hn
  unfold runLengths at this ⊢
  rw [List.splitBy_append,List.map_append,this,List.singleton_append]
  intro d hd e he
  have : d = c := List.eq_of_mem_replicate (List.mem_of_getLast? hd)
  subst this
  exact beq_eq_false_iff_ne.mpr (h e he)

lemma factor_head (hn : 0 < n) : (factor x a n).head? = some (x a) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [show 0+m+1 = 1+m by omega,factor_add,factor_one]; rfl

/-- The run lengths of a factor that starts with a run. -/
lemma runLengths_start (h : IsD x y) (n : ℕ) (hn : 0 < n) (i : ℕ) :
    ∃ m q, 1 ≤ q ∧ q ≤ y (i+m) ∧ m+q ≤ n ∧
      runLengths (factor x (Su y i) n) = factor y i m ++ [q] := by
  induction n using Nat.strong_induction_on generalizing i with
  | _ n ih =>
  obtain ⟨p,c,ne⟩ := h i
  rcases Nat.lt_or_ge (y i) n with l | l
  · obtain ⟨m,q,q1,q2,s,e⟩ := ih (n-y i) (by omega) (by omega) (i+1)
    refine ⟨1+m,q,q1,by rw [← Nat.add_assoc]; exact q2,by omega,?_⟩
    rw [show n = y i+(n-y i) by omega,factor_add,factor_const c,← Su_succ,
      runLengths_cons p fun d hd => ?_,e,factor_add y i 1 m,factor_one]
    · rfl
    · rw [factor_head (by omega)] at hd
      obtain rfl := Option.some.inj hd
      exact ne.symm
  · exact ⟨0,n,hn,l,by omega,by
      rw [factor_const fun j hj => c j (by omega),runLengths_const hn]; rfl⟩

lemma cutEnds_two (b p q : ℕ) (l : List ℕ) :
    cutEnds b (p :: (l ++ [q])) = cut b p ++ l ++ cut b q := by
  cases l with
  | nil => rfl
  | cons d l =>
    show cut b p ++ ((d :: l) ++ [q]).dropLast ++ cut b (((d :: l) ++ [q]).getLast (by simp)) = _
    rw [List.dropLast_concat,List.getLast_concat]

lemma cut_left (hy : ∀ n, Let b (y n)) {p i : ℕ} (hp : p ≤ y i) (p1 : 1 ≤ p) :
    ∃ i' m, m+1 ≤ p ∧ i'+m = i+1 ∧ cut b p = factor y i' m := by
  unfold cut
  split
  · exact ⟨i+1,0,by omega,rfl,rfl⟩
  · refine ⟨i,1,by omega,rfl,?_⟩
    rw [factor_one]
    rcases hy i with e | e
    · omega
    · rw [e]

lemma cut_right (hy : ∀ n, Let b (y n)) {p i : ℕ} (hp : p ≤ y i) (p1 : 1 ≤ p) :
    ∃ m, m+1 ≤ p ∧ cut b p = factor y i m := by
  unfold cut
  split
  · exact ⟨0,by omega,rfl⟩
  · refine ⟨1,by omega,?_⟩
    rw [factor_one]
    rcases hy i with e | e
    · omega
    · rw [e]

/-- A nonempty factor of x is derivable, and its finite derivative is a shorter factor of D(x). -/
lemma factor_step (b1 : 1 < b) (h : IsD x y) (hx : ∀ n, Let b (x n)) (hy : ∀ n, Let b (y n))
    (a : ℕ) (hn : 0 < n) : IsDerivable b (factor x a n) ∧
      ∃ i m, m < n ∧ finiteDerivative b (factor x a n) = factor y i m := by
  have le (i : ℕ) : y i ≤ b := by rcases hy i with e | e <;> omega
  have lx : ∀ d ∈ factor x a n, d = 1 ∨ d = b := fun d hd => by
    obtain ⟨j,-,rfl⟩ := List.mem_map.mp hd; exact hx _
  obtain ⟨i,j,hj,rfl⟩ := Su_ex (fun n => (h n).1) a
  obtain ⟨-,c,ne⟩ := h i
  have c' (d : ℕ) (hd : d < y i-j) : x (Su y i+j+d) = x (Su y i) := by
    rw [Nat.add_assoc]; exact c _ (by omega)
  rcases Nat.lt_or_ge (y i-j) n with l | l
  · obtain ⟨m,q,q1,q2,s,e⟩ := runLengths_start h (n-(y i-j)) (by omega) (i+1)
    have R : runLengths (factor x (Su y i+j) n) = (y i-j) :: (factor y (i+1) m ++ [q]) := by
      rw [← e]
      conv_lhs => rw [show n = (y i-j)+(n-(y i-j)) by omega]
      rw [factor_add,factor_const c',show Su y i+j+(y i-j) = Su y (i+1) by rw [Su_succ]; omega,
        runLengths_cons (by omega) fun d hd => ?_]
      rw [factor_head (by omega)] at hd
      obtain rfl := Option.some.inj hd
      exact ne.symm
    refine ⟨⟨lx,fun p hp => ?_,fun p hp => ?_⟩,?_⟩
    · rw [R,List.mem_cons,List.mem_append,List.mem_singleton] at hp
      rcases hp with rfl | hp | rfl
      · have := le i; omega
      · obtain ⟨j,-,rfl⟩ := List.mem_map.mp hp; exact le _
      · exact q2.trans (le _)
    · rw [R,List.tail_cons,List.dropLast_concat] at hp
      obtain ⟨j,-,rfl⟩ := List.mem_map.mp hp; exact hy _
    · obtain ⟨i',m1,h1,s1,e1⟩ := cut_left hy (Nat.sub_le (y i) j) (by omega)
      obtain ⟨m2,h2,e2⟩ := cut_right hy q2 q1
      refine ⟨i',m1+m+m2,by omega,?_⟩
      unfold finiteDerivative
      rw [R,cutEnds_two,e1,e2,factor_add,factor_add,s1,show i'+(m1+m) = i+1+m by omega]
  · have R : runLengths (factor x (Su y i+j) n) = [n] := by
      rw [factor_const fun d hd => c' d (by omega),runLengths_const hn]
    refine ⟨⟨lx,fun p hp => ?_,fun p hp => ?_⟩,?_⟩
    · rw [R,List.mem_singleton] at hp
      have := le i; omega
    · rw [R] at hp; simp at hp
    · obtain ⟨i',m,h1,-,e⟩ := cut_left hy (show n ≤ y i by omega) hn
      exact ⟨i',m,by omega,by unfold finiteDerivative; rw [R]; exact e⟩

lemma smooth_nil (b : ℕ) : IsSmoothWord b [] := fun n => by
  have : (finiteDerivative b)^[n] [] = [] := Function.iterate_fixed rfl n
  rw [this]
  simp [IsDerivable,runLengths]

/-- Every factor of a smooth sequence is a smooth word. -/
theorem factor_smooth (b1 : 1 < b) (h : Smooth b x) (a n : ℕ) : IsSmoothWord b (factor x a n) := by
  obtain ⟨r,rfl,two,der⟩ := h
  suffices H : ∀ n i a, IsSmoothWord b (factor (r i) a n) from H n 0 a
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i a
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact smooth_nil b
  obtain ⟨d,i',m,hm,e⟩ := factor_step b1 (der i) (two i) (two (i+1)) a hn
  intro t
  cases t with
  | zero => exact d
  | succ t => rw [Function.iterate_succ_apply,e]; exact ih m hm (i+1) i' t

end SmoothWords.Internal
