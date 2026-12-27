module

public import SmoothFrequencies.TwoSided
public import SmoothFrequencies.Bounds
public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
public import Mathlib.Topology.Instances.Nat

@[expose] public section

/-!
# Spaces of two-sided sequences

`YY x` is the space of the two-sided sequences whose words all stand in the one-sided sequence `x`.
It is nonempty, closed and invariant under shifts. A compact space of this kind has an invariant
probability measure.
-/

namespace SmoothWords.Internal

open Filter

variable {b n m D : ℕ} {p q i j : ℤ} {r : ℕ → ℤ → ℕ} {c : ℕ → ℤ → ℤ} {z y : ℤ → ℕ}

lemma pick {α : Type*} (U : Ultrafilter ℕ) {f : ℕ → α} {s : Set α} (hs : s.Finite)
    (h : ∀ n, f n ∈ s) : ∃ v ∈ s, ∀ᶠ n in (U : Filter ℕ), f n = v :=
  (Ultrafilter.eventually_exists_mem_iff (P := fun v n => f n = v) hs).mp
    (Eventually.of_forall fun n => ⟨f n,h n,rfl⟩)

lemma let_finite (b : ℕ) : {n | Let b n}.Finite := by
  have : {n | Let b n} = {1,b} := rfl
  rw [this]; exact Set.toFinite _

/-- The shift by p places. -/
def Sh (p : ℤ) (z : ℤ → ℕ) (m : ℤ) : ℕ := z (p+m)

/-! Words of X. -/

lemma long_R (b1 : 1 < b) (D : ℕ) : D ≤ (RR b D).length := by
  unfold RR; rw [← fst_const]; exact Wd_long b1 D fun _ => Or.inr rfl

open Filter MeasureTheory

variable {b k n m D : ℕ} {p q i j : ℤ} {z y : ℤ → ℕ}

/-- A set of sequences is closed if it holds every sequence that its elements agree with on
every window around 0. -/
lemma closed_of {S : Set (ℤ → ℕ)}
    (h : ∀ z, (∀ N : ℕ, ∃ y ∈ S, ∀ m : ℤ, |m| ≤ N → y m = z m) → z ∈ S) : IsClosed S := by
  refine isClosed_of_closure_subset fun z hz => h z fun N => ?_
  have o : IsOpen (Set.pi (Set.Icc (-(N:ℤ)) N) fun m => ({z m} : Set ℕ)) :=
    isOpen_set_pi (Set.finite_Icc _ _) fun m _ => isOpen_discrete _
  obtain ⟨y,a,b⟩ := mem_closure_iff.mp hz _ o fun m _ => rfl
  exact ⟨y,b,fun m hm => a m (abs_le.mp hm)⟩

lemma compact_of {S : Set (ℤ → ℕ)} (hS : IsClosed S) (h : ∀ z ∈ S, ∀ n, Let b (z n)) :
    IsCompact S :=
  (isCompact_univ_pi fun _ : ℤ => (let_finite b).isCompact).of_isClosed_subset hS
    fun z hz n _ => h z hz n

/-- A subsystem: a nonempty closed set that every shift maps into itself. -/
structure System (S : Set (ℤ → ℕ)) : Prop where
  ne : S.Nonempty
  closed : IsClosed S
  shift : ∀ z ∈ S, ∀ p, Sh p z ∈ S

/-! The system of a one-sided sequence. -/

/-- The two-sided sequences all of whose words stand in x. -/
def YY (x : ℕ → ℕ) : Set (ℤ → ℕ) :=
  {z | ∀ (p : ℤ) (n : ℕ), ∃ a, ∀ j < n, z (p+(j:ℕ)) = x (a+j)}

lemma YY_system {x : ℕ → ℕ} (two : ∀ n, Let b (x n)) : System (YY x) := by
  refine ⟨?_,closed_of fun z h p n => ?_,fun z h p q n => ?_⟩
  · choose z _ hz using fun m : ℤ => pick (hyperfilter ℕ) (let_finite b)
      (f := fun n : ℕ => x (n+m).toNat) fun n => two _
    refine ⟨z,fun p n => ?_⟩
    have big : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), p.natAbs ≤ N :=
      Nat.hyperfilter_le_atTop (eventually_ge_atTop _)
    have all : ∀ᶠ N : ℕ in (hyperfilter ℕ : Filter ℕ),
        ∀ j ∈ Finset.range n, x ((N:ℤ)+(p+(j:ℕ))).toNat = z (p+(j:ℕ)) :=
      (Filter.eventually_all_finset _).mpr fun j _ => hz _
    obtain ⟨N,g,e⟩ := (big.and all).exists
    refine ⟨((N:ℤ)+p).toNat,fun j hj => ?_⟩
    rw [← e j (Finset.mem_range.mpr hj)]
    congr 1; omega
  · obtain ⟨y,hy,e⟩ := h (p.natAbs+n)
    obtain ⟨a,ha⟩ := hy p n
    exact ⟨a,fun j hj => by rw [← ha j hj]; exact (e _ (by rw [abs_le]; omega)).symm⟩
  · obtain ⟨a,ha⟩ := h (p+q) n
    exact ⟨a,fun j hj => by rw [← ha j hj,add_assoc]; rfl⟩

lemma YY_let {x : ℕ → ℕ} (two : ∀ n, Let b (x n)) (h : z ∈ YY x) (n : ℤ) : Let b (z n) := by
  obtain ⟨a,ha⟩ := h n 1
  have := ha 0 Nat.zero_lt_one
  rw [Nat.cast_zero,add_zero] at this
  rw [this]; exact two _

/-- The letter b has the frequency f in z, uniformly in the place. -/
def ZFreq (b : ℕ) (z : ℤ → ℕ) (f : ℝ) : Prop := ∀ ε > 0, ∃ N : ℕ, ∀ l ≥ N, ∀ a : ℤ,
  |(((Finset.range l).filter fun j : ℕ => z (a+(j:ℕ)) = b).card : ℝ)-f*l| ≤ ε*l

lemma YY_freq {x : ℕ → ℕ} {f : ℝ} (F : UFreq b x f) (h : z ∈ YY x) : ZFreq b z f :=
    fun ε he => by
  obtain ⟨N,hN⟩ := F ε he
  refine ⟨N,fun l hl a => ?_⟩
  obtain ⟨e,h⟩ := h a l
  have := hN l hl e
  rwa [Finset.filter_congr (q := fun j => x (e+j) = b) fun j hj => by
    rw [h j (Finset.mem_range.mp hj)]]

lemma ZFreq.unique {f g : ℝ} (F : ZFreq b z f) (G : ZFreq b z g) : f = g :=
  UFreq.unique (x := fun n => z n) (fun ε he => by
    obtain ⟨N,h⟩ := F ε he
    exact ⟨N,fun l hl a => by have := h l hl a; push_cast; exact this⟩) fun ε he => by
    obtain ⟨N,h⟩ := G ε he
    exact ⟨N,fun l hl a => by have := h l hl a; push_cast; exact this⟩

lemma sh_cont (p : ℤ) : Continuous (Sh p) := continuous_pi fun m => continuous_apply (p+m)

/-- Every compact subsystem has an invariant probability measure. -/
lemma measure_ex {S : Set (ℤ → ℕ)} (h : System S) (hc : IsCompact S) :
    ∃ μ : Measure (ℤ → ℕ), MeasurePreserving (Sh 1) μ μ ∧ IsProbabilityMeasure μ ∧ μ Sᶜ = 0 := by
  obtain ⟨μ,a,-,b,s⟩ :=
    exists_measurePreserving_probabilityMeasure_of_compact_forwardInvariant hc h.ne
      (sh_cont 1).continuousOn (fun z hz => h.shift z hz 1) (sh_cont 1).measurable
  refine ⟨μ,a,b,measure_mono_null (Set.compl_subset_compl.mpr s) ?_⟩
  exact Measure.measure_compl_support

end SmoothWords.Internal
