import ClockMeasure
open Set MeasureTheory Filter Topology
namespace ClockTests
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]


noncomputable section
open Classical

def acceptStep (n s : ℕ) (V P : Set Ω) : Set Ω :=
  if μ.real (V ∪ P) ≤ eps n ∧ μ.real (V ∪ P) ≤ μ.real V + eps s then V ∪ P else V

def keep (n : ℕ) (P : ℕ → Set Ω) : ℕ → Set Ω
  | 0 => acceptStep μ n 0 ∅ (P 0)
  | s+1 => acceptStep μ n (s+1) (keep n P s) (P (s+1))

variable (n : ℕ) (P : ℕ → Set Ω)

omit [IsFiniteMeasure μ] in
theorem keep_mono : Monotone (keep μ n P) := by
  apply monotone_nat_of_le_succ
  intro s
  rw [keep,acceptStep]
  split
  · exact subset_union_left
  · exact Subset.rfl

omit [IsFiniteMeasure μ] in
theorem keep_cap (s : ℕ) : μ.real (keep μ n P s) ≤ eps n := by
  induction s with
  | zero =>
    rw [keep,acceptStep]
    split
    · rename_i e; exact e.1
    · rw [measureReal_empty]; exact (eps_pos _).le
  | succ s ih =>
    rw [keep,acceptStep]
    split
    · rename_i e; exact e.1
    · exact ih

omit [IsFiniteMeasure μ] in
theorem keep_inc (s : ℕ) :
    μ.real (keep μ n P (s+1)) ≤ μ.real (keep μ n P s) + eps (s+1) := by
  rw [keep,acceptStep]
  split
  · rename_i h; exact h.2
  · exact le_add_of_nonneg_right (eps_pos _).le

omit [IsFiniteMeasure μ] in
theorem keep_finite {C : Pieces Ω} (hc : ∀ s, C.Has (P s)) (s : ℕ) :
    C.Has (keep μ n P s) := by
  induction s with
  | zero =>
    rw [keep,acceptStep]
    split
    · exact C.union C.empty (hc _)
    · exact C.empty
  | succ s ih =>
    rw [keep,acceptStep]
    split
    · exact C.union ih (hc _)
    · exact ih

def checked {C : Pieces Ω} (hc : ∀ s, C.Has (P s)) : Name μ C n where
  approx := keep μ n P
  finite := keep_finite μ n P hc
  mono := keep_mono μ n P
  cap := mass_le μ (keep_mono μ n P) _ (keep_cap μ n P)
  rate := mass_tail μ (keep_mono μ n P) (keep_inc μ n P)

/-- Accelerating the input by one stage makes the next increment affordable. -/
theorem keep_exact {C : Pieces Ω} (p : Name μ C n) (s : ℕ) :
    keep μ n (fun k => p.approx (k+1)) s = p.approx (s+1) := by
  have b (j : ℕ) : μ.real (p.approx j) ≤ μ.real p.value :=
    measureReal_mono (subset_iUnion _ j)
  induction s with
  | zero =>
    rw [keep,acceptStep,empty_union,measureReal_empty,zero_add,if_pos]
    have t : eps n ≤ 0 + eps 0 := by simpa using eps_anti (Nat.zero_le n)
    exact ⟨(b _).trans p.cap,((b _).trans p.cap).trans t⟩
  | succ s ih =>
    rw [keep,ih,acceptStep,union_eq_self_of_subset_left (p.mono (Nat.le_succ _)),if_pos]
    exact ⟨(b _).trans p.cap,(b _).trans (p.rate _)⟩

theorem checked_exact {C : Pieces Ω} (p : Name μ C n) :
    (checked μ n (fun k => p.approx (k+1)) (fun k => p.finite (k+1))).value = p.value := by
  ext x
  simp only [Name.value,checked,keep_exact,mem_iUnion]
  exact ⟨fun ⟨j,h⟩ => ⟨_,h⟩,fun ⟨j,h⟩ => ⟨j,p.mono (Nat.le_succ _) h⟩⟩

end

end ClockTests

#print axioms ClockTests.keep_mono
#print axioms ClockTests.keep_cap
#print axioms ClockTests.keep_inc
#print axioms ClockTests.keep_finite
#print axioms ClockTests.keep_exact
#print axioms ClockTests.checked_exact
