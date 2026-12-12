import ClockMeasure
open Set MeasureTheory Filter Topology
namespace ClockTests
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]


def block (A : ℕ → Set Ω) (n : ℕ) : ℕ → Set Ω
  | 0 => ∅
  | s+1 => block A n s ∪ A (n+s+1)

omit [MeasurableSpace Ω] in
theorem block_mono (A : ℕ → Set Ω) (n : ℕ) : Monotone (block A n) := by
  apply monotone_nat_of_le_succ
  intro s
  rw [block]
  exact subset_union_left

omit [MeasurableSpace Ω] in
theorem block_mem (A : ℕ → Set Ω) (n s : ℕ) (x : Ω) :
    x ∈ block A n s ↔ ∃ j, n < j ∧ j ≤ n+s ∧ x ∈ A j := by
  induction s with
  | zero =>
    rw [block]
    exact ⟨fun h => False.elim h, fun ⟨j,h,t,_⟩ => by omega⟩
  | succ s ih =>
    rw [block,mem_union,ih]
    constructor
    · rintro (⟨j,h,b,e⟩|v)
      · exact ⟨j,h,by omega,e⟩
      · exact ⟨_,by omega,by omega,v⟩
    · rintro ⟨j,h,b,e⟩
      by_cases t : j = n+s+1
      · exact .inr (t ▸ e)
      · exact .inl ⟨_,h,by omega,e⟩

omit [MeasurableSpace Ω] in
theorem block_has {C : Pieces Ω} {A : ℕ → Set Ω} (hc : ∀ j, C.Has (A j))
    (n s : ℕ) : C.Has (block A n s) := by
  induction s with
  | zero => exact C.empty
  | succ s ih => exact C.union ih (hc _)

omit [IsFiniteMeasure μ] in
theorem block_mass {A : ℕ → Set Ω} (b : ∀ n, μ.real (A n) ≤ eps n) (n s : ℕ) :
    μ.real (block A n s) ≤ eps n - eps (n+s) := by
  induction s with
  | zero => simp [block]
  | succ s ih =>
    rw [block,← Nat.add_assoc]
    linarith [measureReal_union_le (μ:=μ) (block A n s) (A (n+s+1)), b (n+s+1),eps_next (n+s)]

def limName {C : Pieces Ω} (A : ℕ → Set Ω) (hc : ∀ j, C.Has (A j))
    (b : ∀ n, μ.real (A n) ≤ eps n) (n : ℕ) : Name μ C n where
  approx := block A n
  finite := block_has hc n
  mono := block_mono _ _
  cap := mass_le μ (block_mono A n) _ fun s =>
    (block_mass μ b n s).trans (sub_le_self _ (eps_pos _).le)
  rate := mass_tail μ (block_mono A n) fun s => by
    rw [block]
    exact (measureReal_union_le _ _).trans
      (add_le_add le_rfl ((b _).trans (eps_anti (by omega))))

theorem lim_exact {C : Pieces Ω} (A : ℕ → Set Ω) (hc : ∀ j, C.Has (A j))
    (b : ∀ n, μ.real (A n) ≤ eps n) (x : Ω) :
    Failed (limName μ A hc b) x ↔ ∀ n, ∃ j, n < j ∧ x ∈ A j := by
  constructor
  · intro h n
    obtain ⟨s,hs⟩ := mem_iUnion.mp (h n)
    obtain ⟨j,hj,_,e⟩ := (block_mem A n s x).mp hs
    exact ⟨_,hj,e⟩
  · intro h n
    obtain ⟨j,hj,e⟩ := h n
    exact mem_iUnion.mpr ⟨j,(block_mem A n j x).mpr ⟨j,hj,by omega,e⟩⟩

end ClockTests

#print axioms ClockTests.block_mono
#print axioms ClockTests.block_mem
#print axioms ClockTests.block_has
#print axioms ClockTests.block_mass
#print axioms ClockTests.lim_exact
