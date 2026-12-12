import ClockTail
open Set MeasureTheory Filter Topology
namespace ClockTests
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]


abbrev Bits := ℕ → Bool

def cyl (x : Bits) (n : ℕ) : Set Bits := {y | ∀ i, i < n → y i = x i}

def Fair [MeasurableSpace Bits] (ν : Measure Bits) : Prop :=
  ∀ x n, ν.real (cyl x n) = eps n

/-- The step-bounded output on inputs below the requested length. -/
abbrev Simulation := ℕ → ℕ → ℕ → Option Bool

def Consistent (U : Simulation) : Prop :=
  ∀ e i s t b, s ≤ t → U e i s = some b → U e i t = some b

def Codes (U : Simulation) (e : ℕ) (x : Bits) : Prop :=
  ∀ i, ∃ s, U e i s = some (x i)

def partialWord (U : Simulation) (e s m : ℕ) : Set Bits :=
  {y | ∀ i, i < m → U e i s = some (y i)}

def pen (U : Simulation) (n s : ℕ) : Set Bits :=
  ⋃ e ∈ Finset.range (s+1), partialWord U e s (n+e+1)

variable {U : Simulation}

theorem pen_mono (h : Consistent U) (n : ℕ) : Monotone (pen U n) := by
  intro s t b x hx
  obtain ⟨e,he,hx⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨e,Finset.mem_range.mpr (by have := Finset.mem_range.mp he; omega),
    fun i hi => h _ _ _ _ _ b (hx i hi)⟩

theorem pen_covers (h : Consistent U) {e : ℕ} {x : Bits} (hx : Codes U e x) (n : ℕ) :
    ∃ s, x ∈ pen U n s := by
  choose f hf using hx
  let s := e + (Finset.range (n+e+1)).sup f
  refine ⟨s,mem_iUnion₂.mpr ⟨e,Finset.mem_range.mpr (by unfold s; omega),?_⟩⟩
  intro i hi
  exact h e i (f i) s _ ((Finset.le_sup (f:=f) (Finset.mem_range.mpr hi)).trans
    (Nat.le_add_left _ _)) (hf i)

theorem partial_form (U : Simulation) (e s m : ℕ) :
    partialWord U e s m = ∅ ∨ ∃ x, partialWord U e s m = cyl x m := by
  rcases eq_empty_or_nonempty (partialWord U e s m) with h|⟨x,hx⟩
  · exact Or.inl h
  · right
    refine ⟨x,Set.ext fun y => ⟨fun hy i hi => Option.some.inj ((hy i hi).symm.trans (hx i hi)),?_⟩⟩
    intro h i hi
    rw [h i hi]
    exact hx i hi

theorem pen_clopen (C : Pieces Bits) (hc : ∀ x j, C.Has (cyl x j)) (U : Simulation)
    (n s : ℕ) : C.Has (pen U n s) := by
  suffices hs : ∀ S : Finset ℕ, C.Has (⋃ e ∈ S, partialWord U e s (n+e+1)) from hs _
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using C.empty
  | @insert a S h ih =>
    rw [Finset.set_biUnion_insert]
    apply C.union _ ih
    rcases partial_form U a s (n+a+1) with e|⟨x,e⟩
    · rw [e];exact C.empty
    · rw [e];exact hc _ _

theorem geometric (n s : ℕ) :
    ∑ e ∈ Finset.range s, eps (n+e+1) = eps n - eps (n+s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ,ih,← Nat.add_assoc]
    linarith [eps_next (n+s)]

variable [MeasurableSpace Bits] {ν : Measure Bits}

theorem pen_cap (h : Fair ν) (U : Simulation) (n s : ℕ) : ν.real (pen U n s) ≤ eps n := by
  unfold pen
  apply (measureReal_biUnion_finset_le _ _).trans
  apply le_trans _ (b:=(∑ e ∈ Finset.range (s+1), eps (n+e+1))) _
  · apply Finset.sum_le_sum
    intro e _
    rcases partial_form U e s (n+e+1) with t|⟨x,t⟩
    · rw [t,measureReal_empty]; exact (eps_pos _).le
    · rw [t,h x]
  · rw [geometric]
    exact sub_le_self _ (eps_pos _).le

end ClockTests

#print axioms ClockTests.pen_mono
#print axioms ClockTests.pen_covers
#print axioms ClockTests.partial_form
#print axioms ClockTests.pen_clopen
#print axioms ClockTests.geometric
#print axioms ClockTests.pen_cap
