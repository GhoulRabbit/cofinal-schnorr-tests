import ClockUniversal
open Set MeasureTheory Filter Topology
namespace ClockTests

abbrev Seq := ℕ → ℕ

def recurrent (p : ℕ → Prop) : Prop := ∀ n, ∃ j, n < j ∧ p j
def final (p : ℕ → Prop) : Prop := ∃ n, ∀ j, n ≤ j → p j

theorem not_rec {p : ℕ → Prop} : ¬ recurrent p ↔ final (fun j => ¬ p j) := by
  constructor
  · unfold recurrent
    push_neg
    rintro ⟨n,h⟩
    exact ⟨n+1,fun j hj => h j hj⟩
  · rintro ⟨n,h⟩ g
    obtain ⟨j,hj,e⟩ := g n
    exact h j hj.le e

variable {U : Simulation}
variable (h : Consistent U)

def Comp (U : Simulation) (x : Bits) : Prop := ∃ e, Codes U e x

include h in
theorem eventually_enters (x : {x // Comp U x}) (n : ℕ) :
    ∃ s, x.val ∈ pen U n s := by
  obtain ⟨e,he⟩ := x.property
  exact pen_covers h he n

noncomputable def entrance (x : {x // Comp U x}) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (eventually_enters h x n)

theorem entered (x : {x // Comp U x}) (n s : ℕ) :
    x.val ∈ pen U n s ↔ entrance h x n ≤ s := by
  classical
  unfold entrance
  exact ⟨Nat.find_min' (eventually_enters h x n),fun g => pen_mono h n g (Nat.find_spec (eventually_enters h x n))⟩

variable [MeasurableSpace Bits] {ν : Measure Bits} [IsFiniteMeasure ν]
variable {C : Pieces Bits}
variable (fair : Fair ν) (hc : ∀ x n, C.Has (cyl x n))

def trap (U : Simulation) (g : Seq) : Test ν C :=
  limName ν (fun n => pen U n (g n)) (fun n => pen_clopen C hc U n (g n))
    (fun n => pen_cap fair U n (g n))

theorem trap_iff (x : {x // Comp U x}) (g : Seq) :
    Failed (trap fair hc U g) x.val ↔ recurrent (fun n => entrance h x n ≤ g n) := by
  rw [trap,lim_exact]
  simp only [recurrent,entered h x]

def Dominates (D : Set Seq) (d : ℕ → Seq) : Prop :=
  ∀ g ∈ D, ∃ i, final fun n => g n < d i n

theorem escape_iff_dom (X : ℕ → {x // Comp U x}) (D : Set Seq) :
    (∀ g ∈ D, ∃ i, ¬ Failed (trap fair hc U g) (X i).val) ↔
    Dominates D (fun i => entrance h (X i)) := by
  simp only [Dominates,trap_iff h fair hc,not_rec,not_le]

end ClockTests

#print axioms ClockTests.not_rec
#print axioms ClockTests.eventually_enters
#print axioms ClockTests.entered
#print axioms ClockTests.trap_iff
#print axioms ClockTests.escape_iff_dom
