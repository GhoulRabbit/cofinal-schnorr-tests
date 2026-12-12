import ClockPick
open Set
namespace ClockTests

variable {p : Rule} (hp : step p) (q : Plan p)

theorem action_fits (n : ℕ) : fits p (level q n) (action q n) :=
  (q n).valid (selected q n)

include hp

theorem action_late (n : ℕ) : n ≤ (action q n).start :=
  Nat.le_trans ((q n).large _) ((times_bound hp _).trans (action_fits q n).1)

theorem before {i j : ℕ} (h : level q i + 2 ≤ level q j) :
    finish (action q i) ≤ (action q j).start :=
  (action_fits q i).2.trans (((times_strict hp).monotone h).trans (action_fits q j).1)

theorem action_disjoint {i j : ℕ} (h : i < j) :
    finish (action q i) ≤ (action q j).start ∨ finish (action q j) ≤ (action q i).start := by
  rcases level_gap q h with e|e
  · exact Or.inr (before hp q e)
  · exact Or.inl (before hp q e)

def live (t : ℕ) := (Finset.range (t+1)).filter
  (fun n => (action q n).start ≤ t ∧ t < finish (action q n))

def write (t : ℕ) : Bool :=
  if h : (live q t).Nonempty then (action q ((live q t).min' h)).value t else false

theorem write_shows (n : ℕ) : Shows (write q) (action q n) := by
  intro t a b
  have e : n ∈ live q t :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := action_late hp q n; omega),a,b⟩
  have hn : (live q t).Nonempty := ⟨n,e⟩
  have eq : (live q t).min' hn = n := by
    have h := (Finset.mem_filter.mp (Finset.min'_mem (live q t) hn)).2
    have l := Finset.min'_le (live q t) n e
    by_contra g
    have d := action_disjoint hp q (lt_of_le_of_ne l g)
    omega
  rw [write,dif_pos hn,eq]

def Beats (T : Set RealBits) (w : Word) : Prop :=
  ∀ x, Shows x w → x ∉ T

theorem avoid (T : Set RealBits) {n : ℕ} (h : ∀ i, Beats T ((q n).word i)) :
    write q ∉ T := h (selected q n) _ (write_shows hp q n)

end ClockTests

#print axioms ClockTests.action_fits
#print axioms ClockTests.action_late
#print axioms ClockTests.before
#print axioms ClockTests.action_disjoint
#print axioms ClockTests.write_shows
#print axioms ClockTests.avoid
