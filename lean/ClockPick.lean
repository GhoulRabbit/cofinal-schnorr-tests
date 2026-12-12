import ClockSchedule
open Set
namespace ClockTests

variable {p : Rule}

def zone (j : ℕ) : Finset ℕ := {j-1,j,j+1}

theorem zone_size (j : ℕ) : (zone j).card ≤ 3 := by
  have h := Finset.card_insert_le (j-1) ({j,j+1} : Finset ℕ)
  have e := Finset.card_insert_le j ({j+1} : Finset ℕ)
  rw [Finset.card_singleton] at e
  unfold zone
  omega

theorem zone_far {i j : ℕ} (h : i ∉ zone j) : i+2 ≤ j ∨ j+2 ≤ i := by
  simp only [zone,Finset.mem_insert,Finset.mem_singleton] at h
  omega

def allowed {n : ℕ} (q : Packet p n) (b : Finset ℕ) :=
  Finset.univ.filter fun i => q.slot i ∉ b

theorem available {n : ℕ} (q : Packet p n) (b : Finset ℕ) (hb : b.card ≤ 3*n) :
    (allowed q b).Nonempty := by
  by_contra h
  have hs : (Finset.univ.image q.slot) ⊆ b := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    by_contra hn
    exact h ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
  have e := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ q.distinct,Finset.card_univ,Fintype.card_fin] at e
  omega

def pick {n : ℕ} (q : Packet p n) (b : Finset ℕ) : Fin (3*n+1) :=
  if h : (allowed q b).Nonempty then (allowed q b).min' h else Fin.last _

theorem picked {n : ℕ} (q : Packet p n) (b : Finset ℕ) (hb : b.card ≤ 3*n) :
    q.slot (pick q b) ∉ b := by
  rw [pick,dif_pos (available q b hb)]
  exact (Finset.mem_filter.mp (Finset.min'_mem (allowed q b) (available q b hb))).2

abbrev Plan (p : Rule) := ∀ n, Packet p n

def blocked (q : Plan p) : ℕ → Finset ℕ
  | 0 => ∅
  | n+1 => blocked q n ∪ zone ((q n).slot (pick (q n) (blocked q n)))

def selected (q : Plan p) (n : ℕ) := pick (q n) (blocked q n)
def level (q : Plan p) (n : ℕ) := (q n).slot (selected q n)
def action (q : Plan p) (n : ℕ) := (q n).word (selected q n)

theorem blocked_step (q : Plan p) (n : ℕ) :
    blocked q (n+1) = blocked q n ∪ zone (level q n) := by rw [blocked];rfl

theorem blocked_size (q : Plan p) (n : ℕ) : (blocked q n).card ≤ 3*n := by
  induction n with
  | zero => simp [blocked]
  | succ n ih =>
    rw [blocked_step]
    have s := zone_size (level q n)
    have t := Finset.card_union_le (blocked q n) (zone (level q n))
    omega

theorem blocked_mono (q : Plan p) : Monotone (blocked q) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [blocked_step]
  exact Finset.subset_union_left

theorem level_gap (q : Plan p) {i j : ℕ} (h : i < j) :
    level q j + 2 ≤ level q i ∨ level q i + 2 ≤ level q j := by
  apply zone_far
  intro z
  apply picked (q j) (blocked q j) (blocked_size q j)
  apply blocked_mono q (show i+1 ≤ j from h)
  rw [blocked_step]
  exact Finset.mem_union_right _ z

end ClockTests

#print axioms ClockTests.zone_size
#print axioms ClockTests.zone_far
#print axioms ClockTests.available
#print axioms ClockTests.picked
#print axioms ClockTests.blocked_step
#print axioms ClockTests.blocked_size
#print axioms ClockTests.blocked_mono
#print axioms ClockTests.level_gap
