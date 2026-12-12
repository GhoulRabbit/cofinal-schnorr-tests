import ClockPredict
open Set
namespace ClockTests

def agree (x y : RealBits) (l : ℕ) := ∀ t, t < l → x t = y t

def hole (V : Set RealBits) (l : ℕ) :=
  ∀ x, ∃ y m, agree x y l ∧ ∀ z, agree y z m → z ∉ V

def hidden (V : Set RealBits) :=
  (∀ x, x ∉ V → ∃ m, ∀ y, agree x y m → y ∉ V) ∧ ∀ l, hole V l

def missed {p : Rule} (q : Plan p) (g : Rule) (l : ℕ) : Set RealBits :=
  {x | ∀ k ≥ l, ∃ e ≤ g k, ¬ Shows x (action q (Nat.pair k e))}

def spanTo {p : Rule} (q : Plan p) (g : Rule) (k : ℕ) : ℕ :=
  (Finset.range (g k+1)).sup fun e => finish (action q (Nat.pair k e))

variable {p : Rule} (q : Plan p) (g : Rule)

theorem share {x y : RealBits} {k e : ℕ} (h : agree x y (spanTo q g k))
    (he : e ≤ g k) (v : Shows x (action q (Nat.pair k e))) :
    Shows y (action q (Nat.pair k e)) := by
  intro t a b
  have r : finish (action q (Nat.pair k e)) ≤ spanTo q g k :=
    Finset.le_sup (f:=fun j => finish (action q (Nat.pair k j)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le he))
  exact (h t (b.trans_le r)).symm.trans (v t a b)

theorem missed_hidden (hp : step p) (l : ℕ) : hidden (missed q g l) := by
  constructor
  · intro x hx
    change ¬ ∀ k ≥ l, ∃ e ≤ g k, ¬ Shows x (action q (Nat.pair k e)) at hx
    push_neg at hx
    obtain ⟨k,hk,e⟩ := hx
    refine ⟨spanTo q g k,fun y hy hm => ?_⟩
    obtain ⟨i,hi,u⟩ := hm k hk
    exact u (share q g hy hi (e i hi))
  · intro m x
    let k := m+l
    let y := fun t => if t < m then x t else write q t
    refine ⟨y,spanTo q g k,fun t ht => (if_pos ht).symm,?_⟩
    intro z hz h
    obtain ⟨i,hi,u⟩ := h k (Nat.le_add_left _ _)
    apply u
    apply share q g hz hi
    intro t a b
    have r := action_late hp q (Nat.pair k i)
    have j := Nat.left_le_pair k i
    have v : m ≤ t := (show m ≤ k from Nat.le_add_right _ _).trans (j.trans (r.trans a))
    dsimp only [y]
    rw [if_neg (not_lt_of_ge v)]
    exact write_shows hp q _ _ a b

def Strong {p : Rule} (T : ℕ → Set RealBits) (R : ℕ → ∀ n, Packet p n → Prop) :=
  ∀ i n a, R i n a → ∀ j, Beats (T i) (a.word j)

variable {T : ℕ → Set RealBits} {R : ℕ → ∀ n, Packet p n → Prop}

theorem escape_io (hp : step p) (h : Strong T R) (b : ∀ i, io fun n => R i n (q n)) :
    write q ∉ ⋃ i, T i := by
  intro hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨n,_,e⟩ := b i 0
  exact avoid hp q (T i) (h i n _ e) hi

theorem blanket_ae (h : Strong T R)
    (b : ∀ i, ae fun k => ∃ e ≤ g k, R i (Nat.pair k e) (q (Nat.pair k e))) :
    (⋃ i, T i) ⊆ ⋃ l, missed q g l := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨l,hl⟩ := b i
  refine mem_iUnion.mpr ⟨l,?_⟩
  intro k hk
  obtain ⟨e,he,r⟩ := hl k hk
  exact ⟨e,he,fun g' => h i _ _ r (selected q _) x g' hi⟩

end ClockTests

#print axioms ClockTests.share
#print axioms ClockTests.missed_hidden
#print axioms ClockTests.escape_io
#print axioms ClockTests.blanket_ae
