import ClockWrite
open Set
namespace ClockTests

/-!
Index e runs at its own place pair(k,e). Only a successful *finite* test
is needed. The witness index of a total row is not part of the output.
-/
abbrev Table (p : Rule) := ℕ → ℕ → Plan p

variable {p : Rule} (tab : Table p)
variable (R : ℕ → ∀ n, Packet p n → Prop)

def hit (i k s : ℕ) : Prop :=
  ∃ e ≤ s, R i (Nat.pair k e) (tab e s (Nat.pair k e))

def stable : Prop :=
  ∀ e s t n, s ≤ t → ∀ i, R i n (tab e s n) → R i n (tab e t n)

def witnessed : Prop :=
  ∀ i, ∃ e, ∀ n, ∃ s, R i n (tab e s n)

theorem hit_mono (h : stable tab R) {i k s t : ℕ} (g : s ≤ t)
    (u : hit tab R i k s) : hit tab R i k t := by
  obtain ⟨e,b,f⟩ := u
  exact ⟨e,b.trans g,h e s t _ g i f⟩

theorem hit_any (h : stable tab R) (w : witnessed tab R) (i k : ℕ) :
    ∃ s, hit tab R i k s := by
  obtain ⟨e,he⟩ := w i
  obtain ⟨s,hs⟩ := he (Nat.pair k e)
  exact ⟨s+e,e,by omega,h _ s _ _ (by omega) i hs⟩

variable (ht : ∀ i k, ∃ s, hit tab R i k s)

noncomputable def deadline (i k : ℕ) : ℕ := by
  classical
  exact Nat.find (ht i k)

def predict (g : Rule) : Plan p :=
  fun n => tab n.unpair.2 (g n.unpair.1) n

theorem predict_at (g : Rule) (k e : ℕ) :
    predict tab g (Nat.pair k e) = tab e (g k) (Nat.pair k e) := by
  simp [predict]

theorem predict_hit (h : stable tab R) (g : Rule) (i k : ℕ)
    (b : deadline tab R ht i k ≤ g k) :
    ∃ e ≤ g k, R i (Nat.pair k e) (predict tab g (Nat.pair k e)) := by
  classical
  simp only [predict_at]
  exact hit_mono tab R h b (Nat.find_spec (ht i k))

theorem predict_io (h : stable tab R) (g : Rule)
    (b : ∀ i, io fun k => deadline tab R ht i k ≤ g k) :
    ∀ i, io fun n => R i n (predict tab g n) := by
  intro i n
  obtain ⟨k,hk,e⟩ := b i n
  obtain ⟨j,_,u⟩ := predict_hit tab R ht h g i k e
  exact ⟨_,hk.trans (Nat.left_le_pair _ _),u⟩

theorem predict_ae (h : stable tab R) (g : Rule)
    (b : ∀ i, ae fun k => deadline tab R ht i k ≤ g k) :
    ∀ i, ae fun k => ∃ e ≤ g k, R i (Nat.pair k e) (predict tab g (Nat.pair k e)) := by
  intro i
  obtain ⟨m,hm⟩ := b i
  exact ⟨m,fun k hk => predict_hit tab R ht h g i k (hm k hk)⟩

end ClockTests

#print axioms ClockTests.hit_mono
#print axioms ClockTests.hit_any
#print axioms ClockTests.predict_at
#print axioms ClockTests.predict_hit
#print axioms ClockTests.predict_io
#print axioms ClockTests.predict_ae
