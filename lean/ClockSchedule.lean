import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Function
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
open Set
namespace ClockTests

abbrev Rule := ℕ → ℕ
abbrev RealBits := ℕ → Bool

def io (p : ℕ → Prop) : Prop := ∀ n, ∃ j ≥ n, p j
def ae (p : ℕ → Prop) : Prop := ∃ n, ∀ j ≥ n, p j

def times (p : Rule) : Rule
  | 0 => 0
  | n+1 => p (times p n)

def step (p : Rule) : Prop := StrictMono p ∧ ∀ n, n < p n

theorem times_strict {p : Rule} (hp : step p) : StrictMono (times p) :=
  strictMono_nat_of_lt_succ fun n => hp.2 (times p n)

theorem times_bound {p : Rule} (hp : step p) (n : ℕ) : n ≤ times p n :=
  (times_strict hp).id_le n

theorem slab {p : Rule} (hp : step p) (n : ℕ) :
    ∃ j, times p j ≤ n ∧ n < times p (j+1) := by
  have hex : ∃ j, n < times p (j+1) := ⟨n,Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (times_bound hp _)⟩
  refine ⟨Nat.find hex,?_,Nat.find_spec hex⟩
  cases e : Nat.find hex with
  | zero => simp [times]
  | succ j =>
    by_contra! g
    have := Nat.find_min' hex (m:=j) g
    omega

structure Word where
  start : ℕ
  len : ℕ
  value : RealBits

def finish (w : Word) := w.start + w.len
def fits (p : Rule) (j : ℕ) (w : Word) : Prop :=
  times p j ≤ w.start ∧ finish w ≤ times p (j+2)

def Shows (x : RealBits) (w : Word) : Prop :=
  ∀ t, w.start ≤ t → t < finish w → x t = w.value t

theorem many_fit {p : Rule} (hp : step p) (W : ℕ → Word)
    (hs : ∀ n, (W n).start = n) (fast : io fun n => finish (W n) ≤ p n) :
    ∀ t, ∃ n j, t ≤ j ∧ fits p j (W n) ∧ j ≤ n := by
  intro t
  obtain ⟨n,h,g⟩ := fast (times p t)
  obtain ⟨j,e,d⟩ := slab hp n
  have tj : t ≤ j := by
    by_contra! ht
    have := (times_strict hp).monotone (show j+1 ≤ t by omega)
    omega
  have gt := hp.1.monotone d.le
  refine ⟨n,j,tj,⟨by rw [hs];exact e,g.trans gt⟩,(times_bound hp _).trans e⟩

structure Packet (p : Rule) (n : ℕ) where
  slot : Fin (3*n+1) → ℕ
  word : Fin (3*n+1) → Word
  large : ∀ i, n ≤ slot i
  distinct : Function.Injective slot
  valid : ∀ i, fits p (slot i) (word i)

theorem packet_exists {p : Rule} (hp : step p) (W : ℕ → Word)
    (hs : ∀ n, (W n).start = n) (fast : io fun n => finish (W n) ≤ p n) (m : ℕ) :
    ∃ q : Packet p m, ∀ i, ∃ k, q.word i = W k := by
  choose r j ht hw _ using many_fit hp W hs fast
  let u := times (fun t => j t + 1)
  have hu : StrictMono u := strictMono_nat_of_lt_succ fun n =>
    show u n < j (u n) + 1 by have := ht (u n);omega
  let v := fun i : Fin (3*m+1) => u (m+i.val)
  have hv : ∀ i, m ≤ j (v i) := fun i =>
    (Nat.le_add_right _ _).trans ((hu.id_le _).trans (ht _))
  have hv' : StrictMono (fun i => j (v i)) := by
    intro i l il
    have e := hu.monotone (show m+i.val+1 ≤ m+l.val by omega)
    exact lt_of_lt_of_le (show j (v i) < u (m+i.val+1) from Nat.lt_succ_self _)
      (e.trans (ht _))
  exact ⟨⟨fun i => j (v i),fun i => W (r (v i)),hv,hv'.injective,fun i => hw (v i)⟩,
    fun i => ⟨_,rfl⟩⟩

end ClockTests

#print axioms ClockTests.times_strict
#print axioms ClockTests.times_bound
#print axioms ClockTests.slab
#print axioms ClockTests.many_fit
#print axioms ClockTests.packet_exists
