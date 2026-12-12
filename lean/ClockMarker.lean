import ClockSchedule
open Set
namespace ClockTests

/-- A success at time s opens another marker strictly beyond time s. -/
inductive active (done : ℕ → ℕ → Prop) : ℕ → Prop
  | start : active done 0
  | next {n s : ℕ} : active done n → done n s →
      (∀ t < s, ¬done n t) → active done (n+s+1)

variable {done : ℕ → ℕ → Prop}

theorem markers_infinite (h : ∀ n, ∃ s, done n s) : io (active done) := by
  classical
  intro l
  induction l with
  | zero => exact ⟨0,le_rfl,.start⟩
  | succ l ih =>
    obtain ⟨n,b,t⟩ := ih
    have m := active.next t (Nat.find_spec (h n)) (fun i hi => Nat.find_min (h n) hi)
    exact ⟨_,by omega,m⟩

theorem markers_bounded (l : ℕ) (h : ∀ n ≥ l, ∀ s, ¬done n s) :
    ∃ b, ∀ n ≥ b, ¬active done n := by
  classical
  let stop (n : ℕ) := if e : ∃ s, done n s then Nat.find e else 0
  let G := (Finset.range l).sup stop
  refine ⟨l+G+1,?_⟩
  rintro n hn r
  cases r with
  | start => omega
  | @next k s _ hs hm =>
    have kl : k < l := by
      by_contra! q
      exact h k q s hs
    have es : s = stop k := by
      dsimp [stop]
      let e : ∃ s, done k s := ⟨s,hs⟩
      rw [dif_pos e]
      exact le_antisymm (le_of_not_gt (fun t => hm _ t (Nat.find_spec e))) (Nat.find_min' e hs)
    have t : stop k ≤ G := Finset.le_sup (f:=stop) (Finset.mem_range.mpr kl)
    omega

def allowedRow {α : ℕ → Type*} (d : ℕ → ℕ → Prop) (empty value f : ∀ n, α n) : Prop :=
  (∀ n, ¬active d n → f n = empty n) ∧
  (∀ n, active d n → ∀ s, d n s → f n = value n)

theorem row_exists {α : ℕ → Type*} (d : ℕ → ℕ → Prop) (empty value : ∀ n, α n) :
    ∃ f, allowedRow d empty value f := by
  classical
  exact ⟨fun n => if active d n then value n else empty n,
    fun _ h => if_neg h,fun _ h _ _ => if_pos h⟩

open Classical in
theorem total_row {α : ℕ → Type*} {empty value f : ∀ n, α n} (h : ∀ n, ∃ s, done n s)
    (g : allowedRow done empty value f) :
    io (fun n => f n = value n) ∧ ∀ n, f n = if active done n then value n else empty n := by
  classical
  have e (n) (b : active done n) : f n = value n := by
    obtain ⟨s,hs⟩ := h n
    exact g.2 n b s hs
  constructor
  · intro t
    obtain ⟨n,hb,q⟩ := markers_infinite h t
    exact ⟨n,hb,e n q⟩
  · intro n
    split
    · exact e n (by assumption)
    · exact g.1 n (by assumption)

theorem partial_row {α : ℕ → Type*} {empty value f : ∀ n, α n}
    (l : ℕ) (h : ∀ n ≥ l, ∀ s, ¬done n s) (g : allowedRow done empty value f) :
    ae (fun n => f n = empty n) := by
  obtain ⟨b,hb⟩ := markers_bounded l h
  exact ⟨b,fun n hn => g.1 n (hb n hn)⟩

end ClockTests

#print axioms ClockTests.markers_infinite
#print axioms ClockTests.markers_bounded
#print axioms ClockTests.row_exists
#print axioms ClockTests.total_row
#print axioms ClockTests.partial_row
