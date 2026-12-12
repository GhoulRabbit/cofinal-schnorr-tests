import ClockStage
open Set Filter MeasureTheory Topology
open scoped BigOperators ENNReal
namespace ClockTests
variable {D : ℕ → Finset ℕ} {μ : Measure Tape} [IsProbabilityMeasure μ]
variable {F Q : Set Tape}
variable {L : ℕ → ℕ → Prop} {W : ℕ → ℕ → ℕ}

theorem advance (law : Uniform D μ) (h : supply D L W) (k : ℕ) (a : Stage D μ F) :
    ∃ b : Stage D μ F, later a b ∧ a.bound < b.bound ∧
      ∃ r, a.bound ≤ r ∧ r < b.bound ∧ L k r ∧ W k r < (b.opt r).card := by
  obtain ⟨r,hr,hl,hk⟩ := h k a.bound _ a.thick.2
  obtain ⟨S,bS,nS,g⟩ := split_axis law a.thick r (W k r) hk
  obtain ⟨d,hd,R,hR,U⟩ := freeze_gap law g a.bound r hr
  let E (j : ℕ) := if j < a.bound then a.opt j else if j < r then {d j} else S
  have he : ∀ j < a.bound, E j = a.opt j := fun j jh => if_pos jh
  have hs : E r = S := by simp [E,not_lt_of_ge hr]
  have hsub : ∀ j < r+1, E j ⊆ D j := by
    intro j v
    by_cases b : j < a.bound
    · rw [he j b];exact a.inside j b
    by_cases c : j < r
    · simpa only [E,if_neg b,if_pos c,Finset.singleton_subset_iff] using hd j (by omega) c
    have : j = r := by omega
    rw [this,hs]
    exact bS
  have has : ∀ j < r+1, (E j).Nonempty := by
    intro j v
    unfold E
    split
    · exact a.someChoice j (by assumption)
    split
    · exact Finset.singleton_nonempty _
    exact Finset.card_pos.mp (by omega)
  have past (x : Tape) (hx : ∀ j < r+1, x j ∈ E j) (z : Tape) (hz : z ∈ R)
      (ez : ∀ j, r+1 ≤ j → x j = z j) : x ∈ F := by
    obtain ⟨y,hy,ylo,yhi⟩ := U z hz
    have u : x r ∈ S := hs ▸ hx r (Nat.lt_succ_self _)
    apply a.past x _ (Function.update y r (x r)) (hy _ u)
    · intro j jh
      by_cases c : j = r
      · subst j;rw [Function.update_self]
      rw [Function.update_of_ne c]
      by_cases t : j < r
      · rw [ylo j jh t]
        have v := hx j (by omega)
        simpa [E,not_lt_of_ge jh,t] using v
      · exact (ez j (by omega)).trans (yhi j (by omega)).symm
    · intro j hj
      rw [← he j hj];exact hx j (by omega)
  refine ⟨⟨r+1,E,hsub,has,R,hR,past⟩,⟨Nat.le_succ_of_le hr,he⟩,
    Nat.lt_succ_of_le hr,r,hr,Nat.lt_succ_self _,hl,?_⟩
  change W k r < (E r).card
  rw [hs]; exact nS

omit [IsProbabilityMeasure μ] in
theorem later_trans {a b c : Stage D μ F} (u : later a b) (v : later b c) : later a c :=
  ⟨u.1.trans v.1,fun j h => (v.2 j (h.trans_le u.1)).trans (u.2 j h)⟩

end ClockTests

#print axioms ClockTests.advance
#print axioms ClockTests.later_trans
