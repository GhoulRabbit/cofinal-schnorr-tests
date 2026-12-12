import ClockFusion
import ClockRisk
open Set Filter MeasureTheory Topology
open scoped BigOperators ENNReal
namespace ClockTests
variable {D : ℕ → Finset ℕ} {μ : Measure Tape} [IsProbabilityMeasure μ]
variable {F Q : Set Tape}
variable {L : ℕ → ℕ → Prop} {W : ℕ → ℕ → ℕ}

/-- Joint use of a weighted cylinder budget and the subproduct theorem.
The uncovered point has a derivative bound on each tail of bad oracles. -/
theorem avoidance_box (law : Uniform D μ) (rich : supply D L W)
    (Q : Coin → ℕ → Set Tape) (ho : ∀ x j, IsOpen (Q x j))
    (V : ℕ → Coin → ℝ) (hc : Capital V (1/2)) (vis : Visible μ Q V) :
    ∃ (x : Coin) (E : ℕ → Finset ℕ),
      (∀ j, E j ⊆ D j) ∧ (∀ j, (E j).Nonempty) ∧
      (∀ k, ∃ r ≥ k, L k r ∧ W k r < (E r).card) ∧
      (∀ z ∈ box E, ∀ n, z ∉ Q x n) ∧
      (∀ m : ℕ, (m+1:ℝ) * μ.real (⋃ i, Q x (m+i)) ≤ 1/2) := by
  obtain ⟨x,hx⟩ := section_cost μ hc vis
  have u := hx 0
  simp only [Nat.cast_zero,zero_add,one_mul] at u
  let B := ⋃ i, Q x i
  have h : IsOpen B := isOpen_iUnion (ho x)
  have pos : Thick μ Bᶜ := by
    refine ⟨h.isClosed_compl,?_⟩
    rw [measureReal_compl h.measurableSet,measureReal_univ_eq_one]
    unfold B
    linarith
  obtain ⟨E,he,a,b,c⟩ := thick_subproduct law rich pos
  exact ⟨x,E,he,a,c,fun _ hz n hn => b hz (mem_iUnion.mpr ⟨n,hn⟩),hx⟩

end ClockTests

#print axioms ClockTests.avoidance_box
