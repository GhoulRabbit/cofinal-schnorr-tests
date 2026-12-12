import ClockMass
open Set Filter MeasureTheory Topology
open scoped BigOperators ENNReal
namespace ClockTests

abbrev Tape := ℕ → ℕ

def back (Q : Set Tape) (n a : ℕ) : Set Tape :=
  {x | Function.update x n a ∈ Q}

theorem back_closed {Q : Set Tape} (hc : IsClosed Q) (n a : ℕ) :
    IsClosed (back Q n a) := by
  have h : Continuous (fun x : Tape => Function.update x n a) :=
    (continuous_update n).comp (continuous_id.prodMk continuous_const)
  exact hc.preimage h

/-- Only the one-coordinate averaging identity of uniform product measure
is used by the positive-closed-set refinement. -/
structure Uniform (D : ℕ → Finset ℕ) (μ : Measure Tape) : Prop where
  nonempty : ∀ n, (D n).Nonempty
  average : ∀ n Q, IsClosed Q →
    ∑ a ∈ D n, μ.real (back Q n a) = (D n).card * μ.real Q

def Thick (μ : Measure Tape) (Q : Set Tape) := IsClosed Q ∧ 0 < μ.real Q

def requireAt (Q : Set Tape) (n : ℕ) (S : Finset ℕ) : Set Tape :=
  together (back Q n) S

variable {D : ℕ → Finset ℕ} {μ : Measure Tape} [IsProbabilityMeasure μ]

theorem split_axis (law : Uniform D μ) {Q : Set Tape} (h : Thick μ Q) (n k : ℕ)
    (hk : (k:ℝ) < (D n).card * μ.real Q) :
    ∃ S ⊆ D n, k < S.card ∧ Thick μ (requireAt Q n S) := by
  rw [← law.average n Q h.1] at hk
  obtain ⟨S,b,c,hp⟩ := large_common μ (D n) (back Q n)
    (fun i => (back_closed h.1 n i).measurableSet) k hk
  refine ⟨S,b,c,⟨?_,hp⟩⟩
  have e : requireAt Q n S = ⋂ a ∈ S, back Q n a := by
    ext x
    exact mem_iInter₂.symm
  rw [e]
  exact isClosed_iInter fun a => isClosed_iInter fun _ => back_closed h.1 n a

theorem freeze_axis (law : Uniform D μ) {Q : Set Tape} (h : Thick μ Q) (n : ℕ) :
    ∃ a ∈ D n, Thick μ (back Q n a) := by
  have hn : 0 < (D n).card := Finset.card_pos.mpr (law.nonempty n)
  have hk : ((0:ℕ):ℝ) < (D n).card * μ.real Q := by
    rw [Nat.cast_zero]
    exact mul_pos (by exact_mod_cast hn) h.2
  obtain ⟨S,b,c,g⟩ := split_axis law h n 0 hk
  obtain ⟨a,ha⟩ := Finset.card_pos.mp c
  exact ⟨a,b ha,back_closed h.1 n a,g.2.trans_le
    (measureReal_mono (show requireAt Q n S ⊆ back Q n a from fun _ hx => hx a ha))⟩

end ClockTests

#print axioms ClockTests.back_closed
#print axioms ClockTests.split_axis
#print axioms ClockTests.freeze_axis
