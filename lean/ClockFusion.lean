import ClockAdvance
open Set Filter MeasureTheory Topology
open scoped BigOperators ENNReal
namespace ClockTests
variable {D : ℕ → Finset ℕ} {μ : Measure Tape} [IsProbabilityMeasure μ]
variable {F Q : Set Tape}
variable {L : ℕ → ℕ → Prop} {W : ℕ → ℕ → ℕ}

def box (D : ℕ → Finset ℕ) : Set Tape := {x | ∀ j, x j ∈ D j}

theorem thick_subproduct (law : Uniform D μ) (h : supply D L W) (hf : Thick μ F) :
    ∃ E : ℕ → Finset ℕ, (∀ j, E j ⊆ D j) ∧ (∀ j, (E j).Nonempty) ∧ box E ⊆ F ∧
      ∀ k, ∃ r ≥ k, L k r ∧ W k r < (E r).card := by
  classical
  choose f grow gap ok using
    (fun k (a : Stage D μ F) => advance law h k a)
  let s : ℕ → Stage D μ F := fun n => Nat.rec (initial D hf) (fun k a => f k a) n
  have g (k : ℕ) : later (s k) (s (k+1)) := grow k (s k)
  have inc : StrictMono (fun k => (s k).bound) := strictMono_nat_of_lt_succ fun k => gap k (s k)
  have lt (k : ℕ) : k < (s (k+1)).bound := inc.id_le (k+1)
  have m {i j : ℕ} (hij : i ≤ j) : later (s i) (s j) := by
    induction j,hij using Nat.le_induction with
    | base => exact ⟨le_rfl,fun _ _ => rfl⟩
    | succ k _ ih => exact later_trans ih (g k)
  let E (j : ℕ) := (s (j+1)).opt j
  have agree_s (k j : ℕ) (hj : j < (s k).bound) : E j = (s k).opt j := by
    rcases le_total k (j+1) with u|u
    · exact (m u).2 j hj
    exact ((m u).2 j (lt j)).symm
  refine ⟨E,fun j => (s (j+1)).inside j (lt j),fun j => (s (j+1)).someChoice j (lt j),?_,?_⟩
  · intro x hx
    have ne (k : ℕ) : (s k).good.Nonempty := by
      by_contra! e
      have t := (s k).thick.2
      rw [e,measureReal_empty] at t
      exact lt_irrefl _ t
    choose z hz using ne
    let y (k : ℕ) := fun j => if j < (s k).bound then x j else z k j
    have yf (k : ℕ) : y k ∈ F := by
      apply (s k).past (y k) _ (z k) (hz k)
      · exact fun j b => if_neg (not_lt_of_ge b)
      intro j hj
      rw [← agree_s k j hj]
      simp only [y,if_pos hj]
      exact hx j
    apply hf.1.mem_of_tendsto (f:=y) (b:=atTop) _ (Eventually.of_forall yf)
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ge_atTop (j+1)] with k hk
    exact if_pos (show j < (s k).bound from hk.trans (inc.id_le k))
  · intro k
    obtain ⟨r,a,b,c,d⟩ := ok k (s k)
    refine ⟨r,(inc.id_le k).trans a,c,?_⟩
    rw [agree_s (k+1) r b]
    exact d

end ClockTests

#print axioms ClockTests.thick_subproduct
