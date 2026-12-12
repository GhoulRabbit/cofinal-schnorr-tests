import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
open Set Filter MeasureTheory Topology
open scoped BigOperators ENNReal
namespace ClockTests

variable {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def together (A : ι → Set Ω) (S : Finset ι) : Set Ω := {x | ∀ i ∈ S, x ∈ A i}

omit [MeasurableSpace Ω] in
open Classical in
theorem hits_card (F : Finset ι) (A : ι → Set Ω) (x : Ω) :
    ∑ i ∈ F, (A i).indicator (fun _ => (1:ℝ)) x =
      ((F.filter fun i => x ∈ A i).card : ℝ) := by
  simp [Set.indicator,← Finset.sum_filter]

/-- A finite first-moment estimate. The same remaining coordinates work
for every letter retained in the split. -/
theorem large_common [Countable ι] (F : Finset ι) (A : ι → Set Ω)
    (hm : ∀ i, MeasurableSet (A i)) (k : ℕ)
    (h : (k:ℝ) < ∑ i ∈ F, μ.real (A i)) :
    ∃ S ⊆ F, k < S.card ∧ 0 < μ.real (together A S) := by
  classical
  by_contra! bad
  have e : ∀ᵐ x ∂μ, ∀ S : Finset ι, S ⊆ F → k < S.card → x ∉ together A S := by
    apply ae_all_iff.mpr
    intro S
    by_cases g : S ⊆ F ∧ k < S.card
    · have z : μ (together A S) = 0 :=
        (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
          (le_antisymm (bad S g.1 g.2) measureReal_nonneg)
      have u : ∀ᵐ x ∂μ, x ∉ together A S := by simpa [ae_iff] using z
      exact u.mono fun _ hh _ _ => hh
    · exact Eventually.of_forall fun _ s t => (g ⟨s,t⟩).elim
  let f (i : ι) := (A i).indicator (fun _ => (1:ℝ))
  have ic : ∀ i ∈ F, Integrable (f i) μ :=
    fun i _ => (integrable_const _).indicator (hm i)
  have ub : ∀ᵐ x ∂μ, ∑ i ∈ F, f i x ≤ (k:ℝ) := by
    filter_upwards [e] with x hx
    let S := F.filter fun i => x ∈ A i
    have b : S.card ≤ k := by
      by_contra! hn
      exact hx S (Finset.filter_subset _ _) hn (fun i hi => (Finset.mem_filter.mp hi).2)
    dsimp [f]
    rw [hits_card]
    exact_mod_cast b
  have bnd := integral_mono_ae (integrable_finset_sum F ic) (integrable_const _) ub
  rw [integral_finset_sum F ic,integral_const,measureReal_univ_eq_one,one_smul] at bnd
  have eq (i : ι) : ∫ x, f i x ∂μ = μ.real (A i) := integral_indicator_one (hm i)
  simp only [eq] at bnd
  exact (not_le_of_gt h) bnd

end ClockTests

#print axioms ClockTests.hits_card
#print axioms ClockTests.large_common
