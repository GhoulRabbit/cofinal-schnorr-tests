import ClockMeasure
open Set MeasureTheory Filter Topology
namespace ClockTests
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]


/-- An effective approximation may enlarge the list of small intersections.
Only the upper estimate for listed candidates matters in this count. -/
theorem thin_card (A : ℕ → Set Ω) (D : Set Ω) (k : ℕ) (d η : ℝ)
    (large : d ≤ μ.real D)
    (miss : ∀ S : Finset ℕ, S.card = k → μ.real (⋂ j ∈ S, (A j)ᶜ) < d/2)
    (cost : (k:ℝ)*η ≤ d/2) (S : Finset ℕ)
    (small : ∀ j ∈ S, μ.real (D ∩ A j) ≤ η) : S.card < k := by
  classical
  by_contra! g
  obtain ⟨T,b,t⟩ := Finset.exists_subset_card_eq g
  let U := ⋂ j ∈ T, (A j)ᶜ
  let V := ⋃ j ∈ T, (D ∩ A j)
  have sub : D ⊆ U ∪ V := by
    intro x hx
    by_cases e : ∃ j ∈ T, x ∈ A j
    · obtain ⟨j,hj,r⟩ := e
      exact Or.inr (mem_iUnion₂.mpr ⟨j,hj,hx,r⟩)
    · exact Or.inl (mem_iInter₂.mpr fun j hj h => e ⟨j,hj,h⟩)
  have vu : μ.real V ≤ (k:ℝ)*η := by
    refine (measureReal_biUnion_finset_le T (fun j => D ∩ A j)).trans ?_
    have q : (∑ j ∈ T, μ.real (D ∩ A j)) ≤ ∑ _j ∈ T, η :=
      Finset.sum_le_sum fun j hj => small j (b hj)
    simpa [t] using q
  have uh : μ.real U < d/2 := miss T t
  have v := large.trans ((measureReal_mono sub).trans (measureReal_union_le U V))
  linarith

theorem trace_size (L : ℕ → Finset ℕ) (n k : ℕ)
    (h : ∀ i ≤ n, (L i).card ≤ k) :
    ((Finset.range (n+1)).biUnion L).card ≤ (n+1)*k := by
  simpa using Finset.card_biUnion_le_card_mul (Finset.range (n+1)) L k
    (fun i hi => h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

end ClockTests

#print axioms ClockTests.thin_card
#print axioms ClockTests.trace_size
