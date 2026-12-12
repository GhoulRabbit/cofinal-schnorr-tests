import ClockCategory
import ClockGate
import ClockEntrance
import ClockRefine
import ClockMarker
import ClockTrace
import ClockNested
open Set MeasureTheory Filter Topology
namespace ClockTests

/-!
The entry points of the separate arguments are escape_iff_dom,
category_cover, category_add, partial_row, total_row, avoidance_box and
trace_captures.  "Computable" in the paper is not an extra symbol
postulated by this development. Simulations are parameters, and the
names of clopen pieces and the effectivity arguments are given in the
paper.
-/
variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
variable {μ : Measure Ω} {A : ℕ → ℕ → Set Ω} {D : Set Ω} {E : ℕ → Set Ω}

/-- The same slalom works for every f whose limsup misses D. -/
theorem trace_captures (p : PiecesOf D A E) (h : 0 < μ.real D)
    (k : ℕ → ℕ) (L : ℕ → ℕ → Finset ℕ)
    (small : ∀ n i, i ≤ n → (L n i).card ≤ k n)
    (retain : ∀ i, 0 < μ.real (E i) → ∃ s, ∀ n ≥ s, ∀ j,
      μ.real (E i ∩ A n j) = 0 → j ∈ L n i) :
    ∃ S : ℕ → Finset ℕ, (∀ n, (S n).card ≤ (n+1)*k n) ∧
    ∀ f : ℕ → ℕ, (∀ x ∈ D, ¬∀ m, ∃ n ≥ m, x ∈ A n (f n)) →
      ∃ t, ∀ n ≥ t, f n ∈ S n := by
  refine ⟨fun n => (Finset.range (n+1)).biUnion (L n),fun n => trace_size _ n _ (small n),?_⟩
  intro f hf
  obtain ⟨i,a,s,g⟩ := caught p h f hf
  obtain ⟨q,e⟩ := retain i a
  exact ⟨i+s+q,fun n hn => Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_range.mpr (by omega),e _ (by omega) _ (g _ (by omega))⟩⟩

end ClockTests

#print axioms ClockTests.trace_captures
