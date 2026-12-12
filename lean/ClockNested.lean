import ClockMeasure
open Set MeasureTheory Filter Topology
namespace ClockTests

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
variable {μ : Measure Ω} {A : ℕ → ℕ → Set Ω} {D : Set Ω} {E : ℕ → Set Ω}

/-- The list E enumerates the clopen pieces of D.  Closure under
intersection with one event is enough. -/
structure PiecesOf (D : Set Ω) (A : ℕ → ℕ → Set Ω) (E : ℕ → Set Ω) : Prop where
  start : E 0 = D
  closed : ∀ i, IsClosed (E i)
  meet : ∀ i n j, ∃ l, E l = E i ∩ A n j

theorem meeting_chain (p : PiecesOf D A E) (h : 0 < μ.real D) (f : ℕ → ℕ)
    (rich : ∀ i, 0 < μ.real (E i) → ∀ m, ∃ n ≥ m, 0 < μ.real (E i ∩ A n (f n))) :
    ∃ x ∈ D, ∀ m, ∃ n ≥ m, x ∈ A n (f n) := by
  classical
  let I := {i // 0 < μ.real (E i)}
  let a : I := ⟨0,p.start.symm ▸ h⟩
  have step (m : ℕ) (i : I) : ∃ l : I, ∃ n ≥ m, E l = E i ∩ A n (f n) := by
    obtain ⟨n,b,t⟩ := rich i i.property m
    obtain ⟨l,e⟩ := p.meet i n (f n)
    exact ⟨⟨l,by rw [e];exact t⟩,n,b,e⟩
  choose g hg using step
  let z : ℕ → I := fun n => Nat.rec a g n
  let V := fun n => E (z n).val
  have dec (m : ℕ) : V (m+1) ⊆ V m := by
    obtain ⟨n,_,e⟩ := hg m (z m)
    change E (g m (z m)).val ⊆ _
    rw [e]
    exact inter_subset_left
  have ne (n : ℕ) : (V n).Nonempty := by
    by_contra! e
    have b : 0 < μ.real (V n) := (z n).property
    simp [e] at b
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    V dec ne (p.closed _).isCompact (fun i => p.closed _)
  have x0 : x ∈ E 0 := mem_iInter.mp hx 0
  refine ⟨x,p.start ▸ x0,?_⟩
  intro m
  obtain ⟨n,b,e⟩ := hg m (z m)
  have t : x ∈ E (g m (z m)).val := mem_iInter.mp hx (m+1)
  rw [e] at t
  exact ⟨n,b,t.2⟩

theorem caught (p : PiecesOf D A E) (h : 0 < μ.real D) (f : ℕ → ℕ)
    (disjoint : ∀ x ∈ D, ¬∀ m, ∃ n ≥ m, x ∈ A n (f n)) :
    ∃ i, 0 < μ.real (E i) ∧ ∃ m, ∀ n ≥ m, μ.real (E i ∩ A n (f n)) = 0 := by
  by_contra! u
  have rich (i : ℕ) (e : 0 < μ.real (E i)) (m : ℕ) :
      ∃ n ≥ m, 0 < μ.real (E i ∩ A n (f n)) := by
    obtain ⟨n,b,t⟩ := u i e m
    exact ⟨n,b,lt_of_le_of_ne measureReal_nonneg (Ne.symm t)⟩
  obtain ⟨x,hx,v⟩ := meeting_chain p h f rich
  exact disjoint x hx v

end ClockTests

#print axioms ClockTests.meeting_chain
#print axioms ClockTests.caught
