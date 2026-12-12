import ClockSlice
open Set Filter MeasureTheory Topology
open scoped BigOperators ENNReal
namespace ClockTests
variable {D : ℕ → Finset ℕ} {μ : Measure Tape} [IsProbabilityMeasure μ]
variable {F Q : Set Tape}

theorem freeze_gap (law : Uniform D μ) (h : Thick μ Q) (l r : ℕ) (e : l ≤ r) :
    ∃ d : Tape, (∀ j, l ≤ j → j < r → d j ∈ D j) ∧
      ∃ R, Thick μ R ∧ ∀ z ∈ R, ∃ y ∈ Q,
        (∀ j, l ≤ j → j < r → y j = d j) ∧ (∀ j, r ≤ j → y j = z j) := by
  induction r, e using Nat.le_induction with
  | base =>
    exact ⟨fun _ => 0,fun j a b => by omega,Q,h,fun z hz =>
      ⟨z,hz,fun j a b => by omega,fun _ _ => rfl⟩⟩
  | succ r _ ih =>
    obtain ⟨d,b,R,hr,g⟩ := ih
    obtain ⟨a,ha,hs⟩ := freeze_axis law hr r
    refine ⟨Function.update d r a,?_,back R r a,hs,?_⟩
    · intro j u v
      by_cases f : j = r
      · subst j; simpa using ha
      rw [Function.update_of_ne f]
      exact b j u (by omega)
    · intro z hz
      obtain ⟨y,hy,k,t⟩ := g (Function.update z r a) hz
      refine ⟨y,hy,?_,?_⟩
      · intro j u v
        by_cases f : j = r
        · subst j;rw [t r le_rfl,Function.update_self,Function.update_self]
        rw [Function.update_of_ne f]
        exact k j u (by omega)
      · intro j v
        rw [t j (by omega),Function.update_of_ne (by omega : j ≠ r)]

structure Stage (D : ℕ → Finset ℕ) (μ : Measure Tape) (F : Set Tape) where
  bound : ℕ
  opt : ℕ → Finset ℕ
  inside : ∀ j < bound, opt j ⊆ D j
  someChoice : ∀ j < bound, (opt j).Nonempty
  good : Set Tape
  thick : Thick μ good
  past : ∀ x : Tape, (∀ j < bound, x j ∈ opt j) → ∀ z ∈ good,
    (∀ j, bound ≤ j → x j = z j) → x ∈ F

def later (a b : Stage D μ F) :=
  a.bound ≤ b.bound ∧ ∀ j < a.bound, b.opt j = a.opt j

def supply (D : ℕ → Finset ℕ) (label : ℕ → ℕ → Prop) (need : ℕ → ℕ → ℕ) : Prop :=
  ∀ k l (δ : ℝ), 0 < δ → ∃ r ≥ l, label k r ∧ (need k r : ℝ) < (D r).card * δ

def initial (D : ℕ → Finset ℕ) (h : Thick μ F) : Stage D μ F where
  bound := 0
  opt := D
  inside := fun _ _ => Finset.Subset.refl _
  someChoice := fun _ h => (Nat.not_lt_zero _ h).elim
  good := F
  thick := h
  past := fun x _ z hz g => (show x = z from funext fun i => g i (Nat.zero_le _)).symm ▸ hz

end ClockTests

#print axioms ClockTests.freeze_gap
