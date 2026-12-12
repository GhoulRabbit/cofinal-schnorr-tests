import ClockMeasure
open Set MeasureTheory Filter Topology
namespace ClockTests

abbrev Coin := ℕ → Bool

def within (n : ℕ) (x y : Coin) := ∀ i < n, x i = y i

structure Capital (V : ℕ → Coin → ℝ) (c : ℝ) : Prop where
  start : V 0 (fun _ => false) < c
  split : ∀ n x, V (n+1) (Function.update x n false) +
    V (n+1) (Function.update x n true) = V n x + V n x
  determined : ∀ n x y, within n x y → V n x = V n y

variable {V : ℕ → Coin → ℝ} {c : ℝ}

theorem safe_path (hc : Capital V c) : ∃ x, ∀ n, V n x < c := by
  classical
  have branch (n : ℕ) (x : Coin) : ∃ b, V n x < c → V (n+1) (Function.update x n b) < c := by
    by_cases h : V (n+1) (Function.update x n false) < c
    · exact ⟨false,fun _ => h⟩
    · exact ⟨true,fun g => by linarith [hc.split n x]⟩
  choose f hf using branch
  let a : ℕ → Coin := fun n => Nat.rec (fun _ => false)
    (fun i z => Function.update z i (f i z)) n
  have below (n : ℕ) : V n (a n) < c := by
    induction n with
    | zero => exact hc.start
    | succ n ih => exact hf _ _ ih
  let y : Coin := fun i => f i (a i)
  have agree (n : ℕ) : within n (a n) y := by
    induction n with
    | zero => exact fun _ g => (Nat.not_lt_zero _ g).elim
    | succ n ih =>
      intro i h
      change Function.update (a n) n (f n (a n)) i = _
      by_cases e : i = n
      · subst i;rw [Function.update_self]
      rw [Function.update_of_ne e]
      exact ih _ (by omega)
  exact ⟨y,fun n => (hc.determined _ _ _ (agree n)).symm ▸ below n⟩

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- The risk is charged weight s+1.  Every partial weighted sum is
eventually visible in a single cylinder account. -/
def Visible (Q : Coin → ℕ → Set Ω) (V : ℕ → Coin → ℝ) :=
  ∀ x k, ∃ n, ∑ i ∈ Finset.range k, (i+1:ℝ)*μ.real (Q x i) ≤ V n x

theorem section_cost {Q : Coin → ℕ → Set Ω} (hc : Capital V c) (vis : Visible μ Q V) :
    ∃ x, ∀ m : ℕ, (m+1:ℝ) * μ.real (⋃ i, Q x (m+i)) ≤ c := by
  obtain ⟨x,h⟩ := safe_path hc
  have b (k : ℕ) : ∑ i ∈ Finset.range k, (i+1:ℝ)*μ.real (Q x i) < c := by
    obtain ⟨n,v⟩ := vis x k
    exact v.trans_lt (h n)
  refine ⟨x,fun m => ?_⟩
  let R (s : ℕ) := ⋃ i ∈ Finset.range s, Q x (m+i)
  have mon : Monotone R := by
    intro j k e
    exact iUnion₂_mono' fun i hi => ⟨i,Finset.range_mono e hi,Subset.rfl⟩
  have eq : (⋃ i, Q x (m+i)) = ⋃ s, R s := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨i+1,mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (by omega),hi⟩⟩
    · intro hz
      obtain ⟨s,hs⟩ := mem_iUnion.mp hz
      obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hs
      exact mem_iUnion.mpr ⟨i,hi⟩
  rw [eq]
  apply le_of_tendsto ((mass_limit μ mon).const_mul (m+1:ℝ))
  apply Eventually.of_forall
  intro s
  have est : (m+1:ℝ) * μ.real (R s) ≤ ∑ i ∈ Finset.range s,
      ((↑(m+i):ℝ)+1)*μ.real (Q x (m+i)) := by
    have r : μ.real (R s) ≤ ∑ i ∈ Finset.range s, μ.real (Q x (m+i)) :=
      measureReal_biUnion_finset_le _ (fun i => Q x (m+i))
    refine (mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ (m+1:ℝ))).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (by simp) measureReal_nonneg
  have v := b (m+s)
  rw [Finset.sum_range_add] at v
  have u : 0 ≤ ∑ i ∈ Finset.range m, (i+1:ℝ)*μ.real (Q x i) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) measureReal_nonneg
  exact est.trans ((le_add_of_nonneg_left u).trans v.le)

end ClockTests

#print axioms ClockTests.safe_path
#print axioms ClockTests.section_cost
