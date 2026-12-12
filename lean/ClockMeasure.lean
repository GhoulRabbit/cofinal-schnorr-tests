import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Set MeasureTheory Filter Topology
namespace ClockTests

noncomputable def eps (n : ℕ) : ℝ := (1/2 : ℝ)^n

theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

theorem eps_next (n : ℕ) : eps (n+1) + eps (n+1) = eps n := by
  unfold eps
  rw [pow_succ]
  ring

theorem eps_anti : Antitone eps := by
  apply antitone_nat_of_succ_le
  intro n
  linarith [eps_next n, eps_pos (n+1)]

theorem eps_small : Tendsto eps atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]


theorem mass_limit {f : ℕ → Set Ω} (h : Monotone f) :
    Tendsto (fun n => μ.real (f n)) atTop (𝓝 (μ.real (⋃ n, f n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop h)

theorem mass_le {f : ℕ → Set Ω} (h : Monotone f) (c : ℝ)
    (b : ∀ m, μ.real (f m) ≤ c) : μ.real (⋃ n, f n) ≤ c :=
  le_of_tendsto (mass_limit μ h) (Eventually.of_forall b)

theorem mass_tail {f : ℕ → Set Ω} (h : Monotone f)
    (d : ∀ n, μ.real (f (n+1)) ≤ μ.real (f n) + eps (n+1)) (s : ℕ) :
    μ.real (⋃ n, f n) ≤ μ.real (f s) + eps s := by
  have t : Antitone (fun n => μ.real (f n) + eps n) := by
    apply antitone_nat_of_succ_le
    intro n
    dsimp
    linarith [eps_next n,d n]
  refine le_of_tendsto (mass_limit μ h) ?_
  filter_upwards [eventually_ge_atTop s] with n hn
  exact (le_add_of_nonneg_right (eps_pos n).le).trans (t hn)

/-- These are finite clopen codes in the application. -/
structure Pieces (Ω : Type*) where
  Has : Set Ω → Prop
  empty : Has ∅
  union : ∀ {U V}, Has U → Has V → Has (U ∪ V)

structure Name (μ : Measure Ω) (C : Pieces Ω) (n : ℕ) where
  approx : ℕ → Set Ω
  finite : ∀ s, C.Has (approx s)
  mono : Monotone approx
  cap : μ.real (⋃ s, approx s) ≤ eps n
  rate : ∀ s, μ.real (⋃ t, approx t) ≤ μ.real (approx s) + eps s

def Name.value {μ : Measure Ω} {C : Pieces Ω} {n : ℕ} (p : Name μ C n) : Set Ω :=
  ⋃ t, p.approx t

abbrev Test (μ : Measure Ω) (C : Pieces Ω) := ∀ n, Name μ C n

def Failed {μ : Measure Ω} {C : Pieces Ω} (T : Test μ C) (x : Ω) : Prop :=
  ∀ n, x ∈ (T n).value

end ClockTests

#print axioms ClockTests.eps_pos
#print axioms ClockTests.eps_next
#print axioms ClockTests.eps_anti
#print axioms ClockTests.eps_small
#print axioms ClockTests.mass_limit
#print axioms ClockTests.mass_le
#print axioms ClockTests.mass_tail
