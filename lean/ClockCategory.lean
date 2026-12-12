import ClockBlanket
open Set
namespace ClockTests

variable {p : Rule} (hp : step p) (tab : Table p)
variable {T : ℕ → Set RealBits} {R : ℕ → ∀ n, Packet p n → Prop}
variable (h : stable tab R) (w : witnessed tab R) (u : Strong T R)
include hp h w u

/-- Failure of row domination leaves an explicit binary point outside the union. -/
theorem category_cover (g : Rule)
    (b : ∀ i, io fun k => deadline tab R (hit_any tab R h w) i k ≤ g k) :
    write (predict tab g) ∉ ⋃ i, T i :=
  escape_io _ hp u (predict_io tab R _ h g b)

/-- A common bound allows one closed nowhere-dense cover for each tail. -/
theorem category_add (g : Rule)
    (b : ∀ i, ae fun k => deadline tab R (hit_any tab R h w) i k ≤ g k) :
    (⋃ i, T i) ⊆ ⋃ l, missed (predict tab g) g l ∧
    ∀ l, hidden (missed (predict tab g) g l) :=
  ⟨blanket_ae _ _ u (predict_ae tab R _ h g b),missed_hidden _ _ hp⟩

end ClockTests

#print axioms ClockTests.category_cover
#print axioms ClockTests.category_add
