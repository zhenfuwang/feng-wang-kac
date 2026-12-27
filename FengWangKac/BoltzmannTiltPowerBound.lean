import FengWangKac.BoltzmannTiltPopulation

/-! # Arithmetic for positive bounds with spare powers of the population -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}

structure Large (n : ℕ) : Prop where
  population : 2 ≤ n
  factor : 4 ≤ scalePow n 1

theorem eventually_large : ∀ᶠ n in atTop, Large n := by
  filter_upwards [eventually_ge_atTop 2,scalePow_eventually one_pos 4] with n hn hp
  exact ⟨hn,hp⟩

theorem Large.one (hn : Large n) : 1 ≤ n := one_le_two.trans hn.population

structure PowerBound (n : ℕ) (x p : ℝ) : Prop where
  nonneg : 0 ≤ x
  le : x ≤ scalePow n p

theorem power_self (n : ℕ) (p : ℝ) : PowerBound n (scalePow n p) p :=
  ⟨(scalePow_pos _ _).le,le_rfl⟩

theorem power_one (n : ℕ) : PowerBound n 1 0 := ⟨zero_le_one,(scalePow_zero n).ge⟩

theorem Large.two (hn : Large n) : PowerBound n 2 1 :=
  ⟨two_pos.le,le_trans (by norm_num) hn.factor⟩

theorem Large.four (hn : Large n) : PowerBound n 4 1 := ⟨by norm_num,hn.factor⟩

theorem Large.nat (hn : Large n) : PowerBound n n 960 :=
  ⟨by positivity,(scalePow_population hn.one).ge⟩

theorem Large.reciprocal (hn : Large n) : PowerBound n (n:ℝ)⁻¹ (-960) :=
  ⟨by positivity,(scalePow_reciprocal hn.one).ge⟩

theorem power_constant (hx : 0 ≤ a) : ∀ᶠ n in atTop, PowerBound n a 1 :=
  (scalePow_eventually one_pos a).mono fun _ he => ⟨hx,he⟩

namespace PowerBound

theorem mono (h : PowerBound n a p) (hn : Large n) (he : p ≤ q) : PowerBound n a q :=
  ⟨h.nonneg,h.le.trans (scalePow_mono hn.one he)⟩

theorem lower (h : PowerBound n a p) (hb : 0 ≤ b) (he : b ≤ a) : PowerBound n b p :=
  ⟨hb,he.trans h.le⟩

theorem mul (h : PowerBound n a p) (h' : PowerBound n b q) : PowerBound n (a*b) (p+q) :=
  ⟨mul_nonneg h.nonneg h'.nonneg,(mul_le_mul h.le h'.le h'.nonneg
    (scalePow_pos _ _).le).trans_eq (scalePow_mul _ _ _)⟩

theorem sum (h : PowerBound n a p) (h' : PowerBound n b q) (hn : Large n) :
    PowerBound n (a+b) (1+max p q) := by
  have hm := (h.mono hn (le_max_left p q)).le
  have hk := (h'.mono hn (le_max_right p q)).le
  refine ⟨add_nonneg h.nonneg h'.nonneg,?_⟩
  rw [← scalePow_mul]
  exact (add_le_add hm hk).trans ((two_mul _).symm.trans_le
    (mul_le_mul_of_nonneg_right hn.two.le (scalePow_pos _ _).le))

theorem square (h : PowerBound n a p) : PowerBound n (a^2) (2*p) := by
  simpa only [sq,two_mul] using h.mul h

theorem root (h : PowerBound n a p) : PowerBound n (√a) (p/2) := by
  refine ⟨sqrt_nonneg _,(sqrt_le_sqrt h.le).trans_eq ?_⟩
  rw [← sq_eq_sq₀ (sqrt_nonneg _) (scalePow_pos _ _).le,sq_sqrt (scalePow_pos _ _).le,
    scalePow_nat,show ((2:ℕ):ℝ)*(p/2) = p by push_cast; ring]

theorem divide (h : PowerBound n a p) (q : ℝ) : PowerBound n (a/scalePow n q) (p + -q) := by
  rw [div_eq_mul_inv,scalePow_inv]
  exact h.mul (power_self _ _)

end PowerBound

end Tilt

end Matching

end FengWangKac.Boltzmann
