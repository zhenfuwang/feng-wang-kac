import FengWangKac.BoltzmannHSExPair

/-! # Generating functions for even moments and their first derivatives -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Exponential
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a a₀ A L B K M R T r s d δ ε τ γ l D ν₀ Λ α : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}

def mean (N : ℕ) (a : ℝ) (f : Velocity → ℝ) := ∫ v, weighted N a f v

def reserve (N : ℕ) (a : ℝ) (f : Velocity → ℝ) := ∫ v, charged N a f v

theorem weighted_zero (f : Velocity → ℝ) (a : ℝ) (v : Velocity) :
    weighted 0 a f v = f v := by simp [weighted,poly_zero]

theorem weighted_succ (N : ℕ) (a : ℝ) (f : Velocity → ℝ) (v : Velocity) :
    weighted (N+1) a f v =
      weighted N a f v + term (N+1) a * Relaxation.weight (2*(N+1)) f v := by
  simp only [weighted,poly_succ,term_mul,Relaxation.weight,pow_mul,bracket_sq,linearEnergy]
  ring

theorem charged_zero (f : Velocity → ℝ) (a : ℝ) (v : Velocity) :
    charged 0 a f v = Relaxation.weight 2 f v := by
  rw [charged,weighted_zero,Relaxation.weight,bracket_sq]
  rfl

theorem charged_succ (N : ℕ) (a : ℝ) (f : Velocity → ℝ) (v : Velocity) :
    charged (N+1) a f v =
      charged N a f v + term (N+1) a * Relaxation.weight (2*(N+2)) f v := by
  simp only [charged,weighted_succ,Relaxation.weight,pow_mul,bracket_sq,linearEnergy]
  rw [pow_succ _ (N+1)]
  ring

theorem weighted_int (hf : LogSlice f c C a₀ A L) (N : ℕ) (a : ℝ) :
    Integrable (weighted N a f) := by
  induction N with
  | zero => simpa only [show weighted 0 a f = f from funext (weighted_zero f a)]
      using hf.density.integrable
  | succ N ih =>
    rw [funext (weighted_succ N a f)]
    exact ih.add ((weight_int hf (by omega : 0 < 2*(N+1))).const_mul _)

theorem charged_int (hf : LogSlice f c C a₀ A L) (N : ℕ) (a : ℝ) :
    Integrable (charged N a f) := by
  induction N with
  | zero =>
    rw [funext (charged_zero f a)]
    exact weight_int hf (by decide)
  | succ N ih =>
    rw [funext (charged_succ N a f)]
    exact ih.add ((weight_int hf (by omega : 0 < 2*(N+2))).const_mul _)

theorem mean_zero (hf : PositiveDensity f) (a : ℝ) : mean 0 a f = 1 := by
  simp only [mean,weighted_zero,hf.mass]

theorem reserve_zero (f : Velocity → ℝ) (a : ℝ) : reserve 0 a f = moment 2 f := by
  simp only [reserve,charged_zero,moment]

theorem mean_succ (hf : LogSlice f c C a₀ A L) (N : ℕ) (a : ℝ) :
    mean (N+1) a f = mean N a f + term (N+1) a * moment (2*(N+1)) f := by
  unfold mean moment
  rw [funext (weighted_succ N a f),integral_add (weighted_int hf N a)
    ((weight_int hf (by omega : 0 < 2*(N+1))).const_mul _),integral_const_mul]

theorem reserve_succ (hf : LogSlice f c C a₀ A L) (N : ℕ) (a : ℝ) :
    reserve (N+1) a f = reserve N a f + term (N+1) a * moment (2*(N+2)) f := by
  unfold reserve moment
  rw [funext (charged_succ N a f),integral_add (charged_int hf N a)
    ((weight_int hf (by omega : 0 < 2*(N+2))).const_mul _),integral_const_mul]

theorem mean_mono (hf : LogSlice f c C a₀ A L) (ha : 0 ≤ a) :
    Monotone (fun N => mean N a f) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [mean_succ hf]
  exact le_add_of_nonneg_right (mul_nonneg (term_nonneg ha _) (moment_nonneg hf.density _))

theorem reserve_mono (hf : LogSlice f c C a₀ A L) (ha : 0 ≤ a) :
    Monotone (fun N => reserve N a f) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [reserve_succ hf]
  exact le_add_of_nonneg_right (mul_nonneg (term_nonneg ha _) (moment_nonneg hf.density _))

theorem reserve_nonneg (hf : PositiveDensity f) (ha : 0 ≤ a) (N : ℕ) :
    0 ≤ reserve N a f := integral_nonneg fun v => (charged_pos hf ha N v).le

end FengWangKac.Boltzmann.Continuation.Exponential
