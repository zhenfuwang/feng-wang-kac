import FengWangKac.BoltzmannCoerciveShift

/-! # Bounds on a velocity ball and stability under linear combinations -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}

structure OnBall (R K : ℝ) (h : Velocity → ℝ) : Prop where
  bound : ∀ v, ‖v‖ ≤ R → |h v| ≤ K
  lip : ∀ v w, ‖v‖ ≤ R → ‖w‖ ≤ R → |h v - h w| ≤ K * dist v w

theorem OnBall.add (hf : OnBall R K f) (hg : OnBall R M g) : OnBall R (K+M) (f+g) := by
  refine ⟨fun v hv => (abs_add_le _ _).trans (add_le_add (hf.bound v hv) (hg.bound v hv)),?_⟩
  intro v w hv hw
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf.lip v w hv hw) (hg.lip v w hv hw))

theorem OnBall.scale (hf : OnBall R K f) (s : ℝ) : OnBall R (|s| * K) (s • f) := by
  constructor
  · intro v hv
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.bound v hv) (abs_nonneg _)
  intro v w hv hw
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.lip v w hv hw) (abs_nonneg _)

theorem OnBall.sub (hf : OnBall R K f) (hg : OnBall R M g) : OnBall R (K+M) (f-g) := by
  simpa only [neg_one_smul,abs_neg,abs_one,one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem OnBall.continuousAt (h : OnBall R K f) (hv : ‖v‖ < R) :
    ContinuousAt f v := by
  rw [ContinuousAt]
  have hs : ∀ᶠ w in 𝓝 v, ‖w‖ < R := continuous_norm.continuousAt.eventually (gt_mem_nhds hv)
  have hh : Tendsto (fun w => K * dist w v) (𝓝 v) (𝓝 0) := by
    have he : Continuous (fun w => K * dist w v) := by fun_prop
    simpa using he.tendsto v
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh
  filter_upwards [hs] with w hw
  rw [Real.dist_eq]
  exact h.lip w v hw.le hv.le

end HardRelaxation

end FengWangKac.Boltzmann
