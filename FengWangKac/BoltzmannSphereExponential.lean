import FengWangKac.BoltzmannSphereCoerciveDecay

/-! # Simultaneous exponential relative entropy and total variation estimates -/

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
variable {x y z x' y' z' U B' N P Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}
variable {scale : ℕ → ℝ} {seq' : ℕ → Velocity → ℝ}

theorem exponential (hu : GlobalReference sphereRate u c C a A)
    (hg : TwoGaussians g c C a A) (hp : PositiveDensity g) (hm : Measurable g)
    (he : Equilibrium g) (hs : SameMoments (u 0) g) :
    ∃ δ > (0:ℝ), (∀ t, 0 ≤ t →
      velocityEntropy (u t) g ≤ velocityEntropy (u 0) g * exp (-δ*t)) ∧
      ExponentialRelaxation u g c C a A (√(2 * velocityEntropy (u 0) g)) (δ/2) := by
  obtain ⟨δ,hδ,hd⟩ := decay_estimate hu hg hp hm he hs
  refine ⟨δ,hδ,hd,he,hp,hm,hg,sqrt_nonneg _,half_pos hδ,fun t ht => ?_⟩
  have hf := hu.curve t ht
  have h₀ := left_mem_Icc.mpr ht
  have h₁ := right_mem_Icc.mpr ht
  have hnn := mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (kl_nonneg (hf.bounds _ h₀) hg (hf.density _ h₀) hp)
  refine (l1_le (hf.bounds _ h₁) hg (hf.density _ h₁) hp).trans
    ((sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hd t ht) (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_)
  rw [← mul_assoc,Real.sqrt_mul hnn,show -δ*t = -(δ/2)*t + -(δ/2)*t by ring,
    exp_add,← sq,sqrt_sq (exp_pos _).le]

end HardRelaxation

end FengWangKac.Boltzmann
