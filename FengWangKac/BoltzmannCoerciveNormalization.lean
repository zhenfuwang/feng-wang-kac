import FengWangKac.BoltzmannCoerciveContradiction

/-! # Normalizing the entropy of a putative counterexample -/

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
variable {scale : ℕ → ℝ} {seq' : ℕ → Velocity → ℝ}

def Coercive (c C a A : ℝ) (g : Velocity → ℝ) : Prop :=
  ∃ K > (0:ℝ), ∀ {f : Velocity → ℝ}, TwoGaussians f c C a A → PositiveDensity f →
    Measurable f → SameMoments f g → entropy f g ≤ K * production f

theorem production_nonneg (hp : PositiveDensity f) : 0 ≤ production f :=
  integral_nonneg (cost_nonneg hp)

theorem normalize (hg : TwoGaussians g c C a A) (hm : Measurable g)
    (he : Equilibrium g) (hn : ¬ Coercive c C a A g) (hε : 0 < ε) :
    ∃ (f : Velocity → ℝ) (r : ℝ), Trial c C a A g f r ∧ r^2 * production f ≤ ε := by
  unfold Coercive at hn
  push Not at hn
  obtain ⟨f,hf,hp,hf',hs,h⟩ := hn ε⁻¹ (inv_pos.mpr hε)
  have h₀ := (mul_nonneg (inv_pos.mpr hε).le (production_nonneg hp)).trans_lt h
  let r := (√(entropy f g))⁻¹
  have hr : r^2 = (entropy f g)⁻¹ := by unfold r; rw [inv_pow,sq_sqrt h₀.le]
  refine ⟨f,r,⟨hg,hf,hm,hf',hp,he,hs,by rw [hr,inv_mul_cancel₀ h₀.ne']⟩,?_⟩
  rw [hr,inv_mul_le_iff₀ h₀,mul_comm]
  exact ((inv_mul_lt_iff₀ hε).mp h).le

end HardRelaxation

end FengWangKac.Boltzmann
