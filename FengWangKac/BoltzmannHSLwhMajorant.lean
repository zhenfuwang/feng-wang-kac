import FengWangKac.BoltzmannHSLwhTube

/-! # An integrable majorant near a single particle diagonal -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

open Fisher
variable {x₀ y₀ u₁ u₂ : SphereFunction} {α : ℝ} {z₀ : Directions}

variable {Ψ : Velocity → ℝ} {X₀ Y₀ : Fin 3 → SphereFunction}

variable {B : Configuration n} {ρ : ℝ} {k : Fin 3}

open DiagonalEnergy

theorem zero_off_support (hf : ContDiff ℝ 2 F) (hv : V ∉ tsupport F) (a : ℝ) :
    density a F V = 0 := by
  have he (i) : particleGradient F i V = 0 := by
    rw [particleGradient_eq (hf.differentiable (by norm_num) _),fderiv_of_notMem_tsupport _ hv]
    simp
  simp [density,blockSum,he]

theorem factor_block_bound (hf : Core F) {m : ℕ} (ℓ : Fin n)
    (hK : ‖particleGradient (factor i j m) ℓ V‖ ≤ K * ‖V i - V j‖⁻¹)
    (hM : ‖F V‖ ≤ M) :
    ‖particleGradient (factor i j m * F) ℓ V‖^2 ≤
      2 * ‖particleGradient F ℓ V‖^2 + 2*(M*K)^2 * (‖V i - V j‖^2)⁻¹ := by
  rw [particleGradient_mul ((factor_smooth i j m).differentiable (by simp) V) (hf.derivative V)]
  let z := ‖particleGradient F ℓ V‖
  let t := (M*K)*‖V i - V j‖⁻¹
  have h₁ : ‖factor i j m V • particleGradient F ℓ V‖ ≤ z := by
    rw [norm_smul,Real.norm_of_nonneg (factor_range _ _ _ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (factor_range _ _ _ _).2
  have h₂ : ‖F V • particleGradient (factor i j m) ℓ V‖ ≤ t := by
    rw [norm_smul]
    unfold t
    rw [mul_assoc]
    exact mul_le_mul hM hK (norm_nonneg _) ((norm_nonneg _).trans hM)
  have hh := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  rw [show 2 * (M*K)^2 * (‖V i-V j‖^2)⁻¹ = 2*t^2 by
    unfold t
    rw [mul_pow (M*K) _ 2,inv_pow,mul_assoc]]
  change (z+t)^2 ≤ 2*z^2 + 2*t^2
  linarith only [sq_nonneg (z-t)]

theorem tube_majorant (hf : Core F) (hij : i ≠ j) (ha : 0 < a) :
    ∃ B : Configuration n → ℝ, IntegrableOn B (tsupport F) ∧
      ∀ m V, ‖density a (factor i j m * F) V‖ ≤ B V := by
  obtain ⟨M,hM⟩ := hf.compact.exists_bound_of_continuous hf.regular.continuous
  obtain ⟨K,_,hK⟩ := factor_gradient_bound (N := n)
  let B : Configuration n → ℝ := fun V =>
    (2 * blockSum F V + n*(2*(M*K)^2 * (‖V i - V j‖^2)⁻¹))/a
  refine ⟨B,?_,fun m V => ?_⟩
  · have hs : Continuous (blockSum F) :=
      continuous_finset_sum _ fun ℓ _ => (block_continuous hf.regular ℓ).norm.pow 2
    have hi := integrableOn_inverse_square_separation hij
      (show IsCompact (tsupport F) from hf.compact)
    exact (((hs.continuousOn.integrableOn_compact hf.compact).const_mul 2).add
      ((hi.const_mul (2*(M*K)^2)).const_mul (n:ℝ))).div_const a
  rw [Real.norm_of_nonneg (density_nonneg (hf.tube _ _ _).pos ha V),density]
  refine (div_le_div_of_nonneg_left (show 0 ≤ blockSum (factor i j m * F) V from
    Finset.sum_nonneg fun _ _ => sq_nonneg _) ha
    (le_add_of_nonneg_right ((hf.tube i j m).pos V))).trans (div_le_div_of_nonneg_right ?_ ha.le)
  have hu := Finset.sum_le_sum (s := Finset.univ) fun ℓ _ =>
    factor_block_bound hf ℓ (hK m i j hij V ℓ) (hM V)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hu
  exact hu

end ParticleFI
end FengWangKac.Boltzmann
