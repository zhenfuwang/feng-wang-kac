import FengWangKac.LandauPieceMatrix

/-! # Polynomial barriers for a fixed diffusion frame -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem weight_eq (n : ℕ) : weight n = weightedCutoff n 1 := by
  ext v
  simp [weight,weightedCutoff]

theorem weight_laplacian (n : ℕ) :
    ∃ C > (0:ℝ), ∀ (S : DiffusionFrame) v,
      |frameLaplacian S (weight n) v| ≤ C * frameTrace S * weight n v := by
  obtain ⟨M,hm,_⟩ := Cutoff.radial
  have hh := (Cutoff.constant hm).all hm contDiff_const n
  let C := Cutoff.scale M n
  have hc : 1 ≤ C := Cutoff.scale_ge_one hm _
  refine ⟨C,zero_lt_one.trans_le hc,?_⟩
  intro S v
  have hv := bracket_pos v
  have h₁ : |bracket v^(2*n) * bracket v^2 * frameLaplacian S (weight n) v| ≤ C * frameTrace S := by
    rw [weight_eq]
    unfold frameLaplacian frameTrace
    rw [Finset.mul_sum,Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      hh.hessian v (show 0 < (1 : Velocity → ℝ) v from zero_lt_one) (S i))
  rw [abs_mul,abs_of_pos (by positivity : 0 < bracket v^(2*n)*bracket v^2)] at h₁
  rw [weight,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (bracket_ge_one v))) (abs_nonneg _)) h₁

theorem laplacian_add (hf : ContDiff ℝ (1+1) f) (hg : ContDiff ℝ (1+1) g)
    (S : DiffusionFrame) (v : Velocity) :
    frameLaplacian S (fun x => f x + g x) v = frameLaplacian S f v + frameLaplacian S g v := by
  unfold frameLaplacian
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let γ := fun r : ℝ => v + r • S i
  have hc : ContDiff ℝ (1+1) γ := by unfold γ; fun_prop
  have h₁ := hf.comp hc
  have h₂ := hg.comp hc
  have he : deriv (fun r => (f ∘ γ) r + (g ∘ γ) r) = deriv (f ∘ γ) + deriv (g ∘ γ) :=
    funext fun r => deriv_fun_add (h₁.differentiable (by simp) r) (h₂.differentiable (by simp) r)
  change deriv (deriv (fun r => (f ∘ γ) r + (g ∘ γ) r)) 0 = _
  rw [he]
  exact deriv_add (h₁.deriv'.differentiable le_rfl 0) (h₂.deriv'.differentiable le_rfl 0)

theorem laplacian_scale (hf : ContDiff ℝ (1+1) f) (S : DiffusionFrame) (v : Velocity) (c : ℝ) :
    frameLaplacian S (fun x => c * f x) v = c * frameLaplacian S f v := by
  unfold frameLaplacian directionalSecond
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let γ := fun r : ℝ => v + r • S i
  have hc : ContDiff ℝ (1+1) γ := by unfold γ; fun_prop
  have h₁ := hf.comp hc
  have he : deriv (fun r => c*(f ∘ γ) r) = fun r => c*deriv (f ∘ γ) r :=
    funext fun r => deriv_const_mul c (h₁.differentiable (by simp) r)
  change deriv (deriv (fun r => c*(f ∘ γ) r)) 0 = _
  rw [he]
  exact deriv_const_mul c (h₁.deriv'.differentiable le_rfl 0)

end Landau

end FengWangKac
