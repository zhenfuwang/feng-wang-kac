import FengWangKac.BoltzmannHSLwqClosed

/-! # Continuity of singular collision averages on bounded Fisher classes -/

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

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {X₁ : ℕ → Configuration n → ℝ}

theorem factor_split (hγ : VerySoft γ) (hδ : 0 < δ) (hr : 0 ≤ r) :
    factor γ r ≤ δ^(γ+3)*(r^2)⁻¹ + δ^(γ+1) := by
  rcases le_total r δ with h|h
  · exact (factor_small hγ hr h).trans (le_add_of_nonneg_right (by positivity))
  exact (factor_large hγ hδ h).trans (le_add_of_nonneg_left (by positivity))

private theorem pointwise {f g : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hγ : VerySoft γ) (hδ : 0 < δ) (hr : 0 ≤ r) :
    factor γ r * ‖f-g‖ ≤
      δ^(γ+3)*((r^2)⁻¹*f+(r^2)⁻¹*g) + δ^(γ+1)*|f-g| := by
  rw [Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right (factor_split hγ hδ hr) (abs_nonneg _)).trans ?_
  rw [add_mul,← mul_add,mul_assoc]
  have hu : |f-g| ≤ f+g := by rw [abs_le]; constructor <;> linarith
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu
    (by positivity)) (by positivity)) le_rfl

theorem collision_compare (hf : FisherLaw F I) (hg : FisherLaw G I)
    (hb : First b) (hγ : VerySoft γ) (hij : i ≠ j) (ht : Lip H L) (hδ : 0 < δ) :
    |collision (full b γ) F H i j - collision (full b γ) G H i j| ≤
      (L*angularCost b)*(δ^(γ+3)*(I^2+I^2) + δ^(γ+1)*variation F G) := by
  have hm (F : Configuration n → ℝ) (hf : FisherLaw F I) :
      Integrable (fun V => F V * Boltzmann.step (full b γ) i j H V) := by
    simpa only [mul_comm (F _)] using (hf.integrated_step hb hγ hij ht).1
  have hl := mul_nonneg ht.nonneg (angularCost_nonneg b)
  have h₁ := ((hf.hardy hij).add (hg.hardy hij)).scale
    (show 0 ≤ δ^(γ+3) by positivity)
  have h₂ : Sums.Expected volume (fun V => |F V-G V|) (variation F G) :=
    ⟨(hf.integrable.sub hg.integrable).abs,le_rfl⟩
  have hu := (h₁.add (h₂.scale (show 0 ≤ δ^(γ+1) by positivity))).scale hl
  rw [collision,collision,← integral_sub (hm F hf) (hm G hg),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hu.integrable ?_).trans hu.le
  filter_upwards [hf.nonneg,hg.nonneg] with V hV hW
  rw [← sub_mul,norm_mul,mul_comm ‖_ - _‖]
  refine (mul_le_mul_of_nonneg_right (step_bound ht hij hb γ V) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (pointwise hV hW hγ hδ (speed_nonneg _)) hl

theorem Converges.collision (h : Converges X₁ F I) (hb : First b) (hγ : VerySoft γ)
    (hij : i ≠ j) (ht : Lip G L) :
    Tendsto (fun l => Marginal.collision (full b γ) (X₁ l) G i j) atTop
      (𝓝 (Marginal.collision (full b γ) F G i j)) := by
  have hp : 0 < γ+3 := by linarith [hγ.1]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hu : Tendsto (fun m => (L*angularCost b)*((scale m)^(γ+3)*(I^2+I^2)))
      atTop (𝓝 0) := by
    have hs : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hh := hs.rpow_const (Or.inr hp.le)
    simpa only [Real.zero_rpow hp.ne',zero_mul,mul_zero] using
      (hh.mul_const (I^2+I^2)).const_mul (L*angularCost b)
  obtain ⟨m,hm⟩ := (hu.eventually (gt_mem_nhds hε)).exists
  have h₁ := ((h.variation_limit.const_mul ((scale m)^(γ+1))).const_add
    ((scale m)^(γ+3)*(I^2+I^2))).const_mul (L*angularCost b)
  rw [mul_zero,add_zero] at h₁
  filter_upwards [h.levels,h₁.eventually (gt_mem_nhds hm)] with l hl hh
  rw [Real.dist_eq]
  exact (collision_compare hl h.closed hb hγ hij ht (scale_pos m)).trans_lt hh

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
