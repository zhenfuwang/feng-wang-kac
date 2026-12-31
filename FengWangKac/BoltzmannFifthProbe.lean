import FengWangKac.BoltzmannFifthWeight

/-! # A weighted Hardy estimate before removing the smooth radial cutoff -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Late
open JointEntropyPair Sharp Sums InformationTheory LongTime Relaxation Appendix

variable {n k m : ℕ} {i j : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {p : Pair} {σ : Direction} {V : Configuration n} {F G : Configuration n → ℝ}
variable {x y z h X Y S I : ℝ} {Z : ∀ n, ℝ → State n}
variable {μ : Measure Velocity} {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ}
variable {ξ η : Velocity} {ρ κ : ℝ} {ι : Type*}
open ParticleFI ParticleFI.Marginal
variable {P : Configuration n → Configuration n} {χ : Configuration n → ℝ}
variable {U H : Configuration n → Velocity}
variable {J : ℝ}

open KacFisherPropagation

theorem twice_inner (v w : Velocity) :
    -2 * ⟪v,w⟫_ℝ ≤ ‖v‖^2 + ‖w‖^2 := by
  have h := sq_nonneg ‖v+w‖
  rw [norm_add_sq_real] at h
  linarith

theorem Passive.energy (h : Passive i χ) (hs : HasWeakScore F P)
    (hi : Integrable F) (hn : ∀ᵐ V ∂volume, 0 ≤ F V)
    (hp : Integrable (fun V => ‖P V i‖^2 * F V))
    (hh : ContDiff ℝ 1 H) (hk : HasCompactSupport H)
    (hb : ∀ V, ‖H V‖^2 ≤ particleDivergence H i V + B) :
    Expected volume (fun V => χ V * (‖H V‖^2 * F V))
      ((∫ V, χ V * (‖P V i‖^2 * F V)) + 2*B * ∫ V, χ V * F V) := by
  have hu := h.integrable hp
  have hv : Integrable (fun V => ‖H V‖^2 * F V) := hi.bdd_mul
    (hh.continuous.norm.pow _).aestronglyMeasurable
    ((compact_sq_norm hk).exists_bound_of_continuous (hh.continuous.norm.pow _))
  have hw := h.integrable hv
  have hd := h.integrable (ParticleFisher.divergence_int hi ⟨H,hh,hk⟩ i)
  have hj := h.integrable (pair_integrable hs hh hk i)
  have hz := h.integrable hi
  have h₁ : (∫ V, χ V * (‖H V‖^2 * F V)) ≤
      ∫ V, χ V * (particleDivergence H i V * F V) + B * (χ V * F V) := by
    refine integral_mono_ae hw (hd.add'' (hz.const_mul _)) ?_
    filter_upwards [hn] with V hV
    have hx := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb V) hV) (h.range V).1
    linarith only [hx]
  have h₂ : (∫ V, -2 * (χ V * (⟪P V i,H V⟫_ℝ * F V))) ≤
      ∫ V, χ V * (‖P V i‖^2 * F V) + χ V * (‖H V‖^2 * F V) := by
    refine integral_mono_ae (hj.const_mul _) (hu.add hw) ?_
    filter_upwards [hn] with V hV
    have hx := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (twice_inner (P V i) (H V)) hV) (h.range V).1
    linarith only [hx]
  rw [integral_add hd (hz.const_mul _),integral_const_mul,h.weak hs hh hk] at h₁
  rw [integral_const_mul,integral_add hu hw] at h₂
  exact ⟨hw,by linarith only [h₁,h₂]⟩

end Late
end FengWangKac.Boltzmann
