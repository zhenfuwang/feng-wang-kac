import FengWangKac.BoltzmannHSLnCost

/-! # Relative entropy against an arbitrary thermal state at every time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



theorem thermal_test (hT : 0 < T) (w : Velocity) :
    ∃ K, QuadraticTest (fun v => log (thermal T w v)) K := by
  let D := 1/(2*T)
  have hd : 0 < D := by unfold D; positivity
  let M := |log (thermalScale T)|
  have hm : 0 ≤ M := abs_nonneg _
  refine ⟨M + 2*D*(1 + ‖w‖^2),(continuous_thermal _ _).measurable.log,by positivity,?_⟩
  intro v
  have he : ‖v-w‖^2 ≤ 2*(‖v‖^2 + ‖w‖^2) := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v w) 2,
      sq_nonneg (‖v‖-‖w‖)]
  rw [thermal,bell,log_mul (thermalScale_pos hT).ne' (exp_pos _).ne',log_exp,Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_neg,abs_of_nonneg hd.le,abs_of_nonneg (sq_nonneg ‖v-w‖)]
  change M + D * ‖v-w‖^2 ≤ (M + 2*D*(1+‖w‖^2)) * (1+‖v‖^2)
  linarith only [mul_le_mul_of_nonneg_left he hd.le,
    show 0 ≤ M*‖v‖^2 by positivity,show 0 ≤ D*‖w‖^2*‖v‖^2 by positivity,hd]

theorem relative_eq (hf : Density f) (hg : PositiveDensity g)
    (hi : Integrable (fun v => log (f v)*f v)) (hj : Integrable (fun v => log (g v)*f v)) :
    Integrable (fun v => f v * log (f v / g v)) ∧
    velocityEntropy f g = boltzmannEntropy f - (∫ v, log (g v)*f v) := by
  have he : (fun v => f v * log (f v/g v)) = fun v => log (f v)*f v - log (g v)*f v := by
    funext v
    dsimp only
    rcases (hf.nonneg v).eq_or_lt with h|h
    · simp [← h]
    rw [log_div h.ne' (hg.pos v).ne']
    ring
  rw [velocityEntropy,he,boltzmannEntropy,integral_sub hi hj]
  exact ⟨hi.sub' hj,rfl⟩

namespace Scheme.Limit

variable {S : Scheme b γ f} (h : S.Limit φ u)
include h

theorem boltzmann (ht : 0 ≤ t) :
    Integrable (fun v => log (u t v)*u t v) ∧
      Tendsto (fun n => boltzmannEntropy (S.path (φ n) t)) atTop
        (𝓝 (boltzmannEntropy (u t))) := by
  obtain ⟨M,_,hm⟩ := S.moments 4
  refine entropy_limit (seq := fun n => S.path (φ n) t) (M := M)
    (fun n => S.slice (φ n) ht) (h.density t ht) (h.pointwise t ht)
    (fun n => S.cubic (φ n) ht) ?_
  intro n
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice (φ n) ht
  exact ⟨Relaxation.weight_int hs (by decide),hm _ _ ht⟩

theorem relative (ht : 0 ≤ t) (hT : 0 < T) (w : Velocity) :
    Integrable (fun v => u t v * log (u t v / thermal T w v)) ∧
      Tendsto (fun n => velocityEntropy (S.path (φ n) t) (thermal T w)) atTop
        (𝓝 (velocityEntropy (u t) (thermal T w))) := by
  obtain ⟨K,hK⟩ := thermal_test hT w
  obtain ⟨hi,hh⟩ := h.quadratic ht hK
  obtain ⟨hj,he⟩ := h.boltzmann ht
  have hg := thermal_density hT w
  obtain ⟨ha,hb⟩ := relative_eq (h.density t ht) hg hj hi
  refine ⟨ha,?_⟩
  rw [hb]
  refine (he.sub hh).congr' (Eventually.of_forall fun n => ?_)
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice (φ n) ht
  obtain ⟨_,_,_,_,hq⟩ := thermal_stationary hT w
  exact (relative_eq (S.densities _ ht) hg (entropy_integrable hs)
    (log_cross hs.density hs.bounds hg hq.bounds)).2.symm

end Scheme.Limit

end Continuation.Viscosity
end FengWangKac.Boltzmann
