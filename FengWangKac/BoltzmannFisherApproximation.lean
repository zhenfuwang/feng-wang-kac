import FengWangKac.BoltzmannFisherSandwich

/-! # Smooth approximations with common Gaussian and logarithmic bounds -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Fisher
namespace Approximation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}

theorem normalized_slice (hf : LogSlice f c C a A L) (hr : r ∈ Ioc (0:ℝ) 1)
    (hm : mass r f ∈ Icc (1/2:ℝ) 2) :
    LogSlice (normalized r f) (c*exp (-2*A)/2) (2*(C*exp a)) (a/2) (2*A) (4*L) := by
  have hp := (by norm_num : (0:ℝ) < 1/2).trans_le hm.1
  have hc := hf.bounds.lower_pos
  have hC := hf.bounds.upper_pos
  have hA := hf.bounds.exponent
  refine ⟨⟨fun v => div_pos (exp_pos _) hp,?_⟩,⟨by positivity,by positivity,
    half_pos hf.bounds.decay,by positivity,fun v => ?_,fun v => ?_⟩,
    normalized_control hf.logControl hr hp⟩
  · unfold normalized
    rw [integral_div]
    exact div_self hp.ne'
  · rw [normalized,le_div_iff₀ hp]
    refine le_trans ?_ (raw_bounds hf hr v).1
    have ht : 0 ≤ bell (c*exp (-2*A)/2) (2*A) v := by unfold bell; positivity
    exact (mul_le_mul_of_nonneg_left hm.2 ht).trans_eq (by unfold bell; ring)
  · rw [normalized,div_le_iff₀ hp]
    refine (raw_bounds hf hr v).2.trans ?_
    have ht : 0 ≤ bell (2*(C*exp a)) (a/2) v := by unfold bell; positivity
    exact le_trans (by unfold bell; apply le_of_eq; ring) (mul_le_mul_of_nonneg_left hm.1 ht)

theorem approximation (hf : LogSlice f c C a A L) :
    ∃ seq : ℕ → Velocity → ℝ,
      (∀ n, LogSlice (seq n) (c*exp (-2*A)/2) (2*(C*exp a)) (a/2) (2*A) (4*L)) ∧
      (∀ n, ContDiff ℝ 2 (seq n)) ∧
      ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((mass_limit hf).eventually (Icc_mem_nhds (by norm_num : (1/2:ℝ) < 1) one_lt_two))
  refine ⟨fun n => normalized (stepSize 1 (n+N)) f,
    fun n => normalized_slice hf (stepSize_range zero_lt_one _) (hN _ (Nat.le_add_left _ _)),
    fun n => (raw_smooth hf (stepSize_range zero_lt_one _).1).div_const _,fun v => ?_⟩
  have hh := (raw_limit hf v).div (mass_limit hf) one_ne_zero
  rw [div_one] at hh
  exact hh.comp (tendsto_add_atTop_nat N)

end Approximation
end Fisher

end FengWangKac.Boltzmann
