import FengWangKac.BoltzmannFisherApproximation

/-! # Continuity of Fisher information under uniform logarithmic bounds -/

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

theorem energy_limit (hs : ∀ n, LogSlice (seq n) c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) (v : Velocity) :
    Tendsto (fun n => energyDensity (amplitude (seq n)) v) atTop
      (𝓝 (energyDensity (amplitude f) v)) := by
  have hd := score_limit (fun n => (hs n).logControl) (log_limit hs ht) v
  simp_rw [amplitude_energy (slice_limit hs ht),fun n => amplitude_energy (hs n)]
  exact ((ht v).mul (hd.norm.pow 2)).div_const 4

theorem energy_bound (hf : LogSlice f c C a A L) (v : Velocity) :
    ‖energyDensity (amplitude f) v‖ ≤ L^2/4 * (linearEnergy v * bell C a v) := by
  rw [Real.norm_of_nonneg (show 0 ≤ energyDensity (amplitude f) v from sq_nonneg _),
    amplitude_energy hf]
  have hh := pow_le_pow_left₀ (norm_nonneg _) (hf.logControl.first v) 2
  rw [mul_pow,show bracket v^2 = linearEnergy v from bracket_sq v] at hh
  have he := mul_le_mul (hf.bounds.upper v) hh (sq_nonneg _) ((hf.density.pos v).le.trans
    (hf.bounds.upper v))
  linarith only [he]

theorem information_limit (hs : ∀ n, LogSlice (seq n) c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) :
    Tendsto (fun n => information (seq n)) atTop (𝓝 (information f)) := by
  refine Tendsto.const_mul _ ?_
  exact tendsto_integral_of_dominated_convergence _
    (fun n => (amplitude_energy_int (hs n)).aestronglyMeasurable)
    ((energy_bell (hs 0).bounds.decay C).const_mul (L^2/4))
    (fun n => ae_of_all _ (energy_bound (hs n))) (ae_of_all _ (energy_limit hs ht))

theorem information_continuous (hu : LogSolution b γ u T c C a A L) :
    ContinuousOn (fun t => information (u t)) (Icc 0 T) := by
  intro t ht
  apply tendsto_of_seq_tendsto
  intro ts hs
  have he : ∀ᶠ n in atTop, ts n ∈ Icc 0 T := hs.eventually self_mem_nhdsWithin
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  apply (tendsto_add_atTop_iff_nat N).mp
  apply information_limit (fun n => hu.slice _ (hN (n+N) (Nat.le_add_left _ _)))
  intro v
  exact ((hu.continuous_time v t ht).tendsto.comp hs).comp (tendsto_add_atTop_nat N)

end Approximation
end Fisher

end FengWangKac.Boltzmann
