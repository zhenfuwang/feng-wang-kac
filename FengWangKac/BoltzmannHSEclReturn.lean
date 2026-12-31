import FengWangKac.BoltzmannHSEclBlur

/-! # Gain of the reserved angular band at a prescribed spatial scale -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open Fisher.LocalCap
namespace Frozen

variable {F₀ : Velocity → ℝ} {U : Frame}
theorem disk_nn (hf : Density f) (X r : ℝ) (x : Velocity) (t : ℝ) :
    0 ≤ disk X (aim r f x) t :=
  integral_nonneg fun _ => mul_nonneg (cutoff_nn _ _) (aim_mem hf _ _ _).1

theorem disk_price (hf : Density f) (hr : 0 < r) (hX : 1 ≤ X) (hK : 1 ≤ K)
    (ht : t ∈ Icc (K*r/4) (K*r)) (x : Velocity) :
    disk X (aim r f x) t ≤
      (blurCharge/K^3) * (∫ v in closedBall x (32*X*K*r), f v) := by
  have hi : Integrable (fun p : Pair =>
      cutoff X ‖p.1‖ * (closedBall (x-t • p.1) (2*r)).indicator f p.2) := by
    have hm : Measurable (fun p : Pair =>
        (closedBall (x-t • p.1) (2*r)).indicator f p.2) := by
      simp only [indicator,mem_closedBall]
      exact Measurable.ite (measurableSet_le (measurable_snd.dist
        (measurable_const.sub (measurable_const.smul measurable_fst))) measurable_const)
        (hf.measurable.comp measurable_snd) measurable_const
    refine ((cutoff_int X).mul_prod hf.integrable).mono'
      ((((cutoff_meas X).comp measurable_fst.norm).mul hm).aestronglyMeasurable)
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (cutoff_nn _ _)
      (indicator_nonneg (fun _ _ => hf.nonneg _) _))]
    exact mul_le_mul_of_nonneg_left (indicator_le_self' (fun _ _ => hf.nonneg _) _)
      (cutoff_nn _ _)
  unfold disk aim
  simp_rw [← integral_indicator measurableSet_closedBall,← integral_const_mul]
  rw [integral_integral_swap hi]
  exact integral_mono hi.integral_prod_right
    ((hf.integrable.indicator measurableSet_closedBall).const_mul _)
    (fun v => travel hf hr hX hK ht x v)

theorem beam_price (hb : Charges b ν₀ G) (hf : Density f) (hr : 0 < r)
    (hX : 1 ≤ X) (hK : 1 ≤ K) (x : Velocity) :
    (∫ w, beam b (K*r) X (aim r f x) x w) ≤
      G*(K*r)^(-ν₀) * (blurCharge/K^3 * (∫ v in closedBall x (32*X*K*r), f v)) := by
  have hs : 0 < K*r := by positivity
  have hm := aim_meas hf r x
  have hh := aim_mem hf r x
  rw [beam_mean hb hs hm hh]
  let M := blurCharge/K^3 * (∫ v in closedBall x (32*X*K*r), f v)
  have hM : 0 ≤ M :=
    mul_nonneg (div_nonneg blur_pos.le (by positivity)) (integral_nonneg hf.nonneg)
  have hi := (ribbon_bound hb pole hs).scale hM
  rw [mul_comm M] at hi
  refine (hi.mono ((ribbon_meas b pole (K*r)).mul
    ((disk_meas hm X).comp arm_cont.norm.measurable))
    (fun σ => mul_nonneg (ribbon_nn _ _ _ _) (disk_nn hf _ _ _ _)) (fun σ => ?_)).le
  by_cases hσ : bend pole σ ∈ Ioc (K*r) (2*(K*r))
  · exact (mul_le_mul_of_nonneg_left (disk_price hf hr hX hK (arm_window hσ) x)
      (ribbon_nn _ _ _ _)).trans_eq (mul_comm _ _)
  simp [ribbon,hσ]

end Frozen
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
