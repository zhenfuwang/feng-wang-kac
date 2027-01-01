import FengWangKac.BoltzmannScorePowerArc

/-! # Rapid density growth or a large score increment on a short collision arc -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScorePower
open Appendix.ClassicalUpgrade hiding sample
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x y z ξ ζ h : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i j k : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ : ℝ}
variable {J J' : Spin} {V W : Frame} {e e' σ : Direction}
variable {F : Spin → ℝ} {ψ : ℝ → ℝ} {P₀ : ℝ → Spin → ℝ}
open LocalMass.Interior.Bootstrap.Flow

def bill (f : Velocity → ℝ) (x : Velocity) (r : ℝ) (J : Spin) :=
  ∫ s in Ioc 0 r, defect f x s J

theorem bill_int (hf : LogSlice f c C a A L) (x : Velocity) (r : ℝ) (J : Spin) :
    IntegrableOn (fun s => defect f x s J) (Ioc 0 r) :=
  ((defect_cont hf x).comp (continuous_id.prodMk continuous_const)).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self

theorem bill_nn (f : Velocity → ℝ) (x : Velocity) (r : ℝ) (J : Spin) : 0 ≤ bill f x r J :=
  integral_nonneg fun _ => sq_nonneg _

theorem along_cont (hf : LogSlice f c C a A L) (x : Velocity) (J : Spin) :
    Continuous (along f x J) := by
  unfold along
  exact ((logGradient_cont hf).comp
    (continuous_const.add (continuous_kick continuous_id continuous_const))).inner
    (continuous_const.smul (continuous_spoke continuous_const
      (continuous_id.add continuous_const)))

theorem arc_deriv (hf : LogSlice f c C a A L) (x : Velocity) (J : Spin) (t : ℝ) :
    HasDerivAt (fun s => logDensity f (x+kick s J)) (along f x J t) t :=
  log_deriv hf ((kick_derivative J t).const_add x)

theorem arc_ftc (hf : LogSlice f c C a A L) (x : Velocity) (J : Spin) (hs : 0 ≤ s) :
    (∫ t in Ioc 0 s, along f x J t) = logDensity f (x+kick s J) - logDensity f x := by
  have ha := along_cont hf x J
  have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => logDensity f (x+kick t J)) (f' := along f x J)
    (fun t _ => arc_deriv hf x J t)
    (ha.intervalIntegrable 0 s)
  dsimp only at h₁
  rw [intervalIntegral.integral_of_le hs,show kick 0 J = 0 by simp [kick],add_zero] at h₁
  exact h₁

theorem scalar_integral {o : ℝ → ℝ} (hs : 0 ≤ s)
    (ho : IntegrableOn o (Ioc 0 s)) (hi : IntegrableOn ψ (Ioc 0 s))
    (he : ∀ t ∈ Ioc 0 s, K ≤ M * o t + B * ψ t) :
    s * K ≤ M * (∫ t in Ioc 0 s, o t) + B * (∫ t in Ioc 0 s, ψ t) := by
  have hk : IntegrableOn (fun _ => K) (Ioc 0 s) := integrableOn_const measure_Ioc_lt_top.ne
  have hl : IntegrableOn (fun t => M * o t + B * ψ t) (Ioc 0 s) :=
    (ho.const_mul M).add (hi.const_mul B)
  have h := setIntegral_mono_on hk hl measurableSet_Ioc he
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hs,sub_zero,smul_eq_mul,
    integral_add (ho.const_mul M) (hi.const_mul B),integral_const_mul,integral_const_mul] at h
  exact h

theorem integrated (hf : LogSlice f c C a A L) (hJ : ‖partner x J‖ ≤ 4)
    (hs : 0 ≤ s) (h : s * bracket x ≤ 1/32)
    (ht : magnitude f x ≤ ⟪logGradient f x,spinTangent J⟫_ℝ) :
    s * (magnitude f x^2/8) ≤
      magnitude f x * (logDensity f (x+kick s J) - logDensity f x) +
        32*bracket x^2 * bill f x s J := by
  have ha := along_cont hf x J
  have h₁ := arc_ftc hf x J hs
  have hi : IntegrableOn (along f x J) (Ioc 0 s) :=
    ha.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← h₁,bill]
  exact scalar_integral hs hi (bill_int hf x s J) fun t ht' =>
    forward hJ ht'.1.le ((mul_le_mul_of_nonneg_right ht'.2 (bracket_pos x).le).trans h) ht

theorem growth (hf : LogSlice f c C a A L) (hJ : ‖partner x J‖ ≤ 4)
    (hr : 0 < r) (h : r * bracket x ≤ 1/32) (hz : 0 < magnitude f x)
    (ht : magnitude f x ≤ ⟪logGradient f x,spinTangent J⟫_ℝ) :
    r * magnitude f x^2 ≤ 1024 * bracket x^2 * bill f x r J ∨
    ∀ s ∈ Ioc (r/2) r, f x ≤ exp (-(r*magnitude f x/32)) * f (x+kick s J) := by
  by_cases he : r * magnitude f x^2 ≤ 1024 * bracket x^2 * bill f x r J
  · exact Or.inl he
  right
  intro s hs
  have hs' := (half_pos hr).trans hs.1
  have ha := integrated hf hJ hs'.le
    ((mul_le_mul_of_nonneg_right hs.2 (bracket_pos x).le).trans h) ht
  have hb : bill f x s J ≤ bill f x r J :=
    setIntegral_mono_set (bill_int hf x r J) (ae_of_all _ fun _ => sq_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc_right hs.2))
  have hd : logDensity f x ≤ -(r*magnitude f x/32) + logDensity f (x+kick s J) := by
    apply (mul_le_mul_iff_right₀ hz).mp
    linarith only [ha,not_le.mp he,mul_le_mul_of_nonneg_right hs.1.le
      (sq_nonneg (magnitude f x)),mul_le_mul_of_nonneg_left hb (sq_nonneg (bracket x))]
  have hh := Real.exp_le_exp.mpr hd
  rw [Real.exp_add,logDensity,logDensity,Real.exp_log (hf.density.pos _),
    Real.exp_log (hf.density.pos _)] at hh
  exact hh

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
