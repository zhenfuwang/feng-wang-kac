import FengWangKac.BoltzmannScorePowerGrowth
import FengWangKac.BoltzmannScorePowerLocal

/-! # Average the score comparison on the outer half of an arc -/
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

def factor (k : ℕ) (ν₀ : ℝ) (f : Velocity → ℝ) (x : Velocity) :=
  bracket x^k * f x * magnitude f x ^ ν₀

theorem factor_nn (hf : PositiveDensity f) (k : ℕ) (ν₀ : ℝ) (x : Velocity) :
    0 ≤ factor k ν₀ f x := by
  have := hf.pos x
  have := bracket_pos x
  unfold factor magnitude
  positivity

theorem target_factor (k : ℕ) (ν₀ : ℝ) (f : Velocity → ℝ) (x : Velocity) :
    target k ν₀ f x = factor k ν₀ f x * magnitude f x ^ 2 := by
  unfold target factor
  ring

theorem sample (hf : PositiveDensity f) (hn : 0 ≤ ν₀) (hu : ν₀ ≤ 1)
    (hJ : ‖partner x J‖ ≤ 4) (hr : 0 < r) (hs : s ∈ Ioc (r/2) r)
    (hc : r * bracket x ≤ 1/32) (hz : 0 < magnitude f x)
    (he : T = r * magnitude f x)
    (h : f x ≤ exp (-(T/32)) * f (x+kick s J)) (k : ℕ) :
    target k ν₀ f x ≤ 4 * factor k ν₀ f x * defect f x s J +
      r * rebate k T * received k ν₀ T f x s J := by
  by_cases hy : magnitude f x ≤ 2 * magnitude f (x+kick s J) ∧
      magnitude f (x+kick s J) ≤ 2 * magnitude f x
  · exact le_add_of_nonneg_of_le (mul_nonneg
      (mul_nonneg (by norm_num) (factor_nn hf _ _ _)) (sq_nonneg _))
      (compare hf hn hu hJ hr hs hc hz he hy.1 hy.2 h k)
  have hT : 0 < T := he.symm ▸ mul_pos hr hz
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (mul_pos hr (rebate_pos _ _)).le
    (received_nn hf hT _ _ _ _ _))
  rw [target_factor]
  exact (mul_le_mul_of_nonneg_left (separated hy) (factor_nn hf _ _ _)).trans (le_of_eq (by ring))

def response (k : ℕ) (ν₀ T : ℝ) (f : Velocity → ℝ) (x : Velocity) (r : ℝ) (J : Spin) :=
  ∫ s in Ioc (r/2) r, received k ν₀ T f x s J

theorem response_nn (hf : PositiveDensity f) (hT : 0 < T)
    (k : ℕ) (ν₀ : ℝ) (x : Velocity) (r : ℝ) (J : Spin) :
    0 ≤ response k ν₀ T f x r J :=
  integral_nonneg fun _ => received_nn hf hT _ _ _ _ _

theorem on_half {o : ℝ → ℝ} (hr : 0 < r) (ho : IntegrableOn o (Ioc 0 r)) (hn : ∀ s, 0 ≤ o s)
    (hi : IntegrableOn ψ (Ioc (r/2) r)) (hm : 0 ≤ M)
    (he : ∀ s ∈ Ioc (r/2) r, K ≤ M * o s + B * ψ s) :
    r * K ≤ 2*M*(∫ s in Ioc 0 r, o s) + 2*B*(∫ s in Ioc (r/2) r, ψ s) := by
  have hs := Ioc_subset_Ioc_left (b := r) (half_pos hr).le
  have hk : IntegrableOn (fun _ => K) (Ioc (r/2) r) := integrableOn_const measure_Ioc_lt_top.ne
  have hl : IntegrableOn (fun t => M * o t + B * ψ t) (Ioc (r/2) r) :=
    ((ho.mono_set hs).const_mul M).add (hi.const_mul B)
  have h := setIntegral_mono_on hk hl measurableSet_Ioc he
  rw [setIntegral_const,Real.volume_real_Ioc_of_le (half_le_self hr.le),smul_eq_mul,
    integral_add ((ho.mono_set hs).const_mul M) (hi.const_mul B),
    integral_const_mul,integral_const_mul] at h
  have hl' : (∫ t in Ioc (r/2) r, o t) ≤ ∫ t in Ioc 0 r, o t :=
    setIntegral_mono_set ho (ae_of_all _ hn) (Eventually.of_forall hs)
  linarith only [h,mul_le_mul_of_nonneg_left hl' hm]

theorem arc_bound (hf : LogSlice f c C a A L) (hn : 0 ≤ ν₀) (hu : ν₀ ≤ 1)
    (hJ : ‖partner x J‖ ≤ 4) (hr : 0 < r) (hc : r * bracket x ≤ 1/32)
    (hz : 0 < magnitude f x) (he : T = r * magnitude f x)
    (ht : magnitude f x ≤ ⟪logGradient f x,spinTangent J⟫_ℝ) (k : ℕ) :
    target k ν₀ f x ≤ 1024 * (factor (k+2) ν₀ f x / r * bill f x r J) +
      2 * rebate k T * response k ν₀ T f x r J := by
  have hT : 0 < T := he.symm ▸ mul_pos hr hz
  have hq := factor_nn hf.density k ν₀ x
  have he' : factor (k+2) ν₀ f x = bracket x ^ 2 * factor k ν₀ f x := by
    unfold factor
    rw [pow_add]
    ring
  apply (mul_le_mul_iff_left₀ hr).mp
  rw [he',add_mul,mul_assoc (1024:ℝ),mul_right_comm (_ / r),div_mul_cancel₀ _ hr.ne']
  rcases growth hf hJ hr hc hz ht with h|h
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) (rebate_pos _ _).le) (response_nn hf.density hT _ _ _ _ _)) hr.le)
    rw [target_factor]
    linarith only [mul_le_mul_of_nonneg_right h hq]
  have h₁ := on_half hr (bill_int hf x r J) (fun _ => sq_nonneg _)
    (received_on_arc hf hn hT k x J (r/2) r) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hq)
    (B := r * rebate k T) (K := target k ν₀ f x) (fun s hs =>
      sample hf.density hn hu hJ hr hs hc hz he (by rw [he]; exact h s hs) k)
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (bracket_ge_one x) 2
  have hl : 8 ≤ 1024 * bracket x ^ 2 := by linarith
  change r * target k ν₀ f x ≤ 2*(4*factor k ν₀ f x)*bill f x r J +
    2*(r*rebate k T)*response k ν₀ T f x r J at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_right hl
    (mul_nonneg hq (bill_nn f x r J))]

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
