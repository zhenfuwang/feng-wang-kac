import FengWangKac.BoltzmannHSLmScheme

/-! # Uniform L¹ time modulus for the approximating trajectories -/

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



open Appendix.ClassicalUpgrade
open Fisher.Temporal (cost kernel)

theorem Adds.first (h : Adds b b₁ b' ε) (hε : 0 ≤ ε) (hb : FirstMoment b)
    (hc : FirstMoment b₁) :
    moment b' = moment b + ε * moment b₁ := by
  rw [moment,h.angle hε,integral_add_measure hb.first
    (hc.first.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
    ENNReal.toReal_ofReal hε,smul_eq_mul]
  rfl

theorem radial_mono (hγ : VerySoft γ) (hα : VerySoft α) (he : γ ≤ α) :
    (∫ z, localPower α z) ≤ ∫ z, localPower γ z := by
  refine integral_mono hα.localPower_integrable hγ.localPower_integrable ?_
  intro z
  unfold localPower
  by_cases hz : ‖z‖ ∈ Iio (1:ℝ)
  · rw [indicator_of_mem hz,indicator_of_mem hz]
    rcases (norm_nonneg z).eq_or_lt with hx|hx
    · rw [← hx,Real.zero_rpow (by linarith only [hα.2] : α ≠ 0),
        Real.zero_rpow (by linarith only [hγ.2] : γ ≠ 0)]
    exact Real.rpow_le_rpow_of_exponent_ge hx (le_of_lt hz) he
  rw [indicator_of_notMem hz,indicator_of_notMem hz]

theorem cost_mono (hγ : VerySoft γ) (hα : VerySoft α) (he : γ ≤ α)
    (hI : 0 ≤ I) (B : ℝ) : cost α B I ≤ cost γ B I := by
  have hv {v : ℝ} (h : VerySoft v) : VerySoft ((v-3)/2) :=
    ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have hc := radial_mono (hv hγ) (hv hα) (by linarith only [he])
  unfold Fisher.Temporal.cost Fisher.Temporal.kernel Relaxation.radialCost
  exact mul_le_mul_of_nonneg_right (by linarith only [hc]) (by positivity)

namespace Scheme

variable (S : Scheme b γ f)

def modulus :=
  1 + 2*|cost γ (Fisher.cubicCap f) (Fisher.information f)| *
    (moment b + moment S.extra)

theorem modulus_pos : 0 < S.modulus := by
  have h := S.base.nonneg
  have k := S.first.nonneg
  unfold modulus
  positivity

theorem bound (n : ℕ) : Fisher.Temporal.bound (S.law n) (exponent γ n) f ≤ S.modulus := by
  have hi : 0 ≤ Fisher.information f :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  have hk := (cost_mono S.soft (S.kinetic n) (exponent_range S.below n).1.le hi
    (Fisher.cubicCap f)).trans (le_abs_self _)
  have hn := (S.first_law n).nonneg
  have hm : moment (S.law n) ≤ moment b + moment S.extra := by
    rw [(S.adds n).first (S.range n).1.le S.base S.first]
    exact add_le_add le_rfl (mul_le_of_le_one_left S.first.nonneg (S.range n).2)
  unfold Fisher.Temporal.bound Fisher.Temporal.price modulus
  linarith only [mul_le_mul hk hm hn (abs_nonneg _)]

theorem lipschitz (n : ℕ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    velocityL1 (S.path n s) (S.path n t) ≤ S.modulus * |s-t| := by
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n (max s t) (hs.trans (le_max_left s t))
  obtain ⟨_,_,_,_,hp,hν⟩ := S.angular n
  have he := Fisher.Temporal.lipschitz hu hp hν (S.kinetic n) (S.gap n) (square γ n)
    ⟨hs,le_max_left _ _⟩ ⟨ht,le_max_right _ _⟩
  rw [S.initial] at he
  exact he.trans (mul_le_mul_of_nonneg_right (S.bound n) (abs_nonneg _))

end Scheme

end Continuation.Viscosity
end FengWangKac.Boltzmann
