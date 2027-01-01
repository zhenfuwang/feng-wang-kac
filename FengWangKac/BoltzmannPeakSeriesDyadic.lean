import FengWangKac.BoltzmannPeakSeriesClock

/-! # Geometric bounds on the terminal time windows -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace PeakSeries
open Appendix.Regularized LocalMass LocalMass.Interior LocalMass.Kato
open Fisher Fisher.LocalCap
open Higher (basis)
open LogPeak MassTime
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ p q G z₁ z₂ : ℝ} {X₀ : ℕ → Velocity} {V₀ : ℕ → ℝ}

theorem peak_double (hf : Density f) (hk : 0 < κ) (n : ℕ) :
    peak f κ (n+1) ≤ 2^κ*peak f κ n := by
  have hr := MassTime.radius_pos n
  have hs := MassTime.radius_pos (n+1)
  apply ciSup_le
  intro x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (peak_budget hf hk n x) (by positivity))
  unfold pressure
  rw [← integral_const_mul]
  refine integral_mono (cut_int hf hk hs x) ((cut_int hf hk hr x).const_mul _) ?_
  intro v
  let a := max (MassTime.radius (n+1)) ‖v-x‖
  have ha : 0 < a := hs.trans_le (le_max_left _ _)
  have hh : max (MassTime.radius n) ‖v-x‖ ≤ 2*a := by
    exact max_le ((MassTime.twice n).symm.le.trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two))
        ((le_max_right _ _).trans (le_mul_of_one_le_left ha.le (by norm_num)))
  have hi := Real.rpow_le_rpow_of_nonpos (hr.trans_le (le_max_left _ _)) hh
    (neg_nonpos.mpr hk.le)
  rw [Real.mul_rpow zero_le_two ha.le,Real.rpow_neg zero_le_two] at hi
  have he := (inv_mul_le_iff₀ (by positivity : 0 < (2:ℝ)^κ)).mp hi
  simp only [Interior.cut]
  rw [mul_left_comm ((2:ℝ)^κ)]
  exact mul_le_mul_of_nonneg_left he (hf.nonneg v)

theorem level_double (hf : Density f) (hk : 0 < κ) (n : ℕ) :
    level f κ (n+1) ≤ 2^κ*level f κ n := by
  rw [level,level,mul_add,mul_one]
  exact add_le_add (Real.one_le_rpow (by norm_num) hk.le) (peak_double hf hk n)

def window (c ν κ : ℝ) (f : Velocity → ℝ) (n : ℕ) :=
  duration c ν (level f κ n) (MassTime.radius n)

theorem window_pos (hf : Density f) (hk : 0 < κ) (hc : 0 < c) (ν : ℝ) (n : ℕ) :
    0 < window c ν κ f n :=
  duration_pos hc (level_pos hf hk n) (MassTime.radius_pos n) _

theorem window_step (hf : Density f) (hk : 0 < κ) (hc : 0 < c)
    (hu : κ+ν₀ < 3) (n : ℕ) :
    window c ν₀ κ f n ≤ 8*window c ν₀ κ f (n+1) := by
  have hm := level_pos hf hk n
  have hn := level_pos hf hk (n+1)
  have hs := MassTime.radius_pos (n+1)
  have hi : (2:ℝ)^ν₀*2^κ ≤ 8 := by
    rw [← Real.rpow_add (by norm_num)]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show ν₀+κ ≤ 3 by linarith)).trans_eq
      (by norm_num)
  unfold window duration
  rw [← MassTime.twice n,Real.mul_rpow zero_le_two hs.le,← mul_div_assoc,
    div_le_div_iff₀ hm hn]
  refine (mul_le_mul_of_nonneg_left (level_double hf hk n) (by positivity)).trans ?_
  exact (show _ = (2:ℝ)^ν₀*2^κ * (c*(MassTime.radius (n+1))^ν₀*level f κ n) by
    ring).trans_le ((mul_le_mul_of_nonneg_right hi (by positivity)).trans_eq (by ring))

theorem window_limit (hf : Density f) (hk : 0 < κ) (hc : 0 < c) (hν : 0 < ν₀) :
    Tendsto (window c ν₀ κ f) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => c*(MassTime.radius n)^ν₀) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hν.ne',mul_zero] using
      (((Real.continuous_rpow_const hν.le).tendsto _).comp MassTime.radius_limit).const_mul c
  refine squeeze_zero (fun n => (window_pos hf hk hc _ n).le) (fun n => ?_) ht
  exact div_le_self (mul_nonneg hc.le (Real.rpow_nonneg (MassTime.radius_pos n).le _))
    (level_one hf hk n)

end PeakSeries
end FengWangKac.Boltzmann.Continuation.Viscosity
