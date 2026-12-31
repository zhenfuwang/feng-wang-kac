import FengWangKac.BoltzmannHSLmGlobal
import FengWangKac.BoltzmannHSLlEntropy

/-! # Uniform integrability of velocity entropy, including vacuum limits -/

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



def veil (v : Velocity) := exp (-1 * ‖v‖ ^ 2)

theorem veil_int : Integrable veil := gaussian_integrable_velocity one_pos

theorem entropy_price (hε : 0 < ε) (hx : 0 ≤ x) (v : Velocity) :
    |log x * x| ≤ (1+1/ε) * (x + veil v) +
      ε * (x^3 + bracket v^4 * x) := by
  have hv : 0 < veil v := exp_pos _
  have hq := bracket_pos v
  rcases hx.eq_or_lt with h|h
  · rw [← h,mul_zero,abs_zero]
    positivity
  have hl : -log x * x ≤ ‖v‖^2 * x + veil v := by
    have hi := (le_div_iff₀ h).mp (show log (veil v / x) ≤ veil v / x from
      (Real.log_le_sub_one_of_pos (div_pos hv h)).trans (sub_le_self _ zero_le_one))
    rw [log_div hv.ne' h.ne',veil,log_exp] at hi
    unfold veil
    linarith only [hi]
  have hj := scaled_young hε (bracket v^2)
  rw [abs_of_nonneg (sq_nonneg _),← pow_mul,bracket_sq] at hj
  have hk := scaled_young hε x
  rw [abs_of_pos h] at hk
  have hc : 0 ≤ (1+1/ε)*veil v := by positivity
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [hl,mul_le_mul_of_nonneg_right hj hx,
      show 0 ≤ ε*x^3 by positivity,show 0 ≤ 1/ε * veil v by positivity,hx]
  linarith only [mul_le_mul_of_nonneg_right
    ((Real.log_le_sub_one_of_pos h).trans (sub_le_self _ zero_le_one)) hx,
    mul_le_mul_of_nonneg_right hk hx,hx,hc,show 0 ≤ ε*bracket v^4*x by positivity]

theorem entropy_continuous (x : ℝ) : ContinuousAt (fun y => log y*y) x := by
  simpa only [mul_comm (log _) _] using Real.continuous_mul_log.continuousAt (x := x)

theorem entropy_limit (hs : ∀ n, ∃ c C a A L, LogSlice (seq n) c C a A L)
    (hf : Density f) (ht : ∀ᵐ v ∂volume, Tendsto (fun n => seq n v) atTop (𝓝 (f v)))
    (hb : ∀ n, Expected volume (fun v => seq n v ^ 3) B)
    (hm : ∀ n, Expected volume (Relaxation.weight 4 (seq n)) M) :
    Integrable (fun v => log (f v)*f v) ∧
      Tendsto (fun n => boltzmannEntropy (seq n)) atTop (𝓝 (boltzmannEntropy f)) := by
  have hp (n) : PositiveDensity (seq n) := by
    obtain ⟨_,_,_,_,_,h⟩ := hs n
    exact h.density
  suffices h : Transfer volume (fun n v => seq n v + veil v)
      (fun n v => seq n v ^ 3 + bracket v^4 * seq n v)
      (fun n v => log (seq n v)*seq n v)
      (fun v => f v + veil v) (fun v => f v ^ 3 + bracket v^4 * f v)
      (fun v => log (f v)*f v)
      (1 + ∫ v, veil v) (B+M) from ⟨h.integrable,h.integral_limit⟩
  refine ⟨fun n => (hp n).integrable.add'' veil_int,?_,fun n => (hb n).add (hm n),?_,?_,
    fun ε hε => ⟨_,fun n v => entropy_price hε ((hp n).pos v).le v⟩,?_,
    hf.integrable.add'' veil_int,?_⟩
  · intro n
    rw [integral_add (hp n).integrable veil_int,(hp n).mass]
  · intro n v
    have hv := (hp n).pos v
    positivity
  · intro n
    obtain ⟨_,_,_,_,_,h⟩ := hs n
    exact entropy_integrable h
  · filter_upwards [ht] with v hv
    exact ⟨hv.add_const _,(hv.pow 3).add (hv.const_mul _),(entropy_continuous _).tendsto.comp hv⟩
  rw [integral_add hf.integrable veil_int,hf.mass]

end Continuation.Viscosity
end FengWangKac.Boltzmann
