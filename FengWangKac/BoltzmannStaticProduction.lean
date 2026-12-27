import FengWangKac.BoltzmannStaticFlux
import FengWangKac.BoltzmannTiltSum

/-! # Summing the logarithmic gains and subtracting the projection -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Packets.Static
open JointEntropyPair Sharp Sharp.Rosenthal Sums Matching

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ l D c C a A L B K M R α r s t d δ ε : ℝ}
variable {f g : Velocity → ℝ} {μ : Measure Velocity} {H P Q : Set Velocity}
variable {V : Configuration n} {S U : Set (Configuration n)} {F G : Configuration n → ℝ}
variable {p : Pair} {E : Set Pair} {J : Pair → ℝ} {σ : Direction} {x : Attempt n}

theorem normalized_pair_lower (hn : 2 ≤ n) {P : Fin n → Fin n → ℝ}
    (hx : ∀ i j, i ≠ j → d ≤ s*P i j) :
    d/2 ≤ s * (normalization n * pairs P) := by
  have hp : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (0:ℝ) < n := by linarith
  have h₂ : (0:ℝ) < n-1 := by linarith
  rw [mul_left_comm,pairs_mul]
  refine le_trans (b := normalization n * pairs (fun _ _ : Fin n => d)) ?_
    (mul_le_mul_of_nonneg_left (pairs_mono fun i j hij => hx i j hij.ne)
      (normalization_pos hn).le)
  have he := pairs_mul (fun _ _ : Fin n => 1) d
  simp only [mul_one,Tilt.pairs_one] at he
  rw [← he,normalization]
  exact le_of_eq (by field_simp)

theorem TiltLaw.log_lower (h : TiltLaw (tailLevel C a) H f n)
    (hf : PositiveDensity f) (hg : GaussianDatum f C a) (hw : W.pair.Bounded L)
    (hh : MeasurableSet H) (hp : MeasurableSet P) (hq : MeasurableSet Q)
    (hr : Remote H E) (hs : Matching.Symmetric E)
    (hc : Creates W H P Q E R r) (hij : i ≠ j) :
    let μ := velocityLaw f
    (μ.real P * μ.real Q - error n (μ.real H)) * (r * log 2) -
      error n (μ.real H) * (L * (2 * log 2)) ≤
      mass (tailLevel C a) H f n *
        logPair W (density (tailLevel C a) H f) (tensorDensity f) i j := by
  haveI := velocityLaw_prob hf
  have hl := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  refine le_trans (sub_le_sub ?_ ?_) (h.log_events hf hw hh hp hq hr hs hc hij)
  · exact mul_le_mul_of_nonneg_right (inputs_prob hf hg hh hp hq hij)
      (mul_nonneg hc.positive hl)
  exact mul_le_mul_of_nonneg_right ((two_prob hh _).trans
    (le_add_of_nonneg_left (exp_pos _).le))
    (mul_nonneg hw.nonneg (mul_nonneg (by norm_num) hl))

def penalty (r L : ℝ) := (r+2*L)*log 2/2 + L

theorem penalty_nonneg (hr : 0 ≤ r) (hL : 0 ≤ L) : 0 ≤ penalty r L := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold penalty
  positivity

theorem TiltLaw.production_lower (h : TiltLaw (tailLevel C a) H f n) (hn : 2 ≤ n)
    (hf : PositiveDensity f) (hg : GaussianDatum f C a) (hw : W.pair.Bounded L)
    (hh : MeasurableSet H) (hp : MeasurableSet P) (hq : MeasurableSet Q)
    (hr : Remote H E) (hs : Matching.Symmetric E)
    (hc : Creates W H P Q E R r) (k : Fin n) :
    let μ := velocityLaw f
    μ.real P * μ.real Q * (r*log 2)/2 - error n (μ.real H) * penalty r L ≤
      mass (tailLevel C a) H f n * production W (density (tailLevel C a) H f) f k := by
  have he := normalized_pair_lower hn (fun _ _ hij =>
    h.log_lower hf hg hw hh hp hq hr hs hc hij)
  rw [production,mul_sub]
  refine le_trans (le_of_eq ?_) (sub_le_sub he (h.marginal hh hf hg hw k))
  unfold penalty
  ring

end Packets.Static

end FengWangKac.Boltzmann
