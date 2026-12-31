import FengWangKac.BoltzmannLocalPartScore

/-! # From the logarithmic gradient to the normalized gain on the diagonal -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.LocalPart
open JointEntropyPair Sharp Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal Restart Dissipative
open Finset Screen Separation
variable {q₀ : Velocity → ℝ}
variable {K₁ : Pair → ℝ}
variable {K₀ : Pair → ℝ} {e₀ : ℕ → ℝ → ℝ}
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}
variable {z y₀ z₀' x₀' : State n} {W' : Rate} {i₀ : ℕ}
variable {ℓ : Filter ι} [ℓ.IsCountablyGenerated] {U₀ : ι → State n}
variable {D₀ H : Event → ℝ} {G₀ : Pair → ℝ} {e : Event} {Y₀ : Attempt n}

theorem abs_exp_one (h : |t| ≤ s) : |exp t - 1| ≤ exp s * |t| := by
  rcases le_total t 0 with ht|ht
  · have hx := exp_le_one_iff.mpr ht
    rw [abs_of_nonpos (sub_nonpos.mpr hx),abs_of_nonpos ht]
    have hs := one_le_exp (le_trans (abs_nonneg _) h)
    linarith only [add_one_le_exp t,mul_le_mul_of_nonneg_right hs (neg_nonneg.mpr ht)]
  rw [abs_of_nonneg (sub_nonneg.mpr (one_le_exp ht)),abs_of_nonneg ht]
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (-t)) (exp_pos t).le
  rw [← exp_add,add_neg_cancel,exp_zero] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    ((le_abs_self t).trans h)) ht]

def gainScale (r α K : ℝ) := exp (K * 2^(α-1) * r^α * π) * (K * 2^(α-1))

theorem Modulus.ratio (he : Modulus g r α K) (hg : PositiveDensity g)
    (hα : 1 ≤ α) : Ratio g r α (gainScale r α K) := by
  have hK := he.nonneg
  refine ⟨by unfold gainScale; positivity,?_⟩
  intro p hp σ
  have ha := he.log_change hg hα hp σ
  have hr := (speed_nonneg p).trans hp
  have ht : |logIncrement g p σ| ≤ K * 2^(α-1) * r^α * π :=
    ha.trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (speed_nonneg _) hp (zero_le_one.trans hα)) (by positivity))
      (arccos_le_pi _) (arccos_nonneg _) (by positivity))
  have hh := (abs_exp_one ht).trans (mul_le_mul_of_nonneg_left ha (exp_pos _).le)
  rw [logIncrement,exp_log (gainRatio_pos hg _)] at hh
  exact hh.trans_eq (by unfold gainScale; ring)

theorem Modulus.control (he : Modulus g r α K) (hg : PositiveDensity g)
    (hb : PowerAngles b β ν₀ θ l D) (hu : ν₀ < 1) (hγ : γ = -2*α) (hα : 1 ≤ α)
    (hr : r < 1) (hm : ∀ v, g v ≤ M) (hR : 0 < R)
    (h₁ : R⁻¹ * (gainScale r α K * angleMoment b 1) ≤ 1/4)
    (h₂ : R⁻¹ * (gainScale r α K ^2 * angleMoment b 2) ≤ 1/(4*volumePrice M))
    (h₃ : (R⁻¹ * (gainScale r α K * angleMoment b 1))^2 * M * radialMass α ≤
      1/(16*volumePrice M)) :
    Control (full b γ) g r α M (gainScale r α K * angleMoment b 1)
      (gainScale r α K ^2 * angleMoment b 2) R :=
  (he.ratio hg hα).control hg hb hu hγ hr hm hR h₁ h₂ h₃

end Continuation.Fluctuation.LocalPart
end FengWangKac.Boltzmann
