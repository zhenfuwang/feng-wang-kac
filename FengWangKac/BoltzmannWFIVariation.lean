import FengWangKac.BoltzmannWFIChord

/-! # Quantitative change of the weights and of the directional transport -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace Weighted

theorem weights_change (hc : center q₀ = center p) (hr : speed q₀ = speed p)
    (he : energy q₀ = energy p) :
    |bias q₀| ≤ price p ∧
    |bias p - bias q₀| ≤ price p * chord p q₀ ∧
    |averageW p - averageW q₀| ≤ price p * chord p q₀ := by
  have hsize : pairSize q₀ = pairSize p := by rw [pairSize,he,pairSize]
  have hh := contrast_change hc hr
  have h₁ : |contrast p + contrast q₀| ≤ 2 * pairSize p := by
    have hi := (abs_add_le (contrast p) (contrast q₀)).trans
      (add_le_add (contrast_abs p) (contrast_abs q₀))
    rwa [hsize,← two_mul] at hi
  have h₂ : |2+energy p| ≤ 2*pairSize p := by
    have : 0 ≤ energy p := by unfold energy; positivity
    rw [abs_of_pos (by positivity),pairSize]
    linarith
  have h₃ : 0 ≤ price p * chord p q₀ := mul_nonneg (price_nonneg _) (norm_nonneg _)
  refine ⟨(bias_bound q₀).trans_eq (by rw [price,hr,hsize,price]),?_,?_⟩
  · rw [bias_eq,bias_eq,he,← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    unfold price
    linarith only [mul_le_mul h₂ hh (abs_nonneg _) ((abs_nonneg _).trans h₂)]
  rw [averageW_eq,averageW_eq,he,← sub_div,add_sub_add_left_eq_sub,sq_sub_sq,abs_div,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<4)]
  unfold price at *
  linarith only [mul_le_mul h₁ hh (abs_nonneg _) ((abs_nonneg _).trans h₁),h₃]

theorem carry_change (e d : Direction) (v : Velocity) :
    ‖carry e d v - v‖ ≤ 3 * ‖(e:Velocity) - (d:Velocity)‖ * ‖v‖ := by
  have hd : |dot e d - 1| ≤ ‖(e:Velocity)-(d:Velocity)‖ := by
    have h := abs_real_inner_le_norm (e:Velocity) ((d:Velocity)-(e:Velocity))
    rwa [inner_sub_right,real_inner_self_eq_norm_sq,unit_norm,one_pow,one_mul,norm_sub_rev] at h
  have he : carry e d v - v = (dot e d - 1) • v +
      ⟪v,(e:Velocity)⟫_ℝ • ((d:Velocity)-(e:Velocity)) +
      ⟪v,(e:Velocity)-(d:Velocity)⟫_ℝ • (e:Velocity) := by
    rw [carry,inner_sub_right,sub_smul,one_smul,smul_sub,sub_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_smul,Real.norm_eq_abs,unit_norm,mul_one]
  rw [norm_sub_rev (d:Velocity)]
  have hv := abs_real_inner_le_norm v (e:Velocity)
  rw [unit_norm,mul_one] at hv
  linarith only [mul_le_mul_of_nonneg_right hd (norm_nonneg v),
    mul_le_mul_of_nonneg_right hv (norm_nonneg ((e:Velocity)-(d:Velocity))),
    abs_real_inner_le_norm v ((e:Velocity)-(d:Velocity))]

end Weighted
end Fisher
end FengWangKac.Boltzmann
