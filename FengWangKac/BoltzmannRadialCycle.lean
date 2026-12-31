import FengWangKac.BoltzmannRadialTax

/-! # A quantitative obstruction to three separated product values -/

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
namespace Radial

open Approximation
variable {seq : ℕ → Velocity → ℝ}
variable {κ θ₁ ℓ α₀ α₁ ζ ζ₀ : ℝ} {σ₁ : ℕ → ℕ}
variable {p₁' p₂' z z' Y M N a₀ b₀ c₀ P₁ P₂ H₁ H₂ u₁ u₂ w₁ w₂ σ₀ ρ₁ δ₁ δ₂ B₁ B₂ A₀ : ℝ}

def toll (ε : ℝ) := (ε/2)^3/3

theorem toll_pos (he : 0 < ε) : 0 < toll ε := by unfold toll; positivity

theorem toll_le (he : 0 < ε) (hu : ε ≤ 1/4) : toll ε ≤ ε/2 := by
  have h := pow_le_of_le_one (by positivity : 0 ≤ ε/2) (by linarith) (by decide : (3:ℕ) ≠ 0)
  unfold toll
  linarith only [h,he]

theorem separated (he : 0 < ε) (ha : 0 < a) (hd : 0 < d) (hc : c ≤ a)
    (hs : d + ε*a ≤ c) : ε/2 ≤ ratio c d := by
  have hp : 0 < c+d := by nlinarith
  rw [ratio,le_div_iff₀ hp]
  have h₁ : c+d ≤ 2*a := by nlinarith
  linarith only [hs,mul_le_mul_of_nonneg_left h₁ he.le]

theorem close (he : 0 < ε) (ha : 0 < a) (hd : 0 < d)
    (hv : z ≤ a+d) (h : ε ≤ ratio a d) (p q : ℝ)
    (hx : tax a d p q < z*ε^2) : |q-p-ratio a d| < ε := by
  have hm : z*ε^2 ≤ mismatch a d := by
    refine (mul_le_mul hv (pow_le_pow_left₀ he.le h 2) (sq_nonneg _)
      (add_pos ha hd).le).trans_eq ?_
    unfold mismatch ratio
    field_simp
  have hc : (a+d)*(q-p-ratio a d)^2 < z*ε^2 :=
    (min_lt_iff.mp hx).resolve_left hm.not_gt
  have hw := lt_of_mul_lt_mul_left
    (hc.trans_le (mul_le_mul_of_nonneg_right hv (sq_nonneg _))) (add_pos ha hd).le
  exact (sq_lt_sq.mp hw).trans_eq (abs_of_pos he)

theorem cycle (he : 0 < ε) (hu : ε ≤ 1/4) (ha : 0 < a) (hd : 0 < d)
    (hc : 0 < c) (hv : a/2 ≤ c) (hs : c+ε*a ≤ a) (ht : d+ε*a ≤ c)
    (p q r : ℝ) :
    a/2*(toll ε)^2 ≤ tax a d p q + tax a c p r + tax c d r q := by
  have hp := toll_pos he
  have hr := toll_le he hu
  have h₁ := separated he ha hc le_rfl hs
  have h₂ := separated he ha hd (by nlinarith : c ≤ a) ht
  have h₃ := separated he ha hd le_rfl (by nlinarith)
  by_contra! hh
  have hn := tax_nn ha hd p q
  have hm := tax_nn ha hc p r
  have hk := tax_nn hc hd r q
  have hg := close hp ha hd (by linarith : a/2 ≤ a+d) (hr.trans h₃) p q (by linarith)
  have hf := close hp ha hc (by linarith : a/2 ≤ a+c) (hr.trans h₁) p r (by linarith)
  have hi := close hp hc hd (by linarith : a/2 ≤ c+d) (hr.trans h₂) r q (by linarith)
  have hb : 3*toll ε ≤ ratio a c*ratio c d*ratio a d := by
    have he' := half_pos he
    exact le_trans (le_of_eq (by unfold toll; ring))
      (mul_le_mul (mul_le_mul h₁ h₂ he'.le (he'.le.trans h₁)) h₃ he'.le
        (mul_nonneg (he'.le.trans h₁) (he'.le.trans h₂)))
  linarith only [hb,relation ha hd hc,(abs_lt.mp hg).2,(abs_lt.mp hf).1,(abs_lt.mp hi).1]

end Radial
end Fisher
end FengWangKac.Boltzmann
