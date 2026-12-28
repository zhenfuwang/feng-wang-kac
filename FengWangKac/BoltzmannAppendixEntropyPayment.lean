import FengWangKac.BoltzmannAppendixScoreDamping

/-! # Elementary entropy inequalities for the shifted density ratio -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}
variable {Φ Ψ Φ₁ Φ₂ : RayField} {y y₁ y₂ : RayPoint}
variable {P₁ P₂ P₃ P₄ : Projection} {d₁ d₂ : RayPoint}

def payment (p d : ℝ) := (ell p 1 + p*d^2)/2

theorem payment_nonneg (hp : 0 ≤ α) (d : ℝ) : 0 ≤ payment α d :=
  div_nonneg (add_nonneg (ell_nonneg hp one_pos) (mul_nonneg hp (sq_nonneg d))) zero_le_two

theorem ratio_affine (hp : 0 ≤ α) : α ≤ ell α 1 + 2 := by
  have he := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (x := 1) (by norm_num))
  linarith only [he,ell_young hp one_pos 1]

theorem ratio_small_coefficient (hp : 0 ≤ α) (ht : t ∈ Icc (0:ℝ) (1/8)) :
    t*α ≤ ell α 1/8 + 2*t := by
  have hh := mul_le_mul_of_nonneg_left (ratio_affine hp) ht.1
  linarith only [hh,mul_le_mul_of_nonneg_right ht.2 (ell_nonneg hp one_pos)]

theorem ratio_signed (hp : 0 ≤ α) (ht : |t| ≤ 1) :
    t*(α-1) ≤ ell α 1 + t^2 := by
  linarith only [ell_young hp one_pos t,
    (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le ht)]

theorem ratio_young (hp : 0 ≤ α) (ht : t ∈ Icc (0:ℝ) (1/8)) :
    t*|α-1| ≤ ell α 1/8 + 8*t^2 := by
  have hh : |8*t| ≤ 1 := by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
  rcases le_total 0 (α-1) with ha|ha
  · rw [abs_of_nonneg ha]
    linarith only [ratio_signed hp hh]
  rw [abs_of_nonpos ha]
  linarith only [ratio_signed hp (show |-(8*t)| ≤ 1 by rwa [abs_neg])]

theorem ratio_square (hp : 0 ≤ α) (ht : t^2 ≤ 1/8) (d : ℝ) :
    t*α*d ≤ α*d^2/4 + ell α 1/8 + 2*t^2 := by
  linarith only [ratio_small_coefficient hp (show t^2 ∈ Icc (0:ℝ) (1/8) from ⟨sq_nonneg _,ht⟩),
    mul_nonneg hp (sq_nonneg (2*t-d))]

def surcharge (R p d : ℝ) := 24*R*(R*|p-1| + p*d)

theorem surcharge_bound (hp : 0 ≤ α) (hR : 1 ≤ R) (ha : 0 ≤ a)
    (hs : a*R^2 ≤ 1/1024) (d : ℝ) :
    a * surcharge R α d ≤ payment α d + 10000 * R^4 * a^2 := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hx : 24*a*R^2 ∈ Icc (0:ℝ) (1/8) := ⟨by positivity,by linarith only [hs]⟩
  have hy : 24*a*R ≤ 24*a*R^2 := mul_le_mul_of_nonneg_left
    (le_self_pow₀ hR (by decide)) (by positivity)
  have hz := pow_le_pow_left₀ (by positivity : 0 ≤ 24*a*R) hy 2
  have ht : (24*a*R)^2 ≤ 1/8 := hz.trans ((pow_le_pow_left₀ hx.1 hx.2 2).trans (by norm_num))
  unfold payment surcharge
  linarith only [ratio_young hp hx,ratio_square hp ht d,hz,
    ell_nonneg hp one_pos,mul_nonneg hp (sq_nonneg d),mul_nonneg (sq_nonneg a) (by positivity : 0 ≤ R^4)]

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
