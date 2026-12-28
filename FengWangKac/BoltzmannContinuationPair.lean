import FengWangKac.BoltzmannContinuationMirror

/-! # Reduction of polynomial moment production to one lower energy power -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}

def side (k : ℕ) (γ : ℝ) (f : Velocity → ℝ) (p : Pair) :=
  Relaxation.weight k f p.1 * (speed p ^ (γ+2) * f p.2)

theorem side_nonneg (hf : PositiveDensity f) (k : ℕ) (γ : ℝ) (p : Pair) :
    0 ≤ side k γ f p :=
  mul_nonneg (weight_nonneg hf k p.1)
    (mul_nonneg (Real.rpow_nonneg (speed_nonneg p) _) (hf.pos _).le)

theorem both_eq (k : ℕ) (γ : ℝ) (f : Velocity → ℝ) (p : Pair) :
    both (side k γ f) p =
      product f f p * ((bracket p.1^k + bracket p.2^k) * speed p^(γ+2)) := by
  have he : speed p.swap = speed p := by
    simp only [speed,relative,Prod.fst_swap,Prod.snd_swap]
    exact norm_sub_rev _ _
  rw [both,side,side,he]
  simp only [Relaxation.weight,product,Prod.fst_swap,Prod.snd_swap]
  ring

theorem pair_power (n : ℕ) (p : Pair) (σ : Direction) :
    mirrorSum (pairSum (power (n+2))) p σ ≤
      price n * (bracket p.1^(2*(n+1)) + bracket p.2^(2*(n+1))) * speed p^2 * width p σ := by
  have hw := width_nonneg p σ
  have h (X : ℝ) (hX : X = bracket p.1 ∨ X = bracket p.2) :
      price n * X^(2*(n+1)) * speed p^2 * width p σ ≤
        price n * (bracket p.1^(2*(n+1)) + bracket p.2^(2*(n+1))) * speed p^2 * width p σ := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (price_pos n).le) (sq_nonneg _)) hw
    rcases hX with rfl | rfl
    · exact le_add_of_nonneg_right (pow_nonneg (bracket_pos _).le _)
    exact le_add_of_nonneg_left (pow_nonneg (bracket_pos _).le _)
  rcases le_total (bracket p.2) (bracket p.1) with h₁|h₁
  · exact (large_side ⟨h₁,Or.inl ⟨rfl,rfl⟩⟩ n σ).trans (h _ (Or.inl rfl))
  exact (large_side ⟨h₁,Or.inr ⟨rfl,rfl⟩⟩ n σ).trans (h _ (Or.inr rfl))

def major (b : Angular) (γ : ℝ) (n : ℕ) (f : Velocity → ℝ) (x : Event) :=
  price n * (both (side (2*(n+1)) γ f) x.1 * secondWeight b (cosine x.1 x.2))

theorem pair_estimate (hγ : VerySoft γ) (hf : PositiveDensity f)
    (b : Angular) (n : ℕ) (p : Pair) (σ : Direction) :
    product f f p * (full b γ (p,σ) * mirrorSum (pairSum (power (n+2))) p σ) ≤
      major b γ n f (p,σ) := by
  have he : full b γ (p,σ) = speed p ^ γ * b (cosine p σ) := by
    by_cases hs : speed p = 0
    · have hn : γ ≠ 0 := by linarith only [hγ.2]
      simp [full,isotropic,hs,Real.zero_rpow hn]
    exact full_eq hs b γ σ
  have hh := (product_pos hf p).le
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pair_power n p σ) ((full b γ).nonneg _)) hh).trans ?_
  have hw := width_nonneg p σ
  have hb := b.nonneg (cosine p σ)
  have hk := price_pos n
  have hu := mul_le_mul_of_nonneg_left (cancel_speed γ (speed_nonneg p))
    (show 0 ≤ price n * product f f p * (bracket p.1^(2*(n+1)) + bracket p.2^(2*(n+1))) *
      width p σ * b (cosine p σ) by have := bracket_pos p.1; have := bracket_pos p.2; positivity)
  rw [he,major,both_eq]
  simp only [secondWeight]
  unfold width at *
  linarith only [hu]

end Continuation

end FengWangKac.Boltzmann
