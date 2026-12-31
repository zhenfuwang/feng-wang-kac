import FengWangKac.BoltzmannHSEoPenalty

/-! # A single drift inequality in both concentration alternatives -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

theorem trade (H : Balance γ₀ ν₀ σ k) (h : Cuts K B R U)
    (hb : PowerAngles b β ν₀ (π/2) l D) (ho : Dominates b b' Y)
    (hγ : VerySoft γ) (hf : LogSlice f c C a A L)
    (hm : ∀ w, f w ≤ f v) (hk : Expected volume (Relaxation.weight 2 f) K)
    (hB : Expected volume (fun w => f w^3) B)
    (hP : 0 < P) (hJ : 0 ≤ J)
    (hg : ∀ r, 0 < r → Morrey.mass v r f ≤ P*bracket v^22*J*r^(2+ν₀))
    (he : 2*(f v)^(-k) ≤ π/2) :
    2*softQ b' γ f v ≤ 4*(f v*loss γ f v)*Y +
      drain R l ν₀ * f v * (toll R P * bracket v^22 * J * (f v)^(σ*k)) -
      drain R l ν₀ * f v * ((f v)^(ν₀*k) / bracket v^3) := by
  have hp := hf.density.pos v
  have hx := bracket_pos v
  have hd := drain_pos h.radius hb.lower_pos ν₀
  have hr := toll_pos h.radius hP
  have ha := damping_pos h.radius
  have hs := zero_lt_one.trans_le (Morrey.span_one h.radius)
  have hu : 0 < (f v)^(-k) := by positivity
  by_cases hsmall : 64*R*Morrey.mass v (Morrey.span R*bracket v*(f v)^(-k)) f ≤
      f v*((f v)^(-k))^3
  · have ht := collision ho hb hγ hf hu he
      (show 0 ≤ damping R * f v / bracket v^3 by positivity)
      (fun s hs => Morrey.drift_bound h hγ hs hf.density hf.continuous hm hk hB hu hsmall)
    rw [Balance.outer hp] at ht
    have hh : 0 ≤ drain R l ν₀ * f v * (toll R P * bracket v^22 * J * (f v)^(σ*k)) :=
      by positivity
    unfold drain at hh ⊢
    rw [div_eq_mul_inv] at ht ⊢
    linarith only [hh,ht]
  have ht := (le_of_not_ge hsmall).trans (mul_le_mul_of_nonneg_left
    (hg _ (by positivity)) (mul_nonneg (by norm_num) h.radius.le))
  have hh := expensive H (bracket_ge_one v) hp h.radius hP.le hJ ht
  linarith only [upper ho hb hγ hf hm,mul_le_mul_of_nonneg_left hh (mul_pos hd hp).le]


end FengWangKac.Boltzmann.Continuation.Partial
