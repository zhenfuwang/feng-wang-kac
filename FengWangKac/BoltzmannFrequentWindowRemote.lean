import FengWangKac.BoltzmannFrequentWindowFirst

/-! # Exclude arbitrarily remote concentration at the first failed stage -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace FrequentWindow
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap
open Comparison hiding remainder
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial hiding frequency
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open LossWindow CriticalWindow
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ : ℝ}
open MixedWindow
variable {X₀ X₂ Y₂ M₁ M₂ D₃ N₂ N₃ a₄ b₂ : ℝ} {b₃ : ℕ} {F₂ : ℕ → ℝ}

theorem remote_small (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hε : 0 < ε) (hη : 0 < η) (Q : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ U ≥ M^ε, ∀ t,
      CriticalWindow.exterior u M U t ≤ η*M^(1-Q) := by
  obtain ⟨R,hr,hR⟩ := exists_gt (max 0 ((Q-3)/ε)) |>.imp fun R h => max_lt_iff.mp h
  obtain ⟨n,hn⟩ := exists_nat_gt R
  obtain ⟨B,hB,hb'⟩ := UniformScore.cubic n hl hb
  have hh := (div_lt_iff₀ hε).mp hR
  have he := BalanceTail.powers (show ε*(-R)+(-2) < 1-Q by linarith) hη B
  filter_upwards [he,eventually_ge_atTop 1] with M hm hM
  have h₀ := one_pos.trans_le hM
  intro U hu t
  have hU := (Real.one_le_rpow hM hε.le).trans hu
  have ht := le_max_left (0:ℝ) t
  have hs := remote (P := R/3) (hl.density _ ht) h₀ hU
    (by linarith only [hn]) (hb' _ ht)
  rw [show 3*(R/3) = R by ring] at hs
  rw [Real.rpow_add h₀,Real.rpow_mul h₀.le,← mul_assoc] at hm
  have h₃ := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < M^ε) hu (neg_nonpos.mpr hr.le)
  exact hs.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ hB.le)
    (by positivity)).trans hm.le)

theorem range (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hr : ∀ y ≥ 0, Ready (u y) γ R)
    (ha : 0 < BalanceTail.exponent γ Q) (hk : Prices γ Q (Fisher.information f) K)
    (h : Choice b ν₀ l R (8*K) P Q L δ)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3) (hq : 3 ≤ Q) (hG : 0 < G₀)
    (hd : 0 < d) (hq' : Q-3 < d*(Q-P)) :
    ∀ᶠ M : ℝ in atTop, ∀ N > (0:ℝ), ∀ X ≥ (1:ℝ), X = G₀*N^(Q-3) →
      ∀ T, 0 ≤ T-span b γ Q K/frequency γ Q X M →
      First u γ Q X K T (lagFactor b γ Q K) M → M < N^d := by
  obtain ⟨ε,hε,he'⟩ := CriticalWindow.large hq hd hq' hG h.positive hP
  obtain ⟨hη,ht⟩ := factors b ha hk.positive
  filter_upwards [he',remote_small hl hb hε hη Q,eventually_ge_atTop 1] with M hm hs hM
  intro N hn X hx hh T h₀ hf
  by_contra! hN
  have h₁ := MixedWindow.fraction hl hb hr ha hk h hP he hx hM rfl rfl rfl h₀ hf.1
  have hv := hm N hn hN
  rw [← hh] at hv
  have h₂ := one_pos.trans_le hM
  have hz : activeTimes (CriticalWindow.exterior u M (CriticalWindow.speed δ (X*M^(P-Q)) P))
      (T-span b γ Q K/frequency γ Q X M) T (densityFactor b γ Q K*(X*M^(1-Q))) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro t ⟨_,h₃⟩
    exact (not_lt_of_ge ((hs _ hv t).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (by positivity) hx) hη.le))) h₃
  rw [hz,measureReal_empty,mul_zero] at h₁
  exact ht.not_ge h₁.le

end FrequentWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
