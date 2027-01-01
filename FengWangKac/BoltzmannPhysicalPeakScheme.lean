import FengWangKac.BoltzmannPhysicalPeakTransfer

/-! # A common drift bound on compact regular intervals -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak.Physical
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}
open Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {Z₀ Z₁ : ℝ → ℝ} {E₀ : Set ℝ} {a₀ a₁ a₂ d₁ V₀ A₀ : ℝ}
variable {ξ : Velocity} {m₁ : ℕ}

def Bound (S : Scheme b γ f) (n : ℕ) (t p q X : ℝ) :=
  ∀ v, (∀ w, S.path n t w ≤ S.path n t v) →
    softQ (S.law n) (Viscosity.exponent γ n) (S.path n t) v ≤
      X*(S.path n t v)^(1+p) - (S.path n t v)^(1+q)

theorem approximate (H : Law γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D) (S : Scheme b γ f) :
    ∃ i : ℕ, ∃ G > (0:ℝ), ∀ n, ∀ t ≥ 0, ∀ J ≥ (1:ℝ),
      (∀ v, Expected volume (potential i (S.path n t) v (2+ν₀)) J) →
      Bound S n t (σ*k) (ν₀*k) (G*J) := by
  obtain ⟨B,_,hk⟩ := S.moments 2
  let Y := b.betaTwo + S.extra.betaTwo
  have hY : 0 < Y := add_pos b.second_pos S.extra.second_pos
  obtain ⟨i,hi⟩ := drift H hb hY B (Fisher.cubicCap f)
  obtain ⟨G,hG,hg⟩ := hi 1 one_pos
  obtain ⟨c,C,hf⟩ := CompactChaos.all_floor S hb
  have hc := (hf 0 0 le_rfl).amplitude
  let K := (2*(2+Morrey.price γ)*Y+1)/c^(1+σ*k)
  have hK : 0 < K := by
    have := Morrey.price_nonneg γ
    unfold K
    positivity
  refine ⟨i,G+K,by positivity,fun n t ht J hJ hpot v hm => ?_⟩
  have hv := (S.positive n ht).pos v
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice n ht
  have hj := zero_lt_one.trans_le hJ
  rcases le_total 1 (S.path n t v) with h|h
  · have h₂ : Expected volume (Relaxation.weight 2 (S.path n t)) B :=
      ⟨Relaxation.weight_int hs (by decide),hk n t ht⟩
    have hh := hg (Dominates.of_scheme S n) (S.kinetic n) (exponent_range S.below n).1.le
      hs h₂ (S.cubic n ht) hJ v hm h (by rw [one_mul]; exact hpot v)
    exact hh.trans (sub_le_sub (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK.le) hj.le) (by positivity)) le_rfl)
  have h₁ : K ≤ (G+K)*J :=
    (le_add_of_nonneg_left hG.le).trans (le_mul_of_one_le_right (by positivity) hJ)
  have h₀ : c ≤ S.path n t v := by simpa [bell] using ((hf n t ht).lower 0).trans (hm 0)
  rw [le_sub_iff_add_le]
  have hp := H.p_pos
  have hq := H.q_pos
  calc
    _ ≤ 2*(2+Morrey.price γ)*Y+1 := add_le_add (small_peak (S.kinetic n) H.soft
      (exponent_range S.below n).1.le hb hY (Dominates.of_scheme S n) hs hm h)
      (Real.rpow_le_one hv.le h (by positivity))
    _ = K*c^(1+σ*k) := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := by gcongr

end SharpPeak.Physical
end FengWangKac.Boltzmann.Continuation.Partial
