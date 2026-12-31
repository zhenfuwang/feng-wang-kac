import FengWangKac.BoltzmannHSUakLipschitz

/-! # Strong convergence from a limsup bound at the limiting velocity exponent -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {I α Q₀ q p x y z F G r₀ : ℝ}
variable {X : Spin}
variable {P : Spin × Velocity → ℝ}
open Fisher.Temporal.Dual

variable {Z Φ : ℝ → ℝ}

open Fisher.LocalCap

def remainder (p x y : ℝ) := 2^p * (|x|^p + |y|^p) - |x-y|^p

theorem oscillation_bound (hp : 0 ≤ p) (x y : ℝ) :
    |x-y|^p ≤ 2^p * (|x|^p + |y|^p) := by
  have ht : |x-y| ≤ 2*max |x| |y| := (abs_sub _ _).trans
    (by rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _))
  have hx : 0 ≤ max |x| |y| := (abs_nonneg _).trans (le_max_left _ _)
  have hh := Real.rpow_le_rpow (abs_nonneg _) ht hp
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total |x| |y| with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  rw [max_eq_left h]
  exact le_add_of_nonneg_right (by positivity)

theorem remaining (hp : 0 ≤ p) (hf : Integrable f) (hg : Integrable g)
    (h : Integrable (fun v => |f v|^p)) (k : Integrable (fun v => |g v|^p))
    (he : ε ≤ ∫ v, |f v - g v|^p)
    (hk : (∫ v, |f v|^p) ≤ (∫ v, |g v|^p) + ε/(2*2^p)) :
    Expected volume (fun v => remainder p (f v) (g v))
      (2^p * ((∫ v, |g v|^p) + (∫ v, |g v|^p)) - ε/2) := by
  have h₁ := (h.add'' k).const_mul ((2:ℝ)^p)
  have h₂ : Integrable (fun v => |f v - g v|^p) :=
    h₁.mono' (((hf.sub hg).abs.aestronglyMeasurable.aemeasurable.pow_const p).aestronglyMeasurable)
      (ae_of_all _ fun v => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact oscillation_bound hp _ _)
  unfold remainder
  refine ⟨h₁.sub h₂,?_⟩
  rw [integral_sub h₁ h₂,integral_const_mul,integral_add h k]
  have hr : 0 < (2:ℝ)^p := by positivity
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)] at hk
  linarith only [he,hk]

theorem attained_integral {l : Filter ℝ} [l.IsCountablyGenerated] (hp : 0 < p)
    (hg : Integrable g) (hj : Integrable (fun v => |g v|^p))
    (hi : ∀ᶠ r in l, Integrable (u r) ∧ Integrable (fun v => |u r v|^p))
    (hu : ∀ ε > (0:ℝ), ∀ᶠ r in l, (∫ v, |u r v|^p) ≤ (∫ v, |g v|^p) + ε)
    (hd : Tendsto (fun r => velocityL1 (u r) g) l (𝓝 0)) :
    Tendsto (fun r => ∫ v, |u r v - g v| ^ p) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun r =>
    ha.trans_le (integral_nonneg fun v => by positivity),fun ε hε => ?_⟩
  by_contra h
  obtain ⟨r,hr,h₀⟩ := frequently_iff_seq_forall.mp
    ((not_eventually.mp h).and_eventually (hi.and (hu (ε/(2*2^p)) (by positivity))))
  obtain ⟨ϕ,_,ht⟩ := extract_ae (seq := fun n => u (r n))
    (fun n => (h₀ n).2.1.1) hg (hd.comp hr)
  have ha (n : ℕ) := remaining hp.le (h₀ (ϕ n)).2.1.1 hg (h₀ (ϕ n)).2.1.2 hj
    (not_lt.mp (h₀ (ϕ n)).1) (h₀ (ϕ n)).2.2
  have he : ∀ᵐ v ∂volume, Tendsto (fun n => remainder p (u (r (ϕ n)) v) (g v))
      atTop (𝓝 (remainder p (g v) (g v))) := by
    filter_upwards [ht] with v hv
    have hc : Continuous (fun x => remainder p x (g v)) := by
      unfold remainder
      fun_prop (disch := positivity)
    exact (hc.tendsto _).comp hv
  have hh := (expected_limit ha
    (fun _ _ => sub_nonneg.mpr (oscillation_bound hp.le _ _)) he).le
  simp only [remainder,sub_self,abs_zero,Real.zero_rpow hp.ne',sub_zero] at hh
  rw [integral_const_mul,integral_add hj hj] at hh
  linarith

end FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
