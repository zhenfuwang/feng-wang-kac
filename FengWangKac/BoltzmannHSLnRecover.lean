import FengWangKac.BoltzmannHSLnStates

/-! # Strong Maxwellian convergence from vanishing collision defect -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



open Relaxation

namespace Controlled

theorem smoothed (hs : ∀ n, Controlled (seq n) g K B M) (hg : Third g)
    (he : Equilibrium g) (ha : 0 < a)
    (hd : Tendsto (fun n => defect (seq n)) atTop (𝓝 0)) :
    Tendsto (fun n => velocityL1 (blur a (seq n)) (blur a g)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨ψ,hψ,f,hc,hl⟩ := Relaxation.compact (seq := seq ∘ φ)
    (fun n => (hs (φ n)).density) ha
  have hs' : ∀ n, Controlled ((seq ∘ φ ∘ ψ) n) g K B M := fun n => hs (φ (ψ n))
  have hh := (tight hs' ha hl).l1
  rw [identify_limit hs' hg he ha hc (hd.comp (hφ.comp hψ.tendsto_atTop)) hl] at hh
  exact ⟨ψ,hh⟩

theorem compare (h : Controlled f g K B M) (hg : PositiveDensity g)
    (hc : Continuous g) (ht : TranslationBound g A) (ha : 0 < a) :
    velocityL1 f g ≤ velocityL1 (blur a f) (blur a g) + (K+A) * (2*√a) := by
  obtain ⟨_,_,_,_,_,hf⟩ := h.slice
  have hi := (blur_density h.density ha).integrable
  have hj := (blur_density hg ha).integrable
  have h₁ := l1_triangle h.density.integrable hg.integrable hi
  have h₂ := l1_triangle hg.integrable hi hj
  rw [velocityL1_comm f (blur a f)] at h₁
  rw [velocityL1_comm g (blur a g)] at h₂
  linarith only [h₁,h₂,h.translate.approximate h.density hf.continuous ha,ht.approximate hg hc ha]

theorem converge (hs : ∀ n, Controlled (seq n) (thermal τ w) K B M) (hτ : 0 < τ)
    (hd : Tendsto (fun n => defect (seq n)) atTop (𝓝 0)) :
    Tendsto (fun n => velocityL1 (seq n) (thermal τ w)) atTop (𝓝 0) := by
  obtain ⟨A,hA⟩ := thermal_translation hτ w
  refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall fun n =>
    hx.trans_le (velocityL1_nonneg _ _),fun ε hε => ?_⟩
  have hs₀ := (((stepSize_limit 1).sqrt.const_mul 2).const_mul (K+A))
  rw [Real.sqrt_zero,mul_zero,mul_zero] at hs₀
  obtain ⟨k,hk⟩ := (hs₀.eventually (gt_mem_nhds hε)).exists
  have ha := (stepSize_range zero_lt_one k).1
  have hh := smoothed hs (third_thermal hτ w) (thermal_equilibrium _ _) ha hd
  have he := hh.add_const ((K+A) * (2*√(stepSize 1 k)))
  rw [zero_add] at he
  filter_upwards [he.eventually (gt_mem_nhds hk)] with n hn
  exact ((hs n).compare (thermal_density hτ w) (continuous_thermal _ _) hA ha).trans_lt hn

theorem close (hs : ∀ n, Controlled (seq n) (thermal τ w) K B M) (hτ : 0 < τ)
    (hd : Tendsto (fun n => defect (seq n)) atTop (𝓝 0)) (hε : 0 < ε) :
    ∀ᶠ n in atTop, velocityEntropy (seq n) (thermal τ w) < ε := by
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary hτ w
  have hv := ((converge hs hτ hd).const_mul (entropyCost (thermal τ w) B)).sqrt
  rw [mul_zero,sqrt_zero] at hv
  filter_upwards [hv.eventually (gt_mem_nhds hε)] with n hn
  obtain ⟨_,_,_,_,_,hf⟩ := (hs n).slice
  exact (entropy_by_distance hf.density hg.density hf.bounds hg.bounds
    (log_balance hτ hf.density hf.bounds (hs n).same) (hs n).cubic).trans_lt hn

end Controlled

end Continuation.Viscosity
end FengWangKac.Boltzmann
