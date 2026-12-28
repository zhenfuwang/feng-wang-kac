import FengWangKac.BoltzmannAppendixInterpolation

/-! # Uniform convergence of gradients and L1 convergence uniformly in time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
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
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ} {P : Velocity →L[ℝ] ℝ}

theorem Converges.gradient (h : Converges flows stops u)
    (hw : ∀ n, Window (rates n) (flows n) (stops n) c C a A L)
    (hk : RateLimit b γ rates) (hb : b.Folded) (hγ : VerySoft γ) (T : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, ∀ v,
      ‖fderiv ℝ (extended flows stops n t) v - fderiv ℝ (u t) v‖ ≤ ε := by
  let K := curvaturePrice C a L
  have hp : 0 < K := curvaturePrice_pos _ _ _
  let r := min 1 (ε/(4*K))
  have hr : r ∈ Ioc (0:ℝ) 1 := ⟨lt_min one_pos (by positivity),min_le_left _ _⟩
  have hl : r*(4*K) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hδ := mul_pos hr.1 (show 0 < ε/4 by positivity)
  filter_upwards [h.uniform hw hk hb hγ T hδ] with n hn t ht v
  refine ContinuousLinearMap.opNorm_le_of_unit_norm he.le (fun ξ hξ => ?_)
  have hd := derivative_difference (f := extended flows stops n t) ((hw n).frozen_slice t)
    (h.slice hw t) (hn t ht) hr v hξ
  apply le_of_mul_le_mul_left (hd.trans ?_) hr.1
  change 2*(r*(ε/4))+2*K*r^2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left hl hr.1.le]

theorem l1_modulus (hC : 0 < C) (ha : 0 < a) (he : 0 < ε) :
    ∃ δ > 0, ∀ f g, LogSlice f c C a A L → LogSlice g c C a A L →
      (∀ v, |f v-g v| ≤ δ) → velocityL1 f g < ε := by
  let F := fun n : ℕ => fun v => min (1/((n:ℝ)+1)) (bell (2*C) a v)
  have hi : Integrable (bell (2*C) a) := (gaussian_integrable_velocity ha).const_mul _
  have hm (n) : Continuous (F n) := by unfold F bell; fun_prop
  have hp (v : Velocity) : 0 < bell (2*C) a v := by unfold bell; positivity
  have hb (n : ℕ) (v : Velocity) : ‖F n v‖ ≤ bell (2*C) a v := by
    rw [Real.norm_of_nonneg (le_min (by positivity) (hp v).le : 0 ≤ F n v)]
    exact min_le_right _ _
  have ht : Tendsto (fun n => ∫ v, F n v) atTop (𝓝 (∫ _ : Velocity, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => (hm n).aestronglyMeasurable)
      hi (fun n => ae_of_all _ (hb n)) (ae_of_all _ fun v => ?_)
    simpa only [min_eq_left (hp v).le] using
      tendsto_one_div_add_atTop_nhds_zero_nat.min (tendsto_const_nhds (x := bell (2*C) a v))
  rw [integral_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
  refine ⟨_,show 0 < 1/((n:ℝ)+1) by positivity,fun f g hf hg h =>
    lt_of_le_of_lt (integral_mono (hf.density.integrable.sub' hg.density.integrable).abs
      (hi.mono' (hm n).aestronglyMeasurable (ae_of_all _ (hb n))) (fun v => ?_)) hn⟩
  refine le_min (h v) ((abs_sub _ _).trans ?_)
  rw [abs_of_pos (hf.density.pos v),abs_of_pos (hg.density.pos v)]
  exact (add_le_add (hf.bounds.upper v) (hg.bounds.upper v)).trans_eq (by unfold bell; ring)

theorem Converges.uniform_l1 (h : Converges flows stops u)
    (hw : ∀ n, Window (rates n) (flows n) (stops n) c C a A L)
    (hk : RateLimit b γ rates) (hb : b.Folded) (hγ : VerySoft γ) (T : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 T, velocityL1 (extended flows stops n t) (u t) < ε := by
  have hf := h.slice hw 0
  obtain ⟨δ,hd,hm⟩ := l1_modulus (c := c) (A := A) (L := L) hf.bounds.upper_pos hf.bounds.decay he
  filter_upwards [h.uniform hw hk hb hγ T hd] with n hn t ht
  exact hm _ _ ((hw n).frozen_slice t) (h.slice hw t) (hn t ht)

end Appendix

end FengWangKac.Boltzmann
