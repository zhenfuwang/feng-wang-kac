import FengWangKac.BoltzmannHSUvWindow

/-! # Uniform-in-test continuity of the limiting pair responses -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P N G Z V σ d₀ p q τ₀ η₀ : ℝ}
variable {t Λ I : ℝ} {X₀ : Spin}
open Viscosity
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
open Fisher Fisher.Temporal
variable {K₀ D₀ : ℝ} {f₀ f₁ g₀ g₁ ψ : Velocity → ℝ} {W : Rate}
variable {z : Event} {H : Event → ℝ} {R₀ : ℕ → Rate}
variable {J : Pair → ℝ}

def response (f : Velocity → ℝ) (J : Pair → ℝ) :=
  (1/2:ℝ) * ∫ p, product f f p * J p

theorem one_leg (hf : Density f) (hg : Density g) :
    Expected (volume.prod volume)
      (fun p : Pair => f p.1 * |f p.2 - g p.2|) (velocityL1 f g) := by
  refine ⟨hf.integrable.mul_prod (hf.integrable.sub hg.integrable).abs,?_⟩
  rw [integral_prod_mul f (fun v => |f v - g v|),hf.mass,one_mul]
  exact le_rfl

theorem pair_distance (hf : Density f) (hg : Density g) :
    Expected volume (fun p => |product f f p - product g g p|) (2*velocityL1 f g) := by
  have h₁ := one_leg hf hg
  have h₂ := Temporal.reverse (one_leg hg hf)
  rw [show velocityL1 g f = velocityL1 f g by
    apply integral_congr_ae; exact ae_of_all _ fun _ => abs_sub_comm _ _] at h₂
  rw [Measure.volume_eq_prod,two_mul]
  have hm := hf.measurable
  have hm' := hg.measurable
  refine (h₁.add h₂).mono (by unfold product; fun_prop) (fun p => abs_nonneg _) ?_
  rintro ⟨v,w⟩
  simp only [Prod.swap_prod_mk,product]
  rw [show f v * f w - g v * g w =
    f v * (f w - g w) - g w * (g v - f v) by ring]
  exact (abs_sub _ _).trans_eq (by rw [abs_mul,abs_mul,abs_of_nonneg (hf.nonneg v),
    abs_of_nonneg (hg.nonneg w)])

theorem response_le (hf : Density f) (hg : Density g) (hJ : Test J M) :
    |response f J - response g J| ≤ M * velocityL1 f g := by
  have hh := (pair_distance hf hg).scale hJ.nonneg
  rw [response,response,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2),
    ← integral_sub (hJ.int hf.pair_int) (hJ.int hg.pair_int)]
  have he : (|∫ p, product f f p * J p - product g g p * J p|) ≤ M * (2 * velocityL1 f g) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hh.integrable (ae_of_all _ fun p => ?_)).trans hh.le
    rw [Real.norm_eq_abs,← sub_mul,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hJ.bound _) (abs_nonneg _)
  linarith only [he]

theorem response_continuous (h : S.Limit φ u) (hJ : Test J M) :
    ContinuousOn (fun r => response (u r) J) (Ici 0) := by
  intro t ht
  have hd := (StrongLimit.distance_zero h ht).const_mul M
  rw [mul_zero] at hd
  rw [ContinuousWithinAt,Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,hd.eventually (gt_mem_nhds hε)] with r hr hh
  rw [Real.dist_eq,abs_sub_comm]
  exact (response_le (h.density t ht) (h.density r hr) hJ).trans_lt hh

end FengWangKac.Boltzmann.Continuation.PairLimit
