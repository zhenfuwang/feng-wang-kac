import FengWangKac.BoltzmannPacketCutLimit

/-! # Identifying the weak full collision flux with the density formula -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}

theorem cutoff_Q_limit (hf : LogSlice f c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (v : Velocity) :
    Tendsto (fun ε => Q (cutoff b γ ε) f f v) (𝓝[>] (0:ℝ)) (𝓝 (softQ b γ f v)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro η hη
  filter_upwards [eventually_good_cut hb,
    (densityCutError_limit hb hγ L C a).eventually (gt_mem_nhds hη)] with ε he hε
  rw [Real.dist_eq,abs_sub_comm,← projection_product hf.density]
  exact (hf.density_cut_error he hγ v).trans_lt hε

theorem cutoff_test_limit (hf : LogSlice f c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hi : Integrable ψ) :
    Tendsto (fun ε => ∫ v, ψ v * Q (cutoff b γ ε) f f v) (𝓝[>] (0:ℝ))
      (𝓝 (∫ v, ψ v * softQ b γ f v)) := by
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (hi.norm.mul_const (1 + densityBound L C a b.betaTwo)) ?_
  · filter_upwards [eventually_good_cut hb] with ε he
    exact hi.aestronglyMeasurable.mul (Q_integrable (he.part hγ).bounded
      hf.density.integrable hf.density.integrable).aestronglyMeasurable
  · filter_upwards [eventually_good_cut hb,
      (densityCutError_limit hb hγ L C a).eventually (gt_mem_nhds one_pos)] with ε he hε
    filter_upwards with v
    have hp := (hf.density_cut_error he hγ v).trans (le_of_lt hε)
    rw [projection_product hf.density,abs_sub_comm] at hp
    rw [norm_mul,Real.norm_eq_abs (Q _ _ _ _)]
    have hh := abs_sub_le (Q (cutoff b γ ε) f f v) (softQ b γ f v) 0
    rw [sub_zero,sub_zero] at hh
    exact mul_le_mul_of_nonneg_left (hh.trans
      (add_le_add hp (hf.collision_bound hb hγ v))) (norm_nonneg _)
  exact ae_of_all _ fun v => (cutoff_Q_limit hf hb hγ v).const_mul (ψ v)

theorem soft_weak_test (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hd : ContDiff ℝ 2 ψ) (hA : Curvature ψ B) (hu : ∀ v, ‖ψ v‖ ≤ K) (hi : Integrable ψ) :
    (∫ v, ψ v * softQ b γ f v) =
      meanPair (variation b γ ψ) (velocityLaw f) (velocityLaw f) := by
  have hc := Capped.density (velocityLaw_prob hf.density) hf.bounds.upper_pos.le
    (ae_of_all _ hf.bounds.upper_const)
  refine tendsto_nhds_unique (cutoff_test_limit hf hb hγ hi) ?_
  refine Tendsto.congr' ?_ (cut_mean_limit hb hγ hc hd hA)
  filter_upwards [eventually_good_cut hb] with ε he
  exact (cutoff_weak_test he hγ hf.density hd.continuous hu).symm

end Packets

end FengWangKac.Boltzmann
