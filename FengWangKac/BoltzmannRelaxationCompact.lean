import FengWangKac.BoltzmannRelaxationBalance

/-! # Pointwise compactness of Gaussian convolutions at a fixed scale -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Relaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
variable {x₀ y₀ x₁ y₁ x₂ y₂ X₀ Y₀ G₁ K₂ a₀ b₀ d₀' δ₀ : ℝ} {i₁ j₁ : ℕ}
variable {seq : ℕ → Velocity → ℝ} {times : ℕ → ℝ}
variable {U₀ : Orthogonal} {κ : Velocity → ℝ} {φ₀ : ℕ → ℕ} {p₀ : Pair} {a₁ a₂ s₁ s₂ : ℝ}

theorem blur_lipschitz (ha : 0 < a) :
    ∃ L > 0, ∀ f, PositiveDensity f → ∀ v w, |blur a f v - blur a f w| ≤ L * dist v w := by
  obtain ⟨K,hK⟩ : ∃ K, TestBound (thermal a 0) K := ⟨_,thermal_test ha⟩
  refine ⟨K+1,add_pos_of_nonneg_of_pos hK.nonneg zero_lt_one,fun f hf v w => ?_⟩
  letI := velocityLaw_prob hf
  have hd := (smear_smooth (μ := velocityLaw f) ha).differentiable (by norm_num)
  have hb (x : Velocity) : ‖fderiv ℝ (smear a (velocityLaw f)) x‖ ≤ K := by
    rw [smear_translate,hK.translate_first]
    exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun w => hK.first (x-w))).trans_eq
      (by rw [measureReal_univ_eq_one,mul_one])
  rw [← Real.norm_eq_abs,dist_eq_norm]
  exact ((convex_univ : Convex ℝ (univ : Set Velocity)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hd x) (fun x _ => hb x) (mem_univ w) (mem_univ v)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

theorem compact (hs : ∀ n, PositiveDensity (seq n)) (ha : 0 < a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f, Continuous f ∧
      ∀ v, Tendsto (fun n => blur a (seq (φ n)) v) atTop (𝓝 (f v)) := by
  obtain ⟨L,hL,hl⟩ := blur_lipschitz ha
  obtain ⟨φ,hφ,f,hf⟩ := approximate_compactness (u := fun n => blur a (seq n))
    (d := fun _ => 0) tendsto_const_nhds hL (fun n => blur_bound (hs n) ha)
      (fun n v w => (hl _ (hs n) v w).trans_eq (add_zero _).symm)
  refine ⟨φ,hφ,f,?_,hf⟩
  suffices LipschitzWith (Real.nnabs L) f from this.continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro v w
  rw [Real.dist_eq,Real.coe_nnabs,abs_of_pos hL]
  exact le_of_tendsto ((hf v).sub (hf w)).abs
    (Eventually.of_forall fun n => hl _ (hs (φ n)) v w)

end Relaxation

end FengWangKac.Boltzmann
